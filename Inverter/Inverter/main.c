/*
 * Inverter.c
 *
 * Created: 27/05/2026 6:47:49 pm
 * Author : Teacher
 */ 

#define F_CPU 24000000UL

#include <avr/io.h>
#include <avr/interrupt.h>
#include <avr/cpufunc.h>
#include <util/atomic.h>
#include <stdlib.h>
#include <util/delay.h>
#include <math.h>

#define PWM_TOP 400
#define SINE_STEPS 256
#define BAUD_RATE 9600UL
#define USART_BAUD_VALUE ((F_CPU * 64)/(16 * BAUD_RATE))

/* Number of samples to accumulate before computing RMS */
#define RMS_SAMPLE_COUNT 128

#define KP 1
#define KI 0

/* EMA shift for offset tracking: time constant = (1 << EMA_SHIFT) * sample_period
   With shift=8 and ~10ms period => ~2.5s time constant, safely > one 50/60Hz cycle */
#define EMA_SHIFT 16

volatile uint32_t phase = 0;
volatile uint32_t phase_step = 8589934UL;

volatile uint16_t adc_count = 0;
volatile uint16_t send = 0;
volatile uint8_t send_flag = 0;
volatile uint8_t adc_flag = 0;
int16_t mod_index = 0;
uint32_t v_target = 655625;
uint32_t i_ova = 40000;
uint32_t V_mean_sq = 0;

uint16_t counter = 0;
int32_t pi_integral = 0;
uint32_t voltage = 0;
uint32_t current = 0;

int32_t int_power = 0;
uint8_t count = 0;

/* offsets tracked as Q8 fixed-point int32 for EMA, allowing live DC tracking */
int32_t v_offset_ema = 0;
int32_t i_offset_ema = 0;

volatile uint8_t send_store, tx_add = 0;
uint8_t buffer[90];
char buffer1[10];
//uint8_t buffer1[10];
volatile uint8_t rx_state = 0;
volatile uint8_t rx_cmd = 0;
volatile uint8_t rx_data = 0;
volatile uint8_t cmd_flag = 0;

uint16_t buzzer = 0;
volatile uint8_t fault = 0;
uint8_t buzzer_flag = 0;
volatile uint8_t overcurrent_flag = 0;
volatile uint8_t ova = 0;

int16_t new_mod_index = 0;
uint16_t prev_error = 0;
uint8_t timer = 0;
uint8_t disable = 0;

/* ================= STATE MACHINES ================= */
typedef enum {
    POWER_OFF,
    POWER_SOFT,
    POWER_RUN,
} mppt_state_t;

mppt_state_t power_state = POWER_SOFT;

const int16_t sineLookupTable2[] = {
    0, 5, 10, 15, 20, 24, 29, 34,
    39, 44, 49, 53, 58, 63, 67, 72,
    77, 81, 86, 90, 94, 99, 103, 107,
    111, 115, 119, 123, 127, 131, 134, 138,
    141, 145, 148, 151, 155, 158, 161, 164,
    166, 169, 172, 174, 176, 179, 181, 183,
    185, 187, 188, 190, 191, 193, 194, 195,
    196, 197, 198, 198, 199, 199, 200, 200,
    200, 200, 200, 199, 199, 198, 198, 197,
    196, 195, 194, 193, 191, 190, 188, 187,
    185, 183, 181, 179, 176, 174, 172, 169,
    166, 164, 161, 158, 155, 151, 148, 145,
    141, 138, 134, 131, 127, 123, 119, 115,
    111, 107, 103, 99, 94, 90, 86, 81,
    77, 72, 67, 63, 58, 53, 49, 44,
    39, 34, 29, 24, 20, 15, 10, 5,
    0, -5, -10, -15, -20, -24, -29, -34,
    -39, -44, -49, -53, -58, -63, -67, -72,
    -77, -81, -86, -90, -94, -99, -103, -107,
    -111, -115, -119, -123, -127, -131, -134, -138,
    -141, -145, -148, -151, -155, -158, -161, -164,
    -166, -169, -172, -174, -176, -179, -181, -183,
    -185, -187, -188, -190, -191, -193, -194, -195,
    -196, -197, -198, -198, -199, -199, -200, -200,
    -200, -200, -200, -199, -199, -198, -198, -197,
    -196, -195, -194, -193, -191, -190, -188, -187,
    -185, -183, -181, -179, -176, -174, -172, -169,
    -166, -164, -161, -158, -155, -151, -148, -145,
    -141, -138, -134, -131, -127, -123, -119, -115,
    -111, -107, -103, -99, -94, -90, -86, -81,
    -77, -72, -67, -63, -58, -53, -49, -44,
    -39, -34, -29, -24, -20, -15, -10, -5
};

static void clock_init(void)
{
    CCP = CCP_IOREG_gc;
    CLKCTRL.OSCHFCTRLA = CLKCTRL_FRQSEL_24M_gc;
}

void TCA0_init(void)
{
    PORTMUX.TCAROUTEA = PORTMUX_TCA0_PORTA_gc;
    PORTA.DIRSET = PIN0_bm | PIN1_bm;
    TCA0.SINGLE.CTRLA = 0;
    TCA0.SINGLE.CTRLB =
        TCA_SINGLE_WGMODE_DSBOTTOM_gc |
        TCA_SINGLE_CMP0EN_bm |
        TCA_SINGLE_CMP1EN_bm;
    TCA0.SINGLE.PER = PWM_TOP;
    TCA0.SINGLE.CMP0 = 0;
    TCA0.SINGLE.CMP1 = 0;
    TCA0.SINGLE.INTCTRL = TCA_SINGLE_OVF_bm;
    TCA0.SINGLE.CTRLA =
        TCA_SINGLE_CLKSEL_DIV1_gc |
        TCA_SINGLE_ENABLE_bm;
}

void TIMER_TCD0_init(void)
{
    TCD0.CTRLA = TCD_CLKSEL_CLKPER_gc | TCD_CNTPRES_DIV1_gc | TCD_SYNCPRES_DIV1_gc;
    TCD0.CTRLB = TCD_WGMODE_DS_gc;
    PORTMUX.TCDROUTEA = PORTMUX_TCD0_DEFAULT_gc;
    PORTA.DIRSET = PIN4_bm | PIN5_bm;
    PORTA.DIRSET = PIN6_bm | PIN7_bm;
    PORTA.PIN5CTRL |= PORT_INVEN_bm;
    PORTA.PIN7CTRL |= PORT_INVEN_bm;
    ccp_write_io((void*)&(TCD0.FAULTCTRL),
        1 << TCD_CMPAEN_bp
        | 0 << TCD_CMPA_bp
        | 1 << TCD_CMPB_bp
        | 1 << TCD_CMPBEN_bp
        | 0 << TCD_CMPC_bp
        | 1 << TCD_CMPCEN_bp
        | 1 << TCD_CMPD_bp
        | 1 << TCD_CMPDEN_bp);
    TCD0.CTRLC |= (1 << TCD_CMPCSEL_bp);
    TCD0.CMPASET = 200;
    TCD0.CMPBSET = 200;
    TCD0.CMPBCLR = 400;
    TCD0.INTCTRL = TCD_OVF_bm;

    TCD0.EVCTRLA = TCD_CFG_FILTER_gc
        | TCD_ACTION_FAULT_gc
        | TCD_EDGE_RISE_HIGH_gc
        | 1 << TCD_TRIGEI_bp;

    TCD0.INPUTCTRLA = TCD_INPUTMODE_FREQ_gc;

    while (!(TCD0.STATUS & TCD_ENRDY_bm));
    TCD0.CTRLA |= TCD_ENABLE_bm;
}

ISR(USART1_DRE_vect)
{
    if (send_store != tx_add) {
        uint8_t data = buffer[tx_add++];
        USART1.TXDATAL = data;
    } else {
        USART1.CTRLA &= ~USART_DREIE_bm;
    }
}

static void adc_init(void)
{
    VREF.ADC0REF = VREF_REFSEL_VDD_gc;
    _delay_ms(1);
    ADC0.CTRLC = ADC_PRESC_DIV16_gc;
    ADC0.CTRLA = ADC_RESSEL_12BIT_gc | ADC_ENABLE_bm;
}

static uint16_t adc_read(uint8_t ch)
{
    ADC0.MUXPOS = ch;
    ADC0.COMMAND = ADC_STCONV_bm;
    while (!(ADC0.INTFLAGS & ADC_RESRDY_bm));
    ADC0.INTFLAGS = ADC_RESRDY_bm;
    return ADC0.RES;
}

static void TCB_init(void)
{
    TCB0.CCMP = 12000;
    TCB0.CTRLA = TCB_CLKSEL_DIV1_gc | TCB_ENABLE_bm;
    TCB0.INTCTRL = TCB_CAPT_bm;
}

void uart_init(void)
{
    PORTC.DIRSET = PIN0_bm;
    PORTC.DIRCLR = PIN1_bm;
    USART1.BAUD = USART_BAUD_VALUE;
    USART1.CTRLB = USART_TXEN_bm | USART_RXEN_bm;
    USART1.CTRLC = USART_CHSIZE_8BIT_gc;
    PORTMUX.USARTROUTEA = PORTMUX_USART1_DEFAULT_gc;
    USART1.CTRLA = USART_RXCIE_bm;
}

void button_init(void)
{
    PORTC.DIRSET = PIN3_bm;
    PORTC.DIRCLR = PIN2_bm;
    PORTC.PIN2CTRL = PORT_ISC_FALLING_gc | PORT_PULLUPEN_bm;
}

ISR(TCD0_OVF_vect)
{
    phase += phase_step;

    uint8_t idx  = phase >> 24;
    uint8_t frac = (phase >> 16) & 0xFF;
    uint8_t idx_next = (idx + 1) & 0xFF;

    int16_t s0 = sineLookupTable2[idx];
    int16_t s1 = sineLookupTable2[idx_next];
    int16_t s_interp = s0 + (((int32_t)(s1 - s0) * frac) >> 8);

    int16_t s = ((int32_t)s_interp * mod_index) >> 8;

    int16_t cmpA = 200 + s;
    int16_t cmpB = 200 - s;

    if (cmpA < 0) cmpA = 0;
    if (cmpA > PWM_TOP) cmpA = PWM_TOP;
    if (cmpB < 0) cmpB = 0;
    if (cmpB > PWM_TOP) cmpB = PWM_TOP;

    TCD0.CMPASET = cmpA;
    TCD0.CMPBSET = cmpB;
    TCD0.CTRLE = TCD_SYNCEOC_bm;
    TCD0.INTFLAGS = TCD_OVF_bm;
}

ISR(TCB0_INT_vect)
{
    adc_flag = 1;

    if (send++ >= 2000) {
        send = 0;
        send_flag = 1;
    }

    TCB0.INTFLAGS = TCB_CAPT_bm;
}

ISR(PORTC_PORT_vect)
{
    fault = 0;
    overcurrent_flag = 0;
    power_state = POWER_SOFT;
    PORTC.OUTCLR = PIN3_bm;
    PORTC.INTFLAGS = 0xff;
}

ISR(AC0_AC_vect)
{
    fault = 1;
    power_state = POWER_OFF;
    AC0.STATUS = AC_CMPIF_bm;
}

ISR(AC1_AC_vect)
{
    ova = 1;
    power_state = POWER_OFF;
    AC1.STATUS = AC_CMPIF_bm;
}

ISR(AC2_AC_vect)
{
    ova = 0;
    power_state = POWER_SOFT;
    AC2.STATUS = AC_CMPIF_bm;
}

uint8_t ac_calculate_trigger_voltage(uint16_t mV)
{
    return (uint8_t)(((uint32_t)mV * 256) / 2500);
}

void ac_init(void)
{
    PORTA.DIRSET = PIN7_bm;
    AC0.INTCTRL = AC_INTMODE_NORMAL_POSEDGE_gc | AC_CMP_bm;
    VREF.ACREF = VREF_REFSEL_2V500_gc;
    AC0.MUXCTRL = 0 << AC_INVERT_bp
        | AC_MUXNEG_DACREF_gc
        | AC_MUXPOS_AINP0_gc
        | (0 << AC_INITVAL_bp);
    AC0.DACREF = ac_calculate_trigger_voltage(700);
    AC0.CTRLA = 1 << AC_ENABLE_bp
        | AC_HYSMODE_NONE_gc
        | AC_POWER_PROFILE0_gc
        | 1 << AC_RUNSTDBY_bp;
    PORTMUX.ACROUTEA = PORTMUX_AC0_DEFAULT_gc;
}

void ccl_init(void)
{
    CCL.SEQCTRL0 = CCL_SEQSEL_RS_gc;
    EVSYS.USERCCLLUT0A = EVSYS_USER_CHANNEL1_gc;
    CCL.LUT0CTRLB = CCL_INSEL0_AC0_gc | CCL_INSEL1_EVENTA_gc;
    CCL.LUT0CTRLC = CCL_INSEL2_MASK_gc;
    CCL.TRUTH0 = 0x0E;
    CCL.LUT0CTRLA = CCL_ENABLE_bm | CCL_OUTEN_bm | CCL_CLKSRC_CLKPER_gc;
    PORTA.DIRSET = PIN3_bm;
    CCL.CTRLA = CCL_ENABLE_bm;

    EVSYS.USERCCLLUT1B = EVSYS_USER_CHANNEL5_gc;
    CCL.LUT1CTRLB = CCL_INSEL0_MASK_gc | CCL_INSEL1_EVENTB_gc;
    CCL.LUT1CTRLC = CCL_INSEL2_IN2_gc;
    CCL.TRUTH1 = 0x15;
    CCL.LUT1CTRLA = CCL_ENABLE_bm | CCL_CLKSRC_CLKPER_gc | CCL_FILTSEL_FILTER_gc;
    PORTC.PIN2CTRL = PORT_PULLUPEN_bm;
    CCL.CTRLA = CCL_ENABLE_bm;
}

void ac_trig_event_enable(void)
{
    EVSYS.CHANNEL0 = EVSYS_CHANNEL0_CCL_LUT0_gc;
    EVSYS.USERTCD0INPUTA = EVSYS_USER_CHANNEL0_gc;
}

void set_frequency(uint8_t hz)
{
    uint8_t current_idx = (uint8_t)(phase >> 24);

    if (current_idx < 3) {
        if (hz == 50)
        {
            phase_step = 7158278UL;
            PORTD.OUTSET = PIN6_bm;
        }
        else if (hz == 60)
        {
            phase_step = 8589934UL;
            PORTD.OUTCLR = PIN6_bm;
        }
        cmd_flag = 0;
    }
}

ISR(USART1_RXC_vect)
{
    uint8_t b = USART1.RXDATAL;
    switch (rx_state) {
        case 0: if (b == '%') rx_state = 1;          break;
        case 1: rx_state = (b == 'C') ? 2 : 0;      break;
        case 2: rx_cmd  = b; rx_state = 3;           break;
        case 3: rx_data = b; rx_state = 4;           break;
        case 4: rx_state = 0; cmd_flag = 1;          break;
    }
}

void uart_start(void)
{
    USART1.CTRLA |= USART_DREIE_bm;
}

void uart_tx_char(char c)
{
    while (!(USART1.STATUS & USART_DREIF_bm));
    USART1.TXDATAL = c;
}

void uart_tx_byte(uint8_t b)
{
    if (send_store < sizeof(buffer)) {
        buffer[send_store++] = b;
    }
}

void uart_tx_u32(uint32_t value)
{
    for (uint8_t i = 0; i < 4; i++) {
        uart_tx_byte((value >> (i * 8)) & 0xFF);
    }
}

void uart_tx_i32(int32_t value)
{
    uart_tx_u32((uint32_t)value);
}

void uart_tx_u16(uint16_t value)
{
    uart_tx_byte(value & 0xFF);
    uart_tx_byte((value >> 8) & 0xFF);
}

void process_setting(uint8_t c, uint8_t k)
{
    switch(c) {
        case 'f': set_frequency(k); break;
        case 'o':
            power_state = POWER_OFF;
            EVSYS.SWEVENTA = EVSYS_SWEVENTA_CH1_gc;
            cmd_flag = 0;
            break;
        case 'e':
            if (!ova && !fault)
            {
                power_state = POWER_SOFT;
                EVSYS.SWEVENTA = EVSYS_SWEVENTA_CH5_gc;
                cmd_flag = 0;
                break;
            }
        default: cmd_flag = 0;
    }
}

void pi_update(uint32_t V_mean_sq)
{
    if (power_state != POWER_RUN || !timer)
        return;

    int32_t error = (int32_t)v_target - (int32_t)V_mean_sq;
    pi_integral += error;

    // Anti-windup: clamp integral
    if (pi_integral > 100000) pi_integral = 100000;
    if (pi_integral < -100000) pi_integral = -100000;

    if (error > 3000 || error < -3000)
    {
        int32_t output = (int32_t)200 + (error >> 14);
        new_mod_index = (int16_t)output;

        if (new_mod_index < 0)   new_mod_index = 0;
        if (new_mod_index > 250) new_mod_index = 250;
    }

    if (new_mod_index < 0)   new_mod_index = 0;
    if (new_mod_index > 250) new_mod_index = 250;
}

void current_check(uint32_t c)
{
    if (c > i_ova)
    {
        count++;
        if (count > 3)
        {
            power_state = POWER_OFF;
            EVSYS.SWEVENTA = EVSYS_SWEVENTA_CH1_gc;
            overcurrent_flag = 1;
            count = 0;
        }
    }
}

int main(void)
{
    clock_init();
    adc_init();
    uart_init();
    TCB_init();
    TIMER_TCD0_init();
    ac_init();
    ccl_init();
    _delay_ms(4000);
    ac_trig_event_enable();
    button_init();
    PORTD.DIRSET = PIN6_bm;

    sei();

    uint32_t mains_I_Cab = 0;
    uint32_t mains_V_Cab = 0;
    _delay_ms(1000);
    for (uint8_t i = 0; i < 200; i++) {
        mains_I_Cab += adc_read(ADC_MUXPOS_AIN3_gc);
        mains_V_Cab += adc_read(ADC_MUXPOS_AIN1_gc);
    }
    v_offset_ema = (int32_t)(mains_V_Cab / 200);
    i_offset_ema = (int32_t)(mains_I_Cab / 200);

    while (1)
    {
        if (adc_flag)
        {
            adc_flag = 0;

            if (counter >= RMS_SAMPLE_COUNT)
            {
                V_mean_sq = voltage / counter;
                uint32_t I_mean_sq = current / counter;
                int32_t  mean_power = int_power / counter;

                voltage   = 0;
                current   = 0;
                int_power = 0;
                counter   = 0;

                pi_update(V_mean_sq);
                current_check(I_mean_sq);

                if (send_flag)
                {
                    send_flag  = 0;
                    send_store = 0;
                    tx_add     = 0;
                    
                    timer = 1;
                    uint8_t frequency = (phase_step == 8589934UL) ? 1 : 0;  // 1=60Hz, 0=50Hz
                    uint8_t flags = (fault << 0) | (frequency << 1) | (ova << 2) | (disable << 3);

                    uart_tx_byte('%');
                    uart_tx_byte('I');
                    uart_tx_i32(mean_power);
                    uart_tx_u32(V_mean_sq);
                    uart_tx_u16((uint16_t)I_mean_sq);
                    uart_tx_byte(flags);
                    uart_tx_byte('\n');
                    uart_start();
                    
                    uint16_t temp = adc_read(ADC_MUXPOS_AIN7_gc);
                    if (temp < 969)
                    {
                        ova = 1;
                        power_state = POWER_OFF;
                    }
                    else if (temp > 1470 && ova)
                    {
                        ova = 0;
                        power_state = POWER_SOFT;
                    }
                }
            }
            else
            {
                uint16_t v_raw = adc_read(ADC_MUXPOS_AIN1_gc);
                uint16_t i_raw = adc_read(ADC_MUXPOS_AIN3_gc);

                //i_offset_ema += (int32_t)i_raw - (i_offset_ema >> EMA_SHIFT);

                int16_t v_sample = (int32_t)v_raw - v_offset_ema;
                int16_t i_sample = (int16_t)i_raw - i_offset_ema;

                voltage   += (uint32_t)((int32_t)v_sample * v_sample);
                current   += (uint32_t)((int32_t)i_sample * i_sample);
                int_power += (int32_t)v_sample * i_sample;
                
                counter++;
            }

            switch (power_state)
            {   
                case POWER_OFF:
                    mod_index = 0;
                    new_mod_index = 0;
                    prev_error = 0;
                    pi_integral = 0;
                    disable = 1;
                    break;
                    
                case POWER_SOFT:
                    if (mod_index < 200) {
                        ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
                        {
                            mod_index += 1;
                            new_mod_index = mod_index;
                        }
                    } else {
                        power_state = POWER_RUN;
                    }
                    disable = 0;
					PORTC.OUTCLR = PIN3_bm;
                    break;

                case POWER_RUN:
                    break;
            }

            if (fault || overcurrent_flag || ova)
            {
                if (buzzer_flag)
                    PORTC.OUTSET = PIN3_bm;
                else
                    PORTC.OUTCLR = PIN3_bm;
            }
            
            if (buzzer++ >= 1500)
            {
                buzzer = 0;
                buzzer_flag ^= 1;
            }
        }

        ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
        {
            if ((uint8_t)(phase >> 24) < 3)
            {
                mod_index = new_mod_index;
            }
        }

        if (cmd_flag)
        {
            process_setting(rx_cmd, rx_data);
        }
    }
}