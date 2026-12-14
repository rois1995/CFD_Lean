#include <lean/lean.h>

#if defined(__linux__) && defined(__x86_64__) && defined(__SSE2__) && \
    __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__

static unsigned short x87_control_word(void) {
    unsigned short word;
    __asm__ volatile ("fnstcw %0" : "=m" (word));
    return word;
}

static unsigned sse_control_word(void) {
    unsigned word;
    __asm__ volatile ("stmxcsr %0" : "=m" (word));
    return word;
}

static int fp2_environment_matches(void) {
    unsigned mxcsr = sse_control_word();
    unsigned incompatible = (3u << 13) | (1u << 15) | (1u << 6);
    return (x87_control_word() & (3u << 10)) == 0 && (mxcsr & incompatible) == 0;
}
#else
static int fp2_environment_matches(void) { return 0; }
#endif

LEAN_EXPORT uint8_t cfdlean_fp2_environment_ok(void) {
    return (uint8_t)fp2_environment_matches();
}

#ifdef FP2_PROBE_TEST
#define check(condition) do { if (!(condition)) return __LINE__; } while (0)
static void set_sse_control_word(unsigned word) {
    __asm__ volatile ("ldmxcsr %0" : : "m" (word));
}
int main(void) {
    unsigned before = sse_control_word();
    unsigned short rounding = x87_control_word();
    unsigned short downward = rounding | (1u << 10);
    check(cfdlean_fp2_environment_ok() == 1);
    __asm__ volatile ("fldcw %0" : : "m" (downward));
    check(cfdlean_fp2_environment_ok() == 0);
    __asm__ volatile ("fldcw %0" : : "m" (rounding));
    set_sse_control_word(before | (1u << 15));
    check(cfdlean_fp2_environment_ok() == 0);
    set_sse_control_word(before | (1u << 6));
    check(cfdlean_fp2_environment_ok() == 0);
    set_sse_control_word(before | (1u << 13));
    check(cfdlean_fp2_environment_ok() == 0);
    set_sse_control_word(before);
    check(cfdlean_fp2_environment_ok() == 1);
    return 0;
}
#endif
