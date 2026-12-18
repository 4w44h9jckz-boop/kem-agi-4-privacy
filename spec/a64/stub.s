// Start-up stub for running one emitted function under qemu-aarch64 (qemu.py). No libc: raw
// Linux system calls. qemu.py replaces @SIZE@ with the block's size in bytes and @CODE@ with the
// path of the function's code.
//
// stdin:  an 8-byte iteration count n, then the initial block (@SIZE@ bytes)
// stdout: the block after the last call, then the start and end times (two struct timespec,
//         CLOCK_MONOTONIC), taken before the first copy and after the last call
// Each iteration copies the initial block into `block` and calls the function with x0 = block.
// The function writes x1 to x17 and returns through x30; x19 to x22 hold the stub's state.

        .equ    SIZE, @SIZE@

        .text
        .globl  _start
        .p2align 2
_start:
        adrp    x19, hdr
        add     x19, x19, :lo12:hdr
        mov     x0, x19
        mov     x1, #8
        bl      readall
        adrp    x20, init
        add     x20, x20, :lo12:init
        mov     x0, x20
        ldr     x1, =SIZE
        bl      readall
        ldr     x21, [x19]
        mov     x0, #1                  // CLOCK_MONOTONIC
        adrp    x1, ts0
        add     x1, x1, :lo12:ts0
        mov     x8, #113                // clock_gettime
        svc     #0
        adrp    x22, block
        add     x22, x22, :lo12:block
1:      cbz     x21, 3f
        mov     x0, x22
        mov     x1, x20
        ldr     x2, =SIZE / 8
2:      cbz     x2, 4f
        ldr     x3, [x1], #8
        str     x3, [x0], #8
        sub     x2, x2, #1
        b       2b
4:      mov     x0, x22
        bl      func
        sub     x21, x21, #1
        b       1b
3:      mov     x0, #1
        adrp    x1, ts1
        add     x1, x1, :lo12:ts1
        mov     x8, #113
        svc     #0
        mov     x0, x22
        ldr     x1, =SIZE
        bl      writeall
        adrp    x0, ts0
        add     x0, x0, :lo12:ts0
        mov     x1, #32
        bl      writeall
        mov     x0, #0
        mov     x8, #93                 // exit
        svc     #0

// readall(buf = x0, len = x1): read exactly len bytes from fd 0, or exit with status 2.
readall:
        mov     x9, x0
        mov     x10, x1
5:      cbz     x10, 6f
        mov     x0, #0
        mov     x1, x9
        mov     x2, x10
        mov     x8, #63                 // read
        svc     #0
        cmp     x0, #0
        b.le    fail
        add     x9, x9, x0
        sub     x10, x10, x0
        b       5b
6:      ret

// writeall(buf = x0, len = x1): write len bytes to fd 1, or exit with status 2.
writeall:
        mov     x9, x0
        mov     x10, x1
7:      cbz     x10, 8f
        mov     x0, #1
        mov     x1, x9
        mov     x2, x10
        mov     x8, #64                 // write
        svc     #0
        cmp     x0, #0
        b.le    fail
        add     x9, x9, x0
        sub     x10, x10, x0
        b       7b
8:      ret

fail:
        mov     x0, #2
        mov     x8, #93
        svc     #0

        .ltorg
        .p2align 2
func:
        .incbin "@CODE@"

        .bss
        .p2align 4
hdr:    .skip   8
        .p2align 4
ts0:    .skip   16
ts1:    .skip   16
init:   .skip   SIZE
        .p2align 4
block:  .skip   SIZE
