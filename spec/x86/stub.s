# Start-up stub for running one emitted function natively on x86-64 Linux (native.py). No libc:
# raw Linux system calls. native.py replaces @SIZE@ with the block's size in bytes (a multiple
# of 8) and @CODE@ with the path of the function's code.
#
# stdin:  an 8-byte iteration count n, then the initial block (@SIZE@ bytes)
# stdout: the block after the last call, then the start and end times (two struct timespec,
#         CLOCK_MONOTONIC), taken before the first copy and after the last call
# Each iteration copies the initial block into `block` and calls the function with rdi = block.
# The function follows the System V ABI: it may write rax, rcx, rdx, rsi and r8 to r11, and it
# saves and restores the others; rbx, r12 and r13 hold the stub's state across the call.

        .equ    SIZE, @SIZE@

        .text
        .globl  _start
        .p2align 4
_start:
        leaq    hdr(%rip), %rdi
        movq    $8, %rsi
        callq   readall
        leaq    init(%rip), %rdi
        movq    $SIZE, %rsi
        callq   readall
        movq    hdr(%rip), %rbx         # iterations left
        movq    $1, %rdi                # CLOCK_MONOTONIC
        leaq    ts0(%rip), %rsi
        movq    $228, %rax              # clock_gettime
        syscall
        leaq    block(%rip), %r12
        leaq    init(%rip), %r13
1:      testq   %rbx, %rbx
        jz      3f
        movq    %r12, %rdi
        movq    %r13, %rsi
        movq    $SIZE / 8, %rcx
        cld
        rep movsq
        movq    %r12, %rdi
        callq   func
        decq    %rbx
        jmp     1b
3:      movq    $1, %rdi
        leaq    ts1(%rip), %rsi
        movq    $228, %rax
        syscall
        movq    %r12, %rdi
        movq    $SIZE, %rsi
        callq   writeall
        leaq    ts0(%rip), %rdi
        movq    $32, %rsi
        callq   writeall
        movq    $0, %rdi
        movq    $60, %rax               # exit
        syscall

# readall(buf = rdi, len = rsi): read exactly len bytes from fd 0, or exit with status 2.
readall:
        movq    %rdi, %r8
        movq    %rsi, %r9
5:      testq   %r9, %r9
        jz      6f
        movq    $0, %rdi
        movq    %r8, %rsi
        movq    %r9, %rdx
        movq    $0, %rax                # read
        syscall
        testq   %rax, %rax
        jle     fail
        addq    %rax, %r8
        subq    %rax, %r9
        jmp     5b
6:      retq

# writeall(buf = rdi, len = rsi): write len bytes to fd 1, or exit with status 2.
writeall:
        movq    %rdi, %r8
        movq    %rsi, %r9
7:      testq   %r9, %r9
        jz      8f
        movq    $1, %rdi
        movq    %r8, %rsi
        movq    %r9, %rdx
        movq    $1, %rax                # write
        syscall
        testq   %rax, %rax
        jle     fail
        addq    %rax, %r8
        subq    %rax, %r9
        jmp     7b
8:      retq

fail:
        movq    $2, %rdi
        movq    $60, %rax
        syscall

        .p2align 4
func:
        .incbin "@CODE@"

        .bss
        .p2align 4
hdr:    .skip   8
        .p2align 4
ts0:    .skip   16
ts1:    .skip   16
        .p2align 6
init:   .skip   SIZE
        .p2align 6
block:  .skip   SIZE
