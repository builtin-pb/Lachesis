#!/usr/bin/env bash
# HWADD1: does the B300's add.rn.f32 give the model's word on every operand pair, and c111-cumsum's every output word
# the model's fold? See README.md. OUT (a new absolute directory) receives OUT/inputs/ (gen.py's files) and, per
# toolchain, OUT/<tag>/fadd-rn-{pairs,c111}.{ptx,cubin,sass,out,check,result}, the control's
# OUT/<tag>/fadd-rn-c111-legacy.{out,result} and OUT/<tag>/toolchain.txt, the tag being ptxas's full version (12.9.86,
# 13.3.73) or jit. PTXAS_LIST (required) names the toolchains in turn: ptxas paths, or
# `jit` for the driver's; ASSEMBLE_ONLY=1 writes PTX, cubin and SASS and checks the SASS without a GPU or inputs.
# MODEL (optional, an absolute directory holding gen.py's files and the model's pairs.expect and cumsum.expect)
# compares each toolchain's results with it (compare.py). Exit 1 if a row or a SASS check fails.
source "$(dirname "$0")/../common/run.inc"
: "${OUT:?Set OUT to a new absolute directory for the inputs and the PTX, cubin, SASS and result of every row}"
: "${PTXAS_LIST:?Set PTXAS_LIST to the toolchains, e.g. the 12.9 and 13.x ptxas paths, and jit}"
if [[ $OUT != /* || -e $OUT ]]; then
    echo "OUT must be an absolute path that does not exist yet" >&2
    exit 2
fi
kernel=$(cd "$here/../../../kernels/in-scope" && pwd)/c111-cumsum.ptx
entry=$(sed -n 's/^\.entry \([A-Za-z0-9_]*\)(.*/\1/p' "$kernel")
adds=$(grep -cE '^[[:space:]]+add\.rn\.f32[[:space:]]' "$kernel")
[[ -n $entry && $adds -gt 0 ]] || { echo "cannot read c111-cumsum's entry or adds" >&2; exit 2; }
mkdir -p "$OUT"
if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    python3 -I -B "$here/gen.py" "$OUT/inputs" > /dev/null
    cat "$OUT/inputs/inputs.txt"
fi
SASS_DIR=$OUT build_harness "$here/harness.cpp"
for tool in $PTXAS_LIST; do
    if [[ $tool == jit ]]; then
        if [[ ${ASSEMBLE_ONLY:-0} == 1 ]]; then
            printf '\n== skipping jit: ASSEMBLE_ONLY has no driver ==\n'
            continue
        fi
        unset PTXAS
        tag=jit
    else
        PTXAS=$tool
        tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p')
    fi
    SASS_DIR=$OUT/${tag:?cannot read the release of $tool}
    if [[ -e $SASS_DIR ]]; then
        echo "two toolchains share the tag $tag" >&2
        exit 2
    fi
    mkdir -p "$SASS_DIR"
    { [[ $tag == jit ]] && echo "driver JIT (version in each row's device line)" || "$PTXAS" --version
      "$cuda/bin/cuobjdump" --version; } > "$SASS_DIR/toolchain.txt"

    # The probe: one add.rn.f32 per pair.
    prepare pairs
    run_row pairs pairs "$OUT/inputs/pairs.bin" "$SASS_DIR/fadd-rn-pairs.result"
    sass=$SASS_DIR/fadd-rn-pairs.sass
    if [[ -s $sass ]]; then
        python3 -I -B "$here/sass.py" "$sass" probe 0 > "${sass%.sass}.check" || status=1
        tail -n 1 "${sass%.sass}.check"
    fi

    # c111-cumsum's own PTX, its `.target sm_90a` line alone retargeted to this machine.
    printf '\n== fadd-rn/c111 target=%s backend=%s ==\n' "$arch" "${PTXAS:-driver-JIT}"
    sed "s/^\.target sm_90a\$/.target $arch/" "$kernel" > "$work/c111.ptx"
    changed=$(diff "$kernel" "$work/c111.ptx" | grep -c '^>' || true)
    [[ $changed == 1 ]] || { echo "c111: the .target retarget did not change exactly one line" >&2; exit 2; }
    cp "$work/c111.ptx" "$SASS_DIR/fadd-rn-c111.ptx"
    input=$work/c111.ptx cubin=$work/c111.cubin prep_note= c111=1
    rm -f "$cubin"
    if [[ -n ${PTXAS:-} ]]; then
        if "$PTXAS" -O3 -arch="$arch" "$input" -o "$cubin" 2> "$SASS_DIR/fadd-rn-c111.ptxas"; then
            input=$cubin
            rm -f "$SASS_DIR/fadd-rn-c111.ptxas"
        else
            # ptxas 12.9 reads PTX ISA 8.8 at most, and the kernel says `.version 9.0`: a refusal, not a result.
            why=$(head -n 1 "$SASS_DIR/fadd-rn-c111.ptxas")
            echo "c111: ptxas $tag refused the kernel: $why; no c111 row for it"
            c111=0
        fi
    fi
    if (( c111 )); then
        # Prefilled with 0xffffffff on the kernel's own stream, so after its input and before its launch.
        run_row c111 cumsum "$entry" "$OUT/inputs/cumsum.bin" "$SASS_DIR/fadd-rn-c111.result" 0xffffffff stream
        sass=$SASS_DIR/fadd-rn-c111.sass
        if [[ -s $sass ]]; then
            python3 -I -B "$here/sass.py" "$sass" "$entry" "$adds" > "${sass%.sass}.check" || status=1
            tail -n 1 "${sass%.sass}.check"
        fi
        # The control (HWADD2): HWADD1's calls, the copy, the prefill and the readback on the legacy default stream,
        # which driver.hpp's blocking stream orders with the launch, with a fresh fill no add gives (compare.py's
        # C111_ROWS). A JIT's cubin for it is kept apart, and none is left from an earlier toolchain.
        printf '\n== fadd-rn/c111-legacy (control: setup and readback on the legacy stream) ==\n'
        cubin=$work/c111-legacy.cubin
        rm -f "$cubin"
        run_row c111-legacy cumsum "$entry" "$OUT/inputs/cumsum.bin" "$SASS_DIR/fadd-rn-c111-legacy.result" \
            0xffbadbad legacy
    fi
    if [[ -n ${MODEL:-} && ${ASSEMBLE_ONLY:-0} != 1 ]]; then
        python3 -I -B "$here/compare.py" "$MODEL" "$SASS_DIR" | tee "$SASS_DIR/compare.txt" || status=1
    fi
done
exit "$status"
