#!/usr/bin/env bash
# HWTEST4 init-publication. Read README.md first.
#   STAGE=1 (no GPU): assemble every row and every central kernel that initializes a barrier with each ptxas in
#     PTXAS_LIST ("version:path ...", default every /usr/local/cuda-*/bin/ptxas) for CUDA_ARCH, dump SASS and audit
#     it: $OUT/stage1/<version>-<arch>/*.sass, $OUT/stage1/audit-<version>-<arch>.tsv.
#   STAGE=2 (one GPU, CUDA_VISIBLE_DEVICES): run every row with the driver JIT (default) or with PTXAS=<path>,
#     saving each row's PTX, SASS, audit and first-launch records: $OUT/stage2-<backend>-<arch>.txt and directory;
#     with the JIT, also the JIT's SASS and audit of the central kernels written for CUDA_ARCH (compiled, not run).
# Other knobs: CUDA_HOME, CUDA_ARCH (sm_103a), ROWS (names), FLOODS ("0 1 2"), LAUNCHES (256), TRIALS (128).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kernels=$(cd "$here/../../../kernels/in-scope" && pwd)
# the 13 central kernels (index.json) that initialize a barrier
central=(tma-scale fa3-dq-postprocess gluon-blocked-matmul gluon-pipelined triton-descriptor-sm100 c92-moe-grouped-gemm c77-fmha-fwd
         c70-blackwell-gemm cutlass-sm100-streamk cutlass-sm100-fp8-amax pt-tma-scatter-add-bulk-reduce fa4-1cta fa4-clc-causal)
cuda=${CUDA_HOME:-/usr/local/cuda}
arch=${CUDA_ARCH:-sm_103a}
out=${OUT:?Set OUT to an absolute directory for the results}
trials=${TRIALS:-128}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C
mkdir -p "$out"
status=0

# name site form kind fence pub op hand guard multi (see probe.ptx.in); form u is a uniform address, v the same word
# through a per-lane zero
rows=()
for form in u:0 v:1; do
    f=${form%:*} m=${form#*:}
    for fence in none:0 fmi:1 fpa:2; do
        for o in query:0 arrive:1 commit:2 commit_nf:3 copy:4 copy_first:5; do rows+=("${f}_${fence%:*}_${o%:*} 0 $m 0 ${fence#*:} 0 ${o#*:} 0 0 0"); done
    done
    for o in commit:2 copy:4; do
        rows+=("multi_${f}_none_${o%:*} 0 $m 0 0 0 ${o#*:} 0 0 1" "multi_${f}_fmi_${o%:*} 0 $m 0 1 0 ${o#*:} 0 0 1"
               "elect_${f}_fmi_${o%:*} 0 $m 0 1 0 ${o#*:} 0 1 0" "pfence_${f}_fmi_${o%:*} 0 $m 0 1 0 ${o#*:} 0 2 0"
               "own_${f}_${o%:*} 0 $m 3 0 0 ${o#*:} 0 0 0" "lane_${f}_${o%:*} 0 $m 5 0 0 ${o#*:} 0 0 0")
    done
    for o in query:0 arrive:1 commit:2 copy:4; do
        rows+=("flag_${f}_rel_${o%:*} 0 $m 0 0 0 ${o#*:} 1 0 0" "flag_${f}_fmi_${o%:*} 0 $m 0 1 0 ${o#*:} 1 0 0" "flag_${f}_fpa_${o%:*} 0 $m 0 2 0 ${o#*:} 1 0 0")
    done
    for o in query:0 arrive:1; do
        rows+=("plain_${f}_${o%:*} 0 $m 1 0 0 ${o#*:} 0 0 0" "plainfpa_${f}_${o%:*} 0 $m 1 2 0 ${o#*:} 0 0 0"
               "flagplain_${f}_rel_${o%:*} 0 $m 1 0 0 ${o#*:} 1 0 0" "race_${f}_${o%:*} 0 $m 0 0 0 ${o#*:} 2 0 0")
    done
    for o in rarrive:6 rcopy:7 lcommit:8 lcopy:9 rcopyg:10 rmcommit:11; do
        rows+=("c_${f}_fmi_relaxed_${o%:*} 1 $m 0 1 0 ${o#*:} 0 0 0" "c_${f}_none_relaxed_${o%:*} 1 $m 0 0 0 ${o#*:} 0 0 0"
               "c_${f}_none_release_${o%:*} 1 $m 0 0 1 ${o#*:} 0 0 0")
    done
    for o in lcommit:8 rcopyg:10; do
        rows+=("cmulti_${f}_fmi_relaxed_${o%:*} 1 $m 0 1 0 ${o#*:} 0 0 1" "celect_${f}_fmi_relaxed_${o%:*} 1 $m 0 1 0 ${o#*:} 0 1 0")
    done
    rows+=("cplain_${f}_relaxed_rarrive 1 $m 1 0 0 6 0 0 0")
done
for o in query:0 arrive:1 commit:2 copy:4; do rows+=("noinit_${o%:*} 0 0 4 0 0 ${o#*:} 0 0 0"); done
for o in rarrive:6 lcommit:8 rcopyg:10 rmcommit:11; do rows+=("cnoinit_${o%:*} 1 0 4 0 0 ${o#*:} 0 0 0"); done
rows+=("arrive_first 0 0 2 0 0 0 0 0 0")

# prepare NAME FLOOD SITE FORM KIND FENCE PUB OP HAND GUARD MULTI: preprocess into $work/NAME.ptx; fails for the
# combinations probe.ptx.in refuses
prepare() {
    local name=$1 flood=$2 site=$3 form=$4 kind=$5 fence=$6 pub=$7 op=$8 hand=$9 guard=${10} multi=${11}
    "${CXX:-g++}" -E -P -x assembler-with-cpp -DTARGET="$arch" -DTRIALS="$trials" -DPAD_WORDS="$((trials * 7))" -DDST_BYTES="$((trials * 16))" -DFLOOD="$flood" -DSITE="$site" \
        -DFORM="$form" -DKIND="$kind" -DFENCE="$fence" -DPUB="$pub" -DOP="$op" -DHAND="$hand" -DGUARD="$guard" \
        -DMULTI="$multi" "$here/probe.ptx.in" > "$work/$name.ptx" 2> /dev/null
}

selected() { [[ -z ${ROWS:-} || " $ROWS " == *" $1 "* ]]; }

if [[ ${STAGE:-} == 1 ]]; then
    list=${PTXAS_LIST:-$(for p in /usr/local/cuda-*/bin/ptxas; do if [[ -x $p ]]; then v=${p#/usr/local/cuda-}; printf '%s:%s ' "${v%%/*}" "$p"; fi; done)}
    [[ -n $list ]] || { echo "No ptxas found: set PTXAS_LIST"; exit 2; }
    for entry in $list; do
        version=${entry%%:*} ptxas=${entry#*:}
        dir="$out/stage1/$version-$arch"
        mkdir -p "$dir"
        cuobjdump="$(dirname "$ptxas")/cuobjdump"
        [[ -x $cuobjdump ]] || cuobjdump="$cuda/bin/cuobjdump"
        "$ptxas" --version | tail -1 > "$dir/ptxas-version.txt"
        for flood in ${FLOODS:-0 1 2}; do
            for row in "${rows[@]}"; do
                read -r name site form kind fence pub op hand guard multi <<< "$row"
                selected "$name" || continue
                tag="$name.flood$flood"
                prepare "$tag" "$flood" "$site" "$form" "$kind" "$fence" "$pub" "$op" "$hand" "$guard" "$multi" || continue
                if "$ptxas" -O3 -arch="$arch" "$work/$tag.ptx" -o "$work/$tag.cubin" 2> "$dir/$tag.log"; then
                    "$cuobjdump" -sass "$work/$tag.cubin" > "$dir/$tag.sass"
                    rm -f "$dir/$tag.log"
                else
                    echo "ptxas $version refused $tag (see $dir/$tag.log)"; status=1
                fi
            done
        done
        # The central kernels, each for its own .target: sm_90a, or CUDA_ARCH.
        for k in "${central[@]}"; do
            [[ -f $kernels/$k.ptx ]] || { echo "missing kernel $k"; continue; }
            target=$(sed -n 's/^\.target[[:space:]]*\([a-z0-9_]*\).*/\1/p' "$kernels/$k.ptx" | head -1 || true)
            [[ $target == sm_90a || $target == "$arch" ]] || continue
            if "$ptxas" -O3 -arch="$target" "$kernels/$k.ptx" -o "$work/$k.cubin" 2> "$dir/kernel-$k.log"; then
                "$cuobjdump" -sass "$work/$k.cubin" > "$dir/kernel-$k-$target.sass"
                rm -f "$dir/kernel-$k.log"
            else
                echo "ptxas $version refused kernel $k for $target (see $dir/kernel-$k.log)"
            fi
        done
        audit="$out/stage1/audit-$version-$arch.tsv"
        python3 -I "$here/audit.py" "$dir"/*.sass > "$audit"
        # The ordinary-store rows are the audit's negative control: their store must read not-held, or the audit is blind.
        echo "stage 1: ptxas $version $arch: $(ls "$dir"/*.sass | wc -l) SASS files;" \
             "init sites not-held: $(grep -c $'\tnot-held\t' "$audit" || true) of $(grep -vc $'\tSUMMARY\t' "$audit" || true);" \
             "plain rows not-held: $(grep '^\(flag\)\?c\?plain' "$audit" | grep -c $'\tnot-held\t' || true) of $(grep '^\(flag\)\?c\?plain' "$audit" | grep -vc $'\tSUMMARY\t' || true)"
    done
    exit "$status"
fi

[[ ${STAGE:-} == 2 ]] || { echo "Set STAGE=1 (SASS, no GPU) or STAGE=2 (one GPU)"; exit 2; }
backend=jit
[[ -n ${PTXAS:-} ]] && backend=$("$PTXAS" --version | sed -n 's/.*release \([0-9.]*\).*/ptxas\1/p')
dir="$out/stage2-$backend-$arch"
mkdir -p "$dir"
"${CXX:-g++}" -O2 -std=c++17 -I"$cuda/include" "$here/harness.cpp" -o "$work/harness" -L"$cuda/lib64/stubs" -lcuda
(
    # The driver JIT's lowering of the central kernels written for this arch (compiled, not launched).
    if [[ -z ${PTXAS:-} && -z ${ROWS:-} ]]; then
        for n in "${central[@]}"; do
            k="$kernels/$n.ptx"
            grep -q "^\.target[[:space:]]*$arch" "$k" || continue
            if "$work/harness" "$k" "$dir/kernel-$n.cubin" jit > /dev/null 2> "$dir/kernel-$n.log"; then
                "$cuda/bin/cuobjdump" -sass "$dir/kernel-$n.cubin" > "$dir/kernel-$n.sass"
                rm -f "$dir/kernel-$n.cubin" "$dir/kernel-$n.log"
                python3 -I "$here/audit.py" "$dir/kernel-$n.sass" | sed 's/^/audit\t/'
            else
                echo "JIT refused kernel $n (see $dir/kernel-$n.log)"
            fi
        done
    fi
    for flood in ${FLOODS:-0 1 2}; do
        for row in "${rows[@]}"; do
            read -r name site form kind fence pub op hand guard multi <<< "$row"
            selected "$name" || continue
            tag="$name.flood$flood"
            prepare "$tag" "$flood" "$site" "$form" "$kind" "$fence" "$pub" "$op" "$hand" "$guard" "$multi" || continue
            input="$work/$tag.ptx"
            cp "$input" "$dir/$tag.ptx"
            if [[ -n ${PTXAS:-} ]]; then
                "$PTXAS" -O3 -arch="$arch" "$input" -o "$work/$tag.cubin" || { echo "ptxas refused $tag"; status=1; continue; }
                input="$work/$tag.cubin"
            fi
            printf '\n== %s backend=%s arch=%s\n' "$tag" "$backend" "$arch"
            rc=0
            RECORDS="$dir/$tag.rec" timeout --kill-after=2s 30s "$work/harness" "$input" "$work/$tag.cubin" "${LAUNCHES:-256}" "$trials" "$site" || rc=$?
            echo "row_exit=$rc"
            (( rc == 0 )) || status=1
            if [[ -s "$work/$tag.cubin" ]]; then
                "$cuda/bin/cuobjdump" -sass "$work/$tag.cubin" > "$dir/$tag.sass"
                python3 -I "$here/audit.py" "$dir/$tag.sass" | sed 's/^/audit\t/'
            fi
        done
    done
    exit "$status"
) 2>&1 | tee "$out/stage2-$backend-$arch.txt"
exit "${PIPESTATUS[0]}"
