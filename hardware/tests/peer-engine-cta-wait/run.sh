#!/bin/bash
# run.sh build OUT | run OUT GPU [ITERS_Q ITERS_CAL] [PROG]
#   build: test.cu (T1476) and st-red.cu (T1477) with ptxas 12.9, 13.0, 13.1, 13.2, 13.3 for sm_$ARCH (default 103a, the
#          B300; ARCH=90a for the H200) and as compute_$ARCH PTX for the driver's JIT; SASS of each offline build in
#          OUT/<prog>-<tool>.sass, nvcc lines in OUT/build.txt
#   run:   every build's full plan (the program's main) of PROG (test or st-red, default test) on GPU GPU under a
#          1,800 s kill each; OUT/run-<prog>-<tool>.txt. GPU is a PCI-ordered index; extra arguments after PROG go to the
#          program (on the H200 test's readers must be lb: run OUT GPU 20000 2000 test gstm dar lb)
set -u; MODE=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p $OUT; cd $OUT
TOOLS=${TOOLS:-"13.3 12.9 13.0 13.1 13.2 jit"}   # override with the TOOLS environment variable
ARCH=${ARCH:-103a}
if [ $MODE = build ]; then
  for p in ${PROGS:-test st-red}; do for t in $TOOLS; do (   # PROGS=st-racq for T1680
    if [ $t = jit ]; then nv=/usr/local/cuda-13.3/bin/nvcc; gc="-gencode arch=compute_$ARCH,code=compute_$ARCH"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_$ARCH,code=sm_$ARCH"; fi
    { echo "== $p $t: $nv -O3 $gc"; $nv --version | tail -2; $nv -O3 $gc -o $p-$t $D/$p.cu 2>&1 || echo "build $p $t failed"; } > build-$p-$t.txt
    [ $t != jit ] && /usr/local/cuda-13.3/bin/cuobjdump -sass $p-$t > $p-$t.sass 2>&1
    [ $t = jit ] && /usr/local/cuda-13.3/bin/cuobjdump -ptx $p-$t > $p-$t.ptx 2>&1
  ) & done; done; wait
  cat build-*.txt > build.txt; rm -f build-*.txt
elif [ $MODE = run ]; then
  G=$3; IQ=${4:-4000}; IC=${5:-1000}; P=${6:-test}; shift $(( $# < 6 ? $# : 6 ))
  { env | grep -E "^(CUDA_VISIBLE_DEVICES|CUDA_DEVICE_ORDER|AGENT_BUS_ID)="; nvidia-smi -i $G --query-gpu=index,uuid,name,driver_version,memory.used,utilization.gpu --format=csv; } > gpu-$P-$(date +%H%M%S).txt
  for t in $TOOLS; do
    [ -x $P-$t ] || continue
    { date; CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 1800 ./$P-$t $IQ $IC "$@"; echo "exit $?"; date; } > run-$P-$t.txt 2>&1
  done
fi
