import LachesisAMD

open Lachesis.AMD

#print axioms guarded_kernel
#print axioms fill_kernel

-- Check current files independently of Lake's incremental build cache.
#guard decode (include_str "kernels/guarded.hex") == some guarded
#guard decode (include_str "kernels/fill.hex") == some fill
#guard decode "" == none
#guard decode "FFFFFFFF\nBFB00000" == none
#guard decode "BFB00000\nBFB00000" == none
#guard decode "F4000080\nBFB00000" == none
#guard decode "BFA5000B\nBFB00000" == none
-- Eleven dwords would land inside the three-dword store.
#guard !layout [.branchEmpty 11, .loadValue, .loadPtr, .dualShift, .dualZero,
                .waitKM, .store, .halt]

def partialWave : Launch := ⟨1, 33, 17, 4096, 132⟩

def result (p : List Instr) (a : Launch) : String :=
  match check p a with
  | .error msg => msg
  | .ok events => toString events.size

#guard result guarded {partialWave with groups := 3, bytes := 4} == "1"
#guard result fill partialWave == "33"
#guard result fill {partialWave with groups := 2} ==
  "race at byte 4096 between group 0, thread 0 and group 1, thread 0"
#guard result fill {partialWave with bytes := 131} ==
  "invalid store at byte 4224 by group 0, thread 32"
#guard result guarded {partialWave with bytes := 3} ==
  "invalid store at byte 4096 by group 0, thread 0"
#guard result guarded {partialWave with base := 4097} == "invalid launch, alignment or address range"
#guard result fill {partialWave with threads := 1025} == "invalid launch, alignment or address range"
#guard result guarded {partialWave with base := 2^64 - 4, bytes := 4} == "1"
#guard result guarded {partialWave with base := 2^64 - 4} == "invalid launch, alignment or address range"
#guard (execute (fill.erase .waitKM) partialWave 0 0).isNone
#guard (execute (fill.erase .dualShift) partialWave 0 0).isNone
#guard (execute (fill.erase .halt) partialWave 0 0).isNone
