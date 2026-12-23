import Proofs.Snapshot.Fp4Gemm.Forms

/-! # The kernel, as calls with numbers

What a thread asks of the machine at each line, in plain arithmetic: thread `tid` of the CTA of rank `rank` of cluster `z`, at
turn `i` and step `k` (of the epilogue's: strip). `n = i·steps + k` counts the steps of all turns, so stage `n % 5` of the input
ring and its lap `n / 5` place every access to the ring. -/
namespace Lachesis.Fp4
open Front Static Project
open Flow (Term Valuation State)
open Flow.Term

/-! ## Shared memory's places, from the array's start in a CTA's window -/

/-- The address of shared byte `o` of the CTA of rank `rank`. -/
def place (rank o : Nat) : Nat := rank * 16777216 + 1024 + o

/-- A stage is full (`FULL`) and empty again (`EMPTY`); an accumulator is full and empty; the pair's last barrier; the word that holds Tensor Memory's address. -/
def full' (s : Nat) : Nat := 8 * s
def empty' (s : Nat) : Nat := 40 + 8 * s
abbrev accFull : Nat := 80
abbrev accEmpty : Nat := 88
abbrev paired : Nat := 96
abbrev hand : Nat := 104
/-- The buffers: `out`'s stages, and the ring's `A`, `B` and factors. -/
def stagedAt (s : Nat) : Nat := 1024 + 8192 * s
def bufA (s : Nat) : Nat := 33792 + 16384 * s
def bufB (s : Nat) : Nat := 115712 + 16384 * s
def bufSA (s : Nat) : Nat := 197632 + 2048 * s
def bufSB (s : Nat) : Nat := 207872 + 4096 * s

/-- The column of the epilogue's `k`-th strip: the shared columns first. -/
def strip (i k : Nat) : Nat := if i % 2 = 0 then 7 - k else k

/-! ## The calls -/

section
abbrev all32 : Src Nat := .imm 4294967295
def vote (d p : Nat) : Instr Nat := .elect d p all32
def share (d p v : Nat) : Instr Nat := .shfl .idx d p (.imm v) (.imm 0) (.imm 31) all32
def wait (o : Rd) (sc : Scope) (d a parity : Nat) : Instr Nat :=
  .waitLoop o sc d (.imm a) .parity (.imm parity) [] d false (some (.imm 10000000))
def fetch (k : Nat) (ds : List Nat) (a : Nat) : Instr Nat := .ld .weak (.sp .param) k ds (.imm a)
/-- A box of a tensor into shared memory of the other CTA of the pair, told to `FULL` of the MMA's. -/
def load (rank s dst map : Nat) (tile : List Nat) : Instr Nat :=
  .cpBulk .cluster (.sp .global) (.imm (place rank dst)) (.imm map) (.tile [tile.map .imm]) (some (.imm (place 0 (full' s))))
    (some (.imm (2 - rank))) true
/-- A matrix descriptor and a copy's: the high word, and the low, a shared address over 16 with its length. -/
def descOf (hi lo : Nat) : Nat := 4294967296 * hi + lo
def multiply (i s j sa sb acc : Nat) : Instr Nat :=
  .mma .mxf4nvf4 (.imm (208 * (i % 2))) 0 (.imm (descOf 1073758272 (67712 + 1024 * s + 2 * j))) none
    (.imm (descOf 1073758272 (72832 + 1024 * s + 2 * j))) (.imm 272630912) [] (some ((.imm sa,0),.imm sb,0)) (.imm acc)
def factor (col lo : Nat) : Instr Nat := .tcCp .s32x128b (.imm col) 0 (.imm (descOf 16392 lo))
def factorA (col s j : Nat) : Instr Nat := factor col (77952 + 128 * s + 32 * j)
def factorB (col s j : Nat) : Instr Nat := factor col (78592 + 256 * s + 32 * j)
/-- Four words of the converted strip, at 64-byte row `tid` of the stage, swizzled. -/
def keep (rank tid s j : Nat) (xs : List Nat) (x : Nat → Nat) : Instr Nat :=
  .st .weak (.sp .shared) 4 (.imm (place rank (stagedAt s + 64 * tid + 16 * (j ^^^ (tid / 2 % 4))))) (xs.map fun d => .imm (x d))
end

variable (ℓ : KLaunch) (rank tid z i k : Nat) (x : Nat → Nat)

/-- Up to line 188, every thread's. -/
def prologue : Nat → Instr Nat :=
  let at' := place rank
  fun
  | 0 => fetch 1 [8] 262146 | 3 => fetch 1 [11,12] 262144 | 6 => fetch 4 [15] 262152 | 7 => fetch 4 [16] 262148
  | 9 => fetch 4 [18] 1048580 | 14 => fetch 4 [23] 3407872 | 15 => fetch 4 [24] 3670016 | 16 => fetch 1 [25,26] 3932168
  | 17 => fetch 4 [27] 3932164 | 18 => fetch 4 [28] 3932160 | 19 => fetch 1 [29,30] 4194312 | 20 => fetch 4 [31] 4194308
  | 21 => fetch 4 [32] 4194304 | 22 => fetch 8 [33] 5505024
  | 44 => .prefetchMap (.imm 4398047297536) | 49 => .prefetchMap (.imm 4398047821824) | 54 => .prefetchMap (.imm 4398048346112)
  | 59 => .prefetchMap (.imm 4398048870400) | 64 => .prefetchMap (.imm 4398049394688)
  | 75 => .mbInit (.imm (at' 0)) (.imm 1)
  | 76 => .mbInit (.imm (at' 8)) (.imm 1)
  | 77 => .mbInit (.imm (at' 16)) (.imm 1)
  | 78 => .mbInit (.imm (at' 24)) (.imm 1)
  | 79 => .mbInit (.imm (at' 32)) (.imm 1)
  | 85 => .mbInit (.imm (at' 40)) (.imm 1)
  | 86 => .mbInit (.imm (at' 48)) (.imm 1)
  | 87 => .mbInit (.imm (at' 56)) (.imm 1)
  | 88 => .mbInit (.imm (at' 64)) (.imm 1)
  | 89 => .mbInit (.imm (at' 72)) (.imm 1)
  | 104 => .mbInit (.imm (at' 80)) (.imm 1)
  | 111 => .mbInit (.imm (at' 88)) (.imm 256)
  | 122 => .mbInit (.imm (at' 96)) (.imm 32)
  | 71 => vote 79 80 | 81 => vote 83 84 | 100 => vote 93 94 | 107 => vote 98 99 | 118 => vote 104 105
  | 24 => share 35 36 (place rank 0)
  | 36 => share 48 49 (tid / 32)
  | 37 => share 50 51 (tid / 32)
  | 68 => share 76 77 (rank)
  | 138 => share 121 122 (1 - rank)
  | 143 => share 127 128 (rank)
  | 184 => share 167 168 (2 * (tileOf ℓ z i % high ℓ) + rank)
  | 185 => share 169 170 (tileOf ℓ z i / high ℓ % wide ℓ)
  | 186 => share 171 172 (tileOf ℓ z i / high ℓ / wide ℓ)
  | 188 => share 174 175 (1)
  | 96 | 114 | 124 => .fence (.restricted .mbarInit)
  | 97 | 115 | 125 => .cluArrive .relaxed
  | 157 => .ld .weak (.sp .global) 4 [141] (.imm (alpha ℓ))
  | _ => .cluWait

/-- Lines 189 to 374: the loader. -/
def loader : Nat → Instr Nat :=
  let n := i * steps ℓ + k
  let s := n % 5
  let row := tileOf ℓ z i % high ℓ
  let col := tileOf ℓ z i / high ℓ % wide ℓ
  let drain := fun d j => wait .acquire .cta d (place rank (empty' ((n+j) % 5))) (((n+j) / 5 + 1) % 2)
  fun
  | 189 => .createPolicy 176 (.imm 1065353216)
  | 238 => wait .acquire .cluster 221 (place rank (empty' s)) ((n / 5 + 1) % 2)
  | 244 => .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) 226 (.imm (place rank (full' s))) (.imm 1) (.imm 77824)
  | 256 | 265 | 278 | 290 | 300 => .policy (.imm (x 176))
  | 257 => load rank s (bufA s) 4398047297536 [256 * k,256 * row + 128 * (1 - rank)]
  | 266 => load rank s (bufB s) 4398047821824 [256 * k,256 * col + 128 * (1 - rank)]
  | 279 => load rank s (bufSA s) 4398048346112 [0,4 * k,2 * row + (1 - rank)]
  | 291 => load rank s (bufSB s) 4398048870400 [0,4 * k,2 * col]
  | 301 => load rank s (bufSB s + 2048) 4398048870400 [0,4 * k,2 * col + 1]
  | 240 => vote 222 223 | 248 => vote 230 231 | 258 => vote 238 239 | 268 => vote 246 247 | 281 => vote 257 258
  | 292 => vote 266 267
  | 328 => share 167 295 (2 * (tileOf ℓ z (i+1) % high ℓ) + rank)
  | 329 => share 169 296 (tileOf ℓ z (i+1) / high ℓ % wide ℓ)
  | 330 => share 297 298 (tileOf ℓ z (i+1) / high ℓ / wide ℓ)
  | 332 => share 300 301 (if tileOf ℓ z (i+1) < count ℓ then 1 else 0)
  | 338 => drain 306 0 | 347 => drain 315 1 | 356 => drain 324 2 | 365 => drain 333 3
  | _ => drain 342 4

/-- Lines 378 to 637: the MMA warp. -/
def multiplier : Nat → Instr Nat :=
  let n := i * steps ℓ + k
  let s := n % 5
  let at' := place rank
  fun
  | 378 => .bar (.imm 2) (.imm 160) .sync
  | 379 => .ld .weak (.sp .shared) 4 [345] (.imm (at' hand))
  | 455 => wait .relaxed .cluster 422 (at' accEmpty) ((i + 1) % 2)
  | 464 => wait .acquire .cta 429 (at' (full' s)) (n / 5 % 2)
  | 465 => .fence (.thread .release .cta) | 466 => .fence (.restricted (.sharedCta false))
  | 475 => factorA 464 s 0 | 482 => factorA 468 s 1 | 489 => factorA 472 s 2 | 496 => factorA 476 s 3
  | 504 => factorB 480 s 0 | 511 => factorB 484 s 4 | 518 => factorB 488 s 1 | 525 => factorB 492 s 5
  | 532 => factorB 496 s 2 | 539 => factorB 500 s 6 | 546 => factorB 504 s 3 | 553 => factorB 508 s 7
  | 568 => multiply i s 0 464 480 (min k 1) | 580 => multiply i s 1 468 488 1
  | 592 => multiply i s 2 472 496 1 | 604 => multiply i s 3 476 504 1
  | 611 => .commit (.imm (at' (empty' s))) (some (.imm 3))
  | 628 => .commit (.imm (at' accFull)) (some (.imm 3))
  | 637 => wait .acquire .cta 589 (at' accEmpty) ((i + 1) % 2)
  | 470 => vote 432 433 | 476 => vote 438 439 | 483 => vote 445 446 | 491 => vote 453 454 | 499 => vote 461 462
  | 505 => vote 467 468 | 512 => vote 474 475 | 519 => vote 481 482 | 526 => vote 488 489 | 533 => vote 495 496
  | 540 => vote 502 503 | 548 => vote 510 511 | 560 => vote 522 523 | 571 => vote 534 535 | 581 => vote 545 546
  | 595 => vote 560 561 | 605 => vote 571 572 | 624 => vote 579 580
  | 384 => share 350 351 (1)
  | 632 => share 585 586 (if tileOf ℓ z (i+1) < count ℓ then 1 else 0)
  | _ => .fence .tcAfter

/-- Lines 643 to 883: the epilogue. -/
def epilogue : Nat → Instr Nat :=
  let s := k % 4
  let row := tileOf ℓ z i % high ℓ
  let col := tileOf ℓ z i / high ℓ % wide ℓ
  let at' := place rank
  fun
  | 643 => .alloc (.imm (at' hand)) (.imm 512)
  | 644 => .bar (.imm 2) (.imm 160) .sync
  | 645 => .ld .weak (.sp .shared) 4 [593] (.imm (at' hand))
  | 688 => .mapa 639 (.imm (at' accEmpty)) (.imm 0)
  | 724 => wait .acquire .cta 675 (at' accFull) (i % 2)
  | 725 => .fence .tcAfter
  | 734 => .tcLd .s32x32b false (List.range' 684 32) (.imm (2097152 * (tid / 32) + 208 * (i % 2) + 32 * strip i k)) 0 0
  | 753 | 869 => .tcWait false
  | 754 | 870 => .fence .tcBefore
  | 757 => .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 735 (.imm (place 0 accEmpty)) (.imm 1) (.imm 0)
  | 811 => keep rank tid s 0 [791,794,797,800] x | 813 => keep rank tid s 1 [779,782,785,788] x
  | 815 => keep rank tid s 2 [767,770,773,776] x | 817 => keep rank tid s 3 [755,758,761,764] x
  | 818 | 833 => .fence (.proxy (.sp .shared))
  | 819 | 834 | 873 => .bar (.imm 1) (.imm 128) .sync
  | 829 => .policy (.imm 0)
  | 830 => .cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (at' (stagedAt s)))
      (.tile [[.imm (256 * col + 32 * strip i k),.imm (256 * row + 128 * rank)]]) none none false
  | 831 => .groupCommit true
  | 832 => .asyncWait (.groupRead 3)
  | 872 => .relinquish
  | 875 => .mapa 844 (.imm (at' paired)) (.imm (1 - rank))
  | 878 => .arrive (.strong (.relaxed,.release) .cluster) .cluster 847 (.imm (place (1 - rank) paired)) (.imm 1) (.imm 0)
  | 879 => wait .acquire .cluster 848 (at' paired) 0
  | 881 => .dealloc (.imm 0) (.imm 512)
  | 882 => .asyncWait (.groupRead 0)
  | 677 => share 625 626 (2 * (tileOf ℓ z i % high ℓ) + rank)
  | 678 => share 627 628 (tileOf ℓ z i / high ℓ % wide ℓ)
  | 679 => share 629 630 (tileOf ℓ z i / high ℓ / wide ℓ)
  | 681 => share 632 633 (1)
  | 860 => share 625 835 (2 * (tileOf ℓ z (i+1) % high ℓ) + rank)
  | 861 => share 627 836 (tileOf ℓ z (i+1) / high ℓ % wide ℓ)
  | 862 => share 837 838 (tileOf ℓ z (i+1) / high ℓ / wide ℓ)
  | 864 => share 840 841 (if tileOf ℓ z (i+1) < count ℓ then 1 else 0)
  | _ => .exit

/-- The call at line `p`; `x` gives the registers that hold data. -/
def call (p : Nat) : Instr Nat :=
  if p < 189 then prologue ℓ rank tid z i p else if p < 378 then loader ℓ rank z i k x p
  else if p < 643 then multiplier ℓ rank z i k p else epilogue ℓ rank tid z i k x p

end Lachesis.Fp4
