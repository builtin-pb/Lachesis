import Kernels.GemmFp4.Forms

/-! # The kernel, as calls with numbers

What a thread asks of the machine at each line, in plain arithmetic: thread `tid` of the CTA of rank `rank` of cluster `z`, at
turn `i` and step `k` (of the epilogue's: strip). `n = i·steps + k` counts the steps of all turns, so stage `n % 5` of the input
ring and its lap `n / 5` place every access to the ring. -/
namespace Lachesis.GemmFp4
open Front Static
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
/-- A box of a tensor into the CTA's own shared memory, told to its own `FULL`; `cast`: as a multicast to that CTA alone. -/
def load (cast : Bool) (rank s dst map : Nat) (tile : List Nat) : Instr Nat :=
  .cpBulk (if cast then .cluster else .sp .shared) (.sp .global) (.imm (place rank dst)) (.imm map) (.tile [tile.map .imm])
    (some (.imm (place rank (full' s)))) (if cast then some (.imm (rank + 1)) else none) false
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

/-- Up to line 178, every thread's. -/
def prologue : Nat → Instr Nat :=
  let at' := place rank
  fun
  | 0 => fetch 1 [8] 262146 | 3 => fetch 1 [11,12] 262144 | 6 => fetch 4 [15] 262152 | 7 => fetch 4 [16] 262148
  | 9 => fetch 4 [18] 1048580 | 14 => fetch 4 [23] 3407872 | 15 => fetch 4 [24] 3670016 | 16 => fetch 1 [25,26] 3932168
  | 17 => fetch 4 [27] 3932164 | 18 => fetch 4 [28] 3932160 | 19 => fetch 1 [29,30] 4194312 | 20 => fetch 4 [31] 4194308
  | 21 => fetch 4 [32] 4194304 | 22 => fetch 8 [33] 5505024
  | 44 => .prefetchMap (.imm 4398047297536) | 49 => .prefetchMap (.imm 4398047821824) | 54 => .prefetchMap (.imm 4398048346112)
  | 59 => .prefetchMap (.imm 4398048870400) | 64 => .prefetchMap (.imm 4398049394688)
  | 75 => .mbInit (.imm (at' 0)) (.imm (2 - rank))
  | 76 => .mbInit (.imm (at' 8)) (.imm (2 - rank))
  | 77 => .mbInit (.imm (at' 16)) (.imm (2 - rank))
  | 78 => .mbInit (.imm (at' 24)) (.imm (2 - rank))
  | 79 => .mbInit (.imm (at' 32)) (.imm (2 - rank))
  | 85 => .mbInit (.imm (at' 40)) (.imm 1)
  | 86 => .mbInit (.imm (at' 48)) (.imm 1)
  | 87 => .mbInit (.imm (at' 56)) (.imm 1)
  | 88 => .mbInit (.imm (at' 64)) (.imm 1)
  | 89 => .mbInit (.imm (at' 72)) (.imm 1)
  | 100 => .mbInit (.imm (at' 80)) (.imm 1)
  | 107 => .mbInit (.imm (at' 88)) (.imm 256)
  | 118 => .mbInit (.imm (at' 96)) (.imm 32)
  | 71 => vote 79 80 | 81 => vote 83 84 | 96 => vote 89 90 | 103 => vote 94 95 | 114 => vote 100 101
  | 24 => share 35 36 (place rank 0)
  | 36 => share 48 49 (tid / 32)
  | 37 => share 50 51 (tid / 32)
  | 68 => share 76 77 (rank)
  | 132 => share 115 116 (rank)
  | 174 => share 156 157 (2 * (tileOf ℓ z i % high ℓ) + rank)
  | 175 => share 158 159 (tileOf ℓ z i / high ℓ % wide ℓ)
  | 176 => share 160 161 (tileOf ℓ z i / high ℓ / wide ℓ)
  | 178 => share 163 164 (1)
  | 92 | 110 | 120 => .fence (.restricted .mbarInit)
  | 93 | 111 | 121 => .cluArrive .relaxed
  | 147 => .ld .weak (.sp .global) 4 [130] (.imm (alpha ℓ))
  | _ => .cluWait

/-- Lines 179 to 362: the loader. -/
def loader : Nat → Instr Nat :=
  let n := i * steps ℓ + k
  let s := n % 5
  let row := tileOf ℓ z i % high ℓ
  let col := tileOf ℓ z i / high ℓ % wide ℓ
  let drain := fun d j => wait .relaxed .cluster d (place rank (empty' ((n+j) % 5))) (((n+j) / 5 + 1) % 2)
  fun
  | 179 => .createPolicy 165 (.imm 1065353216)
  | 226 => wait .acquire .cluster 208 (place rank (empty' s)) ((n / 5 + 1) % 2)
  | 227 => wait .acquire .cluster 209 (place rank (full' s)) ((n / 5 + 1) % 2)
  | 232 => .arrive (.strong (.relaxed,.relaxed) .cluster) (.sp .shared) 214 (.imm (place rank (full' s))) (.imm 1) (.imm 38912)
  | 243 | 252 | 265 | 277 | 287 => .policy (.imm (x 165))
  | 244 => load false rank s (bufA s) 4398047297536 [256 * k,256 * row + 128 * rank]
  | 253 => load false rank s (bufB s) 4398047821824 [256 * k,256 * col + 128 * rank]
  | 266 => load false rank s (bufSA s) 4398048346112 [0,4 * k,2 * row + rank]
  | 278 => load true rank s (bufSB s) 4398048870400 [0,4 * k,2 * col]
  | 288 => load true rank s (bufSB s + 2048) 4398048870400 [0,4 * k,2 * col + 1]
  | 228 => vote 210 211 | 236 => vote 218 219 | 245 => vote 225 226 | 255 => vote 233 234 | 268 => vote 244 245
  | 279 => vote 253 254
  | 315 => share 156 282 (2 * (tileOf ℓ z (i+1) % high ℓ) + rank)
  | 316 => share 158 283 (tileOf ℓ z (i+1) / high ℓ % wide ℓ)
  | 317 => share 284 285 (tileOf ℓ z (i+1) / high ℓ / wide ℓ)
  | 319 => share 287 288 (if tileOf ℓ z (i+1) < count ℓ then 1 else 0)
  | 325 => drain 293 0 | 334 => drain 302 1 | 343 => drain 311 2 | 352 => drain 320 3
  | 361 => drain 329 4
  | _ => .fence (.thread .acquire .cluster)

/-- Lines 366 to 640: the MMA warps, the first CTA's at the product and the second's as its relay (608 to 616). -/
def multiplier : Nat → Instr Nat :=
  let n := i * steps ℓ + k
  let s := n % 5
  let at' := place rank
  fun
  | 366 => .bar (.imm 2) (.imm 160) .sync
  | 367 => .ld .weak (.sp .shared) 4 [332] (.imm (at' hand))
  | 448 => wait .relaxed .cluster 414 (at' accEmpty) ((i + 1) % 2)
  | 457 => wait .acquire .cluster 421 (at' (full' s)) (n / 5 % 2)
  | 608 => wait .acquire .cta 568 (at' (full' s)) (n / 5 % 2)
  | 612 => .fence (.restricted (.sharedCta false))
  | 613 => .mapa 572 (.imm (at' (full' s))) (.imm (1 - rank))
  | 616 => .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 575 (.imm (place (1 - rank) (full' s))) (.imm 1) (.imm 0)
  | 466 => factorA 464 s 0 | 473 => factorA 468 s 1 | 480 => factorA 472 s 2 | 487 => factorA 476 s 3
  | 495 => factorB 480 s 0 | 502 => factorB 484 s 4 | 509 => factorB 488 s 1 | 516 => factorB 492 s 5
  | 523 => factorB 496 s 2 | 530 => factorB 500 s 6 | 537 => factorB 504 s 3 | 544 => factorB 508 s 7
  | 559 => multiply i s 0 464 480 (min k 1) | 571 => multiply i s 1 468 488 1
  | 583 => multiply i s 2 472 496 1 | 595 => multiply i s 3 476 504 1
  | 602 => .commit (.imm (at' (empty' s))) (some (.imm 3))
  | 631 => .commit (.imm (at' accFull)) (some (.imm 3))
  | 640 => wait .relaxed .cluster 591 (at' accEmpty) ((i + 1) % 2)
  | 461 => vote 424 425 | 467 => vote 430 431 | 474 => vote 437 438 | 482 => vote 445 446 | 490 => vote 453 454
  | 496 => vote 459 460 | 503 => vote 466 467 | 510 => vote 473 474 | 517 => vote 480 481 | 524 => vote 487 488
  | 531 => vote 494 495 | 539 => vote 502 503 | 551 => vote 514 515 | 562 => vote 526 527 | 572 => vote 537 538
  | 586 => vote 552 553 | 596 => vote 563 564 | 609 => vote 569 570 | 627 => vote 581 582
  | 372 => share 337 338 (1)
  | 635 => share 587 588 (if tileOf ℓ z (i+1) < count ℓ then 1 else 0)
  | _ => .fence .tcAfter

/-- Lines 646 to 890: the epilogue. -/
def epilogue : Nat → Instr Nat :=
  let s := k % 4
  let row := tileOf ℓ z i % high ℓ
  let col := tileOf ℓ z i / high ℓ % wide ℓ
  let at' := place rank
  fun
  | 646 => .alloc (.imm (at' hand)) (.imm 512)
  | 647 => .bar (.imm 2) (.imm 160) .sync
  | 649 => .fence (.thread .release .cluster)
  | 650 => .ld .weak (.sp .shared) 4 [595] (.imm (at' hand))
  | 693 => .mapa 641 (.imm (at' accEmpty)) (.imm 0)
  | 728 => wait .relaxed .cluster 676 (at' accFull) (i % 2)
  | 729 | 878 | 886 => .fence .tcAfter
  | 738 => .tcLd .s32x32b false (List.range' 685 32) (.imm (2097152 * (tid / 32) + 208 * (i % 2) + 32 * strip i k)) 0 0
  | 757 | 872 => .tcWait false
  | 758 | 873 | 879 => .fence .tcBefore
  | 761 => .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 736 (.imm (place 0 accEmpty)) (.imm 1) (.imm 0)
  | 815 => keep rank tid s 0 [792,795,798,801] x | 817 => keep rank tid s 1 [780,783,786,789] x
  | 819 => keep rank tid s 2 [768,771,774,777] x | 821 => keep rank tid s 3 [756,759,762,765] x
  | 822 => .fence (.proxy (.sp .shared))
  | 823 | 837 | 876 => .bar (.imm 1) (.imm 128) .sync
  | 833 => .policy (.imm 0)
  | 834 => .cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (at' (stagedAt s)))
      (.tile [[.imm (256 * col + 32 * strip i k),.imm (256 * row + 128 * rank)]]) none none false
  | 835 => .groupCommit true
  | 836 => .asyncWait (.groupRead 2)
  | 875 => .relinquish
  | 881 => .mapa 846 (.imm (at' paired)) (.imm (1 - rank))
  | 884 => .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 849 (.imm (place (1 - rank) paired)) (.imm 1) (.imm 0)
  | 885 => wait .acquire .cluster 850 (at' paired) 0
  | 888 => .dealloc (.imm 0) (.imm 512)
  | 889 => .asyncWait (.groupRead 0)
  | 682 => share 627 628 (2 * (tileOf ℓ z i % high ℓ) + rank)
  | 683 => share 629 630 (tileOf ℓ z i / high ℓ % wide ℓ)
  | 684 => share 631 632 (tileOf ℓ z i / high ℓ / wide ℓ)
  | 686 => share 634 635 (1)
  | 863 => share 627 836 (2 * (tileOf ℓ z (i+1) % high ℓ) + rank)
  | 864 => share 629 837 (tileOf ℓ z (i+1) / high ℓ % wide ℓ)
  | 865 => share 838 839 (tileOf ℓ z (i+1) / high ℓ / wide ℓ)
  | 867 => share 841 842 (if tileOf ℓ z (i+1) < count ℓ then 1 else 0)
  | _ => .exit

/-- The call at line `p`; `x` gives the registers that hold data. -/
def call (p : Nat) : Instr Nat :=
  if p < 179 then prologue ℓ rank tid z i p else if p < 366 then loader ℓ rank z i k x p
  else if p < 646 then multiplier ℓ rank z i k p else epilogue ℓ rank tid z i k x p

end Lachesis.GemmFp4
