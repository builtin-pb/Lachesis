import Kernels.GatedDelta.Inverse
import Kernels.GatedDelta.InverseResidue

/-! # Warps 0 to 3: the setup and the drain on the text -/

namespace Lachesis.GatedDelta.Inverse
open Front Flow
variable {k : KLaunch} {t : Thread k} {p i n n' : Nat}

/-- What the first lines compute from the lane's number, on the way to its fixed numbers. -/
def partly (p : Nat) : Regs :=
  [(315,p/32), (325,64*p), (333,149504 + 2*(64*row p + col p)), (341,if p%2 = 0 then 8 else 4294967288),
   (344,if p/4%2 = 0 then 32 else 4294967264), (380,p/32%2), (383,64*(p%16) + 8*(p/16%2))]
def nearly (p : Nat) : Regs :=
  [(399,149504 + 2*(64*(p%64) + 8*(p%64/8))), (403,149504 + 2*(64*(16*(p/32) + p%8) + 16*(p/32))),
   (410,149504 + 2*(64*(32*(p/32%2) + p%16) + (32*(p/32%2) + 8*(p/16%2)))), (411,1024*(p/32%2)),
   (413,149504 + 2*(64*(p%16) + 8*(p/16%2))), (414,149504 + 2*(64*(p%16) + (16 + 8*(p/16%2))))]
/-- The fixed numbers known after the first and the second stretch. -/
def early (p : Nat) : Regs := (fixed p).filter fun x => Nat.ble x.1 384
def later (p : Nat) : Regs := (fixed p).filter fun x => Nat.ble x.1 408

def names (p : Nat) : Regs := [(95,1024), (97,p), (98,p/32), (222,1456), (234,1472)]
def setup1 : List Code := [.run (List.range' 386 70) []]
def setup2 : List Code := [.run (List.range' 463 25) []]
def setup3 : List Code := [.run (List.range' 489 43) []]

/-- What the setup leaves alone. -/
def aside (t : Thread k) : Regs :=
  [(5,0), (6,0), (66,Arr.cu.addr k), (82,(k.arg 24).field 4 4), (83,B k), (86,(k.arg 25).field 4 4), (93,Arr.work.addr k), (101,wp t), (103,t.1), (104,k.nctas), (105,1),
   (298,k.nctas), (299,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]), (300,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (306,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]), (307,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]),
   (314,seqNo k t.1 0)]

def asideKeys : List Nat := [5,6,66,82,83,86,93,101,103,104,105,298,299,300,306,307,314]
example : keys (aside (k := k) t) = asideKeys := rfl

noncomputable def checkSetup1 (p : Nat) : Bool := blockOk (p/32) (p%32) 386 456 ((296,0) :: names p) (names p ++ partly p ++ early p) (295 :: asideKeys) setup1
noncomputable def checkSetup2 (p : Nat) : Bool := blockOk (p/32) (p%32) 463 488 (names p ++ partly p ++ early p) (names p ++ partly p ++ nearly p ++ later p) (389 :: asideKeys) setup2
noncomputable def checkSetup3 (p : Nat) : Bool := blockOk (p/32) (p%32) 489 532 (names p ++ partly p ++ nearly p ++ later p) ([(387,0),(388,1)] ++ fixed p) (415 :: asideKeys) setup3

/-- Three turns of the inverses and two of the products come back, then the block's inverse warps and the state's meet. -/
def drain (i n : Nat) : List Code :=
  [.run (List.range' 2106 3) [], .op 2109 (hold .inverse true i n 0 2277), .run (List.range' 2110 8) [],
   .op 2118 (hold .inverse true i (n+1) 0 2286), .run (List.range' 2119 8) [], .op 2127 (hold .inverse true i (n+2) 0 2295),
   .op 2128 (hold .weights true i n 0 2296), .op 2129 (hold .weights true i (n+1) 0 2297), .op 2130 (.bar .finish)]

def ended (n : Nat) : Regs := [(95,1024), (234,1472), (384,1480), (387,n%3), (386,1-n/3%2)] ++ twos n
noncomputable def checkDrain (p i n : Nat) : Bool := piece (p/32) (p%32) 2106 2131 (ended n) [(95,1024)] (bits1 [5,6,93,101,103,104,105] 0) (bits1 [5,6,93,101,103,104,105] 0) (bits1 [5,6,93,101,103,104,105] 0) (drain i n)
theorem okSetup1 : ((List.range 128).all checkSetup1) = true := by decide +kernel
theorem okSetup2 : ((List.range 128).all checkSetup2) = true := by decide +kernel
theorem okSetup3 : ((List.range 128).all checkSetup3) = true := by decide +kernel
theorem checkDrain_mod (h : n % 12 = n' % 12) : checkDrain p i n = checkDrain p 0 n' := by
  unfold checkDrain
  rw [← piece_plain, ← piece_plain (as := drain 0 n')]
  have w (u : Nat) {r} := hold_plain (i := i) (x := .inverse) (back := true) (u := 0) (r := r) (n := n+u) (n' := n'+u) (by simp only [Channel.depth]; omega) (by simp)
  have w0 {r} := hold_plain (i := i) (x := .inverse) (back := true) (u := 0) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have v0 {r} := hold_plain (i := i) (x := .weights) (back := true) (u := 0) (r := r) (n := n) (n' := n') (by simp only [Channel.depth]; omega) (by simp)
  have v1 {r} := hold_plain (i := i) (x := .weights) (back := true) (u := 0) (r := r) (n := n+1) (n' := n'+1) (by simp only [Channel.depth]; omega) (by simp)
  have e : (drain i n).map Code.plain = (drain 0 n').map Code.plain := by
    simp only [drain, List.map_cons, List.map_nil, Code.plain, w0, w 1, w 2, v0, v1]
  have e2 : ended n = ended n' := by
    simp only [ended, twos, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
  rw [e, e2]
theorem okDrain : ((List.range 128).all fun p => (List.range 6).all fun a => checkDrain p 0 (2*a)) = true := by decide +kernel

end Lachesis.GatedDelta.Inverse
