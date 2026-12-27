import Kernels.SparseAttention.SoftPowerNum
import Kernels.SparseAttention.SoftCenter

/-! # The sixteen pairs of exponentials and the new denominator -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Soft.powerRegs (t : Thread k) (top center factor : Nat) (moves : Bool)
    (total : Nat) (q : Nat → Nat) : Regs :=
  [(117,top),(118,total),(119,center),(528,4*t.2.val),(532,other t),
    (540,factor),(541,(!moves).toNat)] ++
    ((List.range 16).map fun i => (if i = 15 then 680 else 558+8*i,q i))

def Tree.softPower (k : KLaunch) (score : Nat → Nat) (center old factor : Nat)
    (next : Nat → (Nat → Nat) → Tree) : Tree :=
  remember (fun f => Powered score (scale2 k) center old factor (f 0) (fun i => f (i+1)))
    fun f => next (f 0) (fun i => f (i+1))

namespace Walk

theorem valsThree {b : Regs} {x y z : Src Nat} {u v w : Nat}
    (h1 : opd 0 b x = some u) (h2 : opd 0 b y = some v) (h3 : opd 0 b z = some w) :
    vals 0 b [x,y,z] = some [u,v,w] := by rw [vals,h1,valsPair h2 h3]

local macro "two_exp" h:term:max T:term:max p:ident step:ident
    hs:term:max hz:term:max : tactic =>
  `(tactic| (
    refine Go.any $T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun a ha => ?_
    refine Go.unpack $T rfl rfl rfl ?_
    refine approx $h rfl rfl rfl rfl fun lo hl => ?_
    refine approx $h rfl rfl rfl rfl fun hi hh => ?_
    refine Go.alu $T rfl rfl rfl rfl rfl (w := cat 32 hi lo) rfl ?_
    let $p := cat 32 hi lo
    have $step := powerStep $hs $hz ha hl hh))

local macro "column_pair" h:term:max T:term:max hs:term:max hz:term:max
    p:ident s:ident q:ident step:ident : tactic =>
  `(tactic| (
    two_exp $h $T $p collect $hs $hz
    refine Go.any $T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun $s addPair => ?_
    refine Go.any $T rfl rfl rfl rfl (Output.round_total _) fun $q convertPair => ?_
    have $step := collect addPair convertPair))

set_option maxHeartbeats 3800000
set_option maxRecDepth 12288
set_option pp.maxSteps 300

theorem softPower (h : Setup k d) {top center factor old n m : Nat} {moves : Bool}
    {score : Nat → Nat} {b : Regs} {next : Nat → (Nat → Nat) → Tree}
    (live : ∀ x v, b.lookup x = some v → x < 228) (prev : b.lookup 118 = some old)
    (cont : ∀ total q, Walk (env k d t) n 655 m
      (powerRegs t top center factor moves total q ++ b) (next total q)) :
    Walk (env k d t) (n+121) 534 m (centerRegs t top center factor moves ++ (sums score ++ b))
      (Tree.softPower k score center old factor next) := by
  have T := h.ofText t
  have hs := scale_lt k
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun z neg => ?_
  have hz := AluOp.gives_f32_lt neg
  refine Go.alu T rfl rfl rfl rfl rfl (w := cat 32 z z) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := cat 32 (scale2 k) (scale2 k)) rfl ?_
  refine Go.unpack T rfl rfl rfl ?_
  have lo : bits (cat 32 (scale2 k) (scale2 k)) 0 32 = scale2 k :=
    bits_cat (i := 0) (by decide) hs hs
  rw [lo]
  refine Go.alu T rfl rfl rfl rfl rfl (w := cat 32 (scale2 k) (scale2 k)) rfl ?_
  two_exp h T p0 firstStep hs hz
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun s0 a0 => ?_
  refine Go.any T rfl rfl rfl rfl (Output.round_total _) fun q0 c0 => ?_
  have g0 := firstStep a0 c0
  column_pair h T hs hz p1 s1 q1 g1
  column_pair h T hs hz p2 s2 q2 g2
  column_pair h T hs hz p3 s3 q3 g3
  column_pair h T hs hz p4 s4 q4 g4
  column_pair h T hs hz p5 s5 q5 g5
  column_pair h T hs hz p6 s6 q6 g6
  column_pair h T hs hz p7 s7 q7 g7
  column_pair h T hs hz p8 s8 q8 g8
  column_pair h T hs hz p9 s9 q9 g9
  column_pair h T hs hz p10 s10 q10 g10
  column_pair h T hs hz p11 s11 q11 g11
  column_pair h T hs hz p12 s12 q12 g12
  column_pair h T hs hz p13 s13 q13 g13
  column_pair h T hs hz p14 s14 q14 g14
  two_exp h T p15 lastStep hs hz
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun s15 a15 => ?_
  refine Go.unpack T rfl rfl rfl ?_
  refine Go.any T rfl rfl rfl rfl (Output.round_total _) fun q15 c15 => ?_
  have g15 := lastStep a15 c15
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun add hAdd => ?_
  refine remember h rfl rfl (valsThree prev rfl rfl) rfl
    (AluOp.gives_total _ (by decide) _) fun total hFinal => ?_
  let f := fun i => [total,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15].getD i 0
  let s := fun i => [0,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15].getD i 0
  let p := fun i => [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15].getD i 0
  refine ⟨f,powered (s := s) (p := p) neg rfl ?_ hAdd hFinal,?_⟩
  · intro i hi
    interval_cases i
    exact g0
    exact g1
    exact g2
    exact g3
    exact g4
    exact g5
    exact g6
    exact g7
    exact g8
    exact g9
    exact g10
    exact g11
    exact g12
    exact g13
    exact g14
    exact g15
  refine carry 162 (cont total (fun i => f (i+1))) live rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.softPower
