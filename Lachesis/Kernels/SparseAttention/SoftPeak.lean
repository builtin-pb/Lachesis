import Kernels.SparseAttention.SoftRead
import Kernels.SparseAttention.Input

/-! # Two sixteen-element maxima, the scale and the shared peak -/

namespace Lachesis.SparseAttention
open Front Flow Soft
open Lachesis.Float (f32)
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Soft.peakRegs (t : Thread k) (peak : Nat) : Regs :=
  [(528,4*t.2.val),(526,peak),(525,scale2 k)]

def Tree.softPeak (t : Thread k) (score : Nat → Nat) (next : Nat → Tree) : Tree :=
  param k 32 4 <|
    remember (fun f => Peak (component score) (scale2 k) (f 0)) fun f =>
      store 4 [smBytesAt t.1 (229664+4*t.2.val) 4] [f 0] (next (f 0))

namespace Walk

/-- The first max of each group takes −∞ on the right. This is the
same operation even if the first score is NaN. -/
private theorem firstHigh {x z : Nat} (h : G high [x,negInf] z) : G high [negInf,x] z := by
  have eq : (op high).lanes [x,negInf] = (op high).lanes [negInf,x] := by
    rw [op,AluOp.lanes_flt_one,AluOp.lanes_flt_one]
    simp only [List.map_cons,List.map_nil,high,Float.Arith.eval,List.foldl_cons,List.foldl_nil]
    cases f32.ex false x with
    | nan => rfl
    | num => rfl
    | inf s => cases s <;> rfl
  unfold op at eq
  simpa only [G,op,AluOp.gives,AluOp.unspec,AluOp.apply,eq] using h

private theorem peakOffset {i : Nat} (hi : i < 128) :
    AluOp.apply (.and 32) [AluOp.apply (.shl 32) [i,2],508] = 4*i :=
  (by decide +kernel : ∀ i < 128,
    AluOp.apply (.and 32) [AluOp.apply (.shl 32) [i,2],508] = 4*i) i hi

local macro "peak_pair" T:term:max x:ident hx:ident y:ident hy:ident : tactic =>
  `(tactic| (
    refine Go.unpack $T rfl rfl rfl ?_
    refine Go.any $T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun $x $hx => ?_
    refine Go.any $T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun $y $hy => ?_))

private theorem foldPeak {v : Nat → Nat}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Nat}
    (h0 : G high [v 0,negInf] a0)
    (h1 : G high [a0,v 1] a1)
    (h2 : G high [a1,v 2] a2)
    (h3 : G high [a2,v 3] a3)
    (h4 : G high [a3,v 4] a4)
    (h5 : G high [a4,v 5] a5)
    (h6 : G high [a5,v 6] a6)
    (h7 : G high [a6,v 7] a7)
    (h8 : G high [a7,v 8] a8)
    (h9 : G high [a8,v 9] a9)
    (h10 : G high [a9,v 10] a10)
    (h11 : G high [a10,v 11] a11)
    (h12 : G high [a11,v 12] a12)
    (h13 : G high [a12,v 13] a13)
    (h14 : G high [a13,v 14] a14)
    (h15 : G high [a14,v 15] a15)
    : Fold high negInf v a15 := by
  refine ⟨fun i => [negInf,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15].getD i 0,rfl,rfl,?_⟩
  intro i hi
  interval_cases i
  exact firstHigh h0
  exact h1
  exact h2
  exact h3
  exact h4
  exact h5
  exact h6
  exact h7
  exact h8
  exact h9
  exact h10
  exact h11
  exact h12
  exact h13
  exact h14
  exact h15

set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem softPeak (h : Setup k d) {n m : Nat} {b : Regs} {score : Nat → Nat}
    {next : Nat → Tree} (hw : wp t < 4) (live : ∀ x v, b.lookup x = some v → x < 228)
    (params : b.lookup 3 = some (2^18)) (thread : b.lookup 210 = some t.2.val)
    (base : b.lookup 208 = some 1024)
    (cont : ∀ peak, Walk (env k d t) n 515 m (peakRegs t peak ++ (sums score ++ b)) (next peak)) :
    Walk (env k d t) (n+55) 460 m (sums score ++ b) (Tree.softPeak t score next) := by
  have T := h.ofText t
  have lt : t.2.val < 128 := by unfold wp at hw; omega
  peak_pair T a0 e0 a1 e1
  peak_pair T a2 e2 a3 e3
  peak_pair T a4 e4 a5 e5
  peak_pair T a6 e6 a7 e7
  peak_pair T a8 e8 a9 e9
  peak_pair T a10 e10 a11 e11
  peak_pair T a12 e12 a13 e13
  peak_pair T a14 e14 a15 e15
  peak_pair T b0 d0 b1 d1
  peak_pair T b2 d2 b3 d3
  peak_pair T b4 d4 b5 d5
  peak_pair T b6 d6 b7 d7
  peak_pair T b8 d8 b9 d9
  peak_pair T b10 d10 b11 d11
  peak_pair T b12 d12 b13 d13
  peak_pair T b14 d14 b15 d15
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun both bothEq => ?_
  refine param h (o := 32) rfl rfl ?_ (by decide) ?_
  · change opd 0 b (.disp 3 64 32) = _
    rw [opd,params]; rfl
  refine remember h rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun peak mul => ?_
  refine ⟨fun _ => peak,⟨a15,b15,both,?_,?_,bothEq,mul⟩,?_⟩
  · exact foldPeak (v := component score) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  · exact foldPeak (v := fun i => component score (16+i))
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
  refine Go.alu T rfl rfl (valsPair thread rfl) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (peakOffset lt) ?_
  refine Go.alu T rfl rfl (valsPair base rfl) rfl rfl (w := adr (4*t.2.val))
    (by rw [a_add]; unfold adr; omega) ?_
  refine store h (a := adr (229664+4*t.2.val)) rfl rfl ?_ rfl ?_ ?_
  · change some (ofInt 32 (((adr (4*t.2.val)) : Int) + 229664)) = _
    exact congrArg some (ofInt_add (by unfold adr; omega) (by unfold adr; omega))
  · have he := h.bytesOwn t (.inl rfl) (by unfold smBytes; omega : 229664+4*t.2.val+4 ≤ smBytes)
      (by decide) (by omega : (229664+4*t.2.val)%4=0) (by decide)
    rw [List.length_singleton,Env.elems_one,he]; rfl
  refine carry 70 (cont peak) (bound := 460) (under rfl fun x v hv => (live x v hv).trans (by decide))
    rfl rfl ?_
  exact ⟨rfl,rfl,rfl,trivial⟩

end Walk
end Lachesis.SparseAttention
