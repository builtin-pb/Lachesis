import Proofs.FA4.Matrix.Product
import Proofs.Kit.Value.Multiply
import Proofs.Kit.Value.Chain

/-!
# The two measured reductions

The two matrix products differ at their inputs and the first C.
Both pair one row of A with one column of B in sixteen-word chunks.
The step fixes the arithmetic, the record fixes the operand positions,
and the caller identifies the writes that supply each read.
-/

namespace Lachesis.FA4.Out

open Front Lachesis.FA4.Matrix
open Lachesis.Float (Fmt f32)

variable {fmt : Fmt} {a b : Nat → Nat} {j row col c v : Nat} {W : Nat → Nat → Prop}

/-- At depth zero the live word is the initial C. At positive depth
it was written by the last reduction instruction. -/
def Prefix (W : Nat → Nat → Prop) (c : Nat) : Nat → Nat → Prop
  | 0, w => c = w
  | j+1, w => W j w

def OperandAt (r : StepOut Loc) (i : Nat) (fp : List Loc) (op : AsyncOperand) (v : Val) : Prop :=
  r.unit[0]?.bind (·[i]?) = some ⟨fp,.read .weak (.feed op) v⟩

def AccAt (r : StepOut Loc) (use : Bool) (row col v : Nat) : Prop :=
  if use then ∃ C fp op, OperandAt r 2 fp op C ∧ C.part 32 (128*row+col) = some v
  else v = 0

/-- Evidence on a single recorded product. The heterogeneous equality
only transports the reduction width from the decoded kind to 16. -/
def Piece (fmt : Fmt) (a b : Nat → Nat) (row col j v : Nat) (write : Nat → Prop) : Prop :=
  ∃ (env : Env Nat Loc) (r : StepOut Loc) (x : Mma) (cta : Nat),
    x.Record (reads cta x) (dest cta x) r ∧
    env.pair = none ∧ x.kind = .f16 ∧ x.m = 128 ∧ x.n = 128 ∧ x.masks = [] ∧
    HEq (x.arith env.arch) (some (Numerics.dot ⟨.tc,fmt,fmt,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell)) ∧
    (∃ s s' d u z t idx en cs, env.mmaOf s .f16 d 0 u t z idx [] none en = some x ∧
      Instr.step env s (.mma .f16 d 0 u t z idx [] none en) cs = some (r,s')) ∧
    (∀ A, OperandAt r 0 (left cta x) (if x.aTmem then .tmem else .src) A →
      ∀ k < 16, A.part 16 (16*row+k) = some (a (16*j+k))) ∧
    (∀ B, OperandAt r 1 (right cta x) .src B →
      ∀ k < 16, B.part 16 (16*col+k) = some (b (16*j+k))) ∧
    AccAt r x.accumulate row col v ∧
    ∀ D, r.unit[0]?.bind (·[(reads cta x).length]?) = some ⟨dest cta x,.write .weak D⟩ →
      ∀ w, (Val.num D).part 32 (128*row+col) = some w → write w

theorem reduce (hr : row < 128) (hc : col < 128)
    (step : ∀ j < 8, ∀ v, Prefix W c j v → Piece fmt a b row col j v (W j))
    (hj : j ≤ 8)
    (h : Numerics.chain (Numerics.dot ⟨.tc,fmt,fmt,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      a b c j = some v) : Prefix W c j v := by
  induction j generalizing v with
  | zero => exact Option.some.inj h
  | succ j ih =>
    rw [Numerics.chain] at h
    obtain ⟨u,hprev,hout⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,r,x,g,rec₀,hp,hk,hm,hn,hmask,hf,⟨s,s',d,l,z,t,id,en,cs,hx,hs⟩,ha,hb,hc₀,hw⟩ :=
      step j hj u (ih (by omega) hprev)
    obtain ⟨_,us,hu,_,read,D,hd⟩ := rec₀
    obtain ⟨A,hA⟩ := read 0 (left g x) (if x.aTmem then .tmem else .src) rfl
    obtain ⟨B,hB⟩ := read 1 (right g x) .src rfl
    have atUnit {i : Nat} {p : Access Loc Nat .unit} (h : us[i]? = some p) :
        (r.unit[0]?).bind (·[i]?) = some p := by rw [hu]; exact h
    specialize ha A (atUnit hA)
    specialize hb B (atUnit hB)
    apply hw D (atUnit hd)
    have hsc := mmaOf_plain hx
    obtain ⟨desc,kind,mem,dst,src,src',acc,ms,scales⟩ := x
    change kind = .f16 at hk
    subst kind
    change desc.m = 128 at hm
    change desc.n = 128 at hn
    have hrow : row < desc.m := hm.symm ▸ hr
    have hcol : col < desc.n := hn.symm ▸ hc
    unfold AccAt OperandAt at hc₀
    rw [← hn] at hc₀ ⊢
    have hwidth : MmaKind.f16.k = 16 := by decide
    rw [← hwidth] at hf hout
    refine Mma.cell (row:=row) (col:=col) (c:=u)
      (a:=fun k => a (MmaKind.f16.k*j+k)) (b:=fun k => b (MmaKind.f16.k*j+k))
      hp hx hs (eq_of_heq hf) hmask hsc hrow hcol
      (atUnit hA) (atUnit hB) (atUnit hd) ?_ ?_ hc₀ hout
    · simpa [MmaKind.k,MmaKind.bits] using ha
    · simpa [MmaKind.k,MmaKind.bits] using hb

#print axioms reduce
end Lachesis.FA4.Out
