import Kernels.SparseAttention.MemoryAccum

/-! # Accumulator cell ranks within and between PV turns

The index of a rescale is the tile it consumes. The drain instead
performs an optional final load, leaving no rescale slot occupied. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

inductive LaneAt {k : KLaunch} (t : Thread k) (w I j z : Nat) : Cursor → Bool → Prop
  | scale {u : Nat} {st : Bool} (later : j+1 < tiles k w)
      (inside : 32*u ≤ z ∧ z < 32*u+32) :
      LaneAt t w I j z (scaled (I+j+1) (2*u+st.toNat)) st
  | finalIn {a : Nat} (last : j+1 = tiles k w) (inside : 64*a ≤ z ∧ z < 64*a+64) :
      LaneAt t w I j z (outPos t (I+j) true a) false

def io (st : Bool) := if st then AsyncOp.tcSt else .tcLd
def input (st : Bool) : Option AsyncOperand := if st then none else some .tmem

inductive ProductCell {k : KLaunch} {d : KDecoded} (H : History k d) (c h z : Nat) :
    H.E → Nat → Prop
  | step {e t i w p I j u a x b} (hw : Issuer t) (hj : j < tiles k w) (hi : a < 4)
      (inside : 128*u ≤ z ∧ z < 128*u+128) (role : D (j != 0 || a != 0) x b)
      (use : Use H c h z e t i w p I (block 229552 (I+j+1) (2*a+u))
        (.mma (128*u) (64,256) true) x b) :
      ProductCell H c h z e (2*(5*(I+j)+a)+b.toNat)
  | lane {e t i w p I j S st} (hw : wp t < 4) (row : t.2.val = h)
      (hj : j < tiles k w) (part : LaneAt t w I j z S st)
      (use : Use H c h z e t i w p I S (io st) (input st) st) :
      ProductCell H c h z e (10*(I+j)+8+st.toNat)

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i w p I h z c m n j : Nat} {e f : H.E} {S : Cursor} {st : Bool}

theorem LaneAt.mark (a : LaneAt t w I j z S st) : S.mark = some (pvMark (I+j)) := by
  cases a with
  | scale => simp only [scaled,Nat.add_sub_cancel]
  | finalIn => rfl

theorem LaneAt.atTime (a : LaneAt t w I j z S st)
    (hw : wp t < 4) (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I)
    (hj : j < tiles k w) : Stamp H t S (Job.receive k ⟨w,p,I⟩ j) :=
  .received hw v hj a.mark

namespace ProductCell

theorem here (x : ProductCell H c h z e m) : Here H c h z e := by
  cases x with | step _ _ _ _ _ a | lane _ _ _ _ a => exact a.toHere

theorem cover (clock : Bank.Clock H) (box : z < 256) (site : Here H c h z e)
    (issued : H.X.issueOf e ≠ none) : ∃ m, ProductCell H c h z e m := by
  obtain ⟨t,i,w,p,I,_,_,_,_,a⟩ := site.read issued clock
  cases a.site with
  | copy _ hi _ | query _ _ hi _ => have := Layout.q_range hi; omega
  | score | fetch => omega
  | product hw hj hi _ inside role => exact ⟨_,.step hw hj hi inside role a⟩
  | @scaleIn j u hw row hj nz hu inside =>
    rw [show I+j = I+(j-1)+1 by omega] at a
    exact ⟨_,.lane (j := j-1) (st := false) hw row (by omega)
      (.scale (by omega) inside) a⟩
  | @scaleOut j u hw row hj nz hu inside =>
    rw [show I+j = I+(j-1)+1 by omega] at a
    exact ⟨_,.lane (j := j-1) (st := true) hw row (by omega)
      (.scale (by omega) inside) a⟩
  | finalIn hw row ha inside =>
    have := two_le_tiles k w
    rw [show I+tiles k w-1 = I+(tiles k w-1) by omega] at a
    exact ⟨_,.lane (j := tiles k w-1) (st := false) hw row (by omega)
      (.finalIn (by omega) inside) a⟩

theorem alone (clock : Bank.Clock H)
    (left : ProductCell H c h z e m) (right : ProductCell H c h z f n)
    (eq : m=n) (wr : H.X.Writes e) : e = f := by
  cases left with
  | @step _ _ _ _ I j u i _ b hs hj hi inside _ a =>
    obtain rfl := a.body.writes.mp wr
    cases right with
    | @lane _ _ _ _ _ _ _ st _ _ _ _ _ => cases st <;> simp at eq <;> omega
    | @step _ _ _ _ J l v i' _ b' ht hl hi' inside' _ g =>
      obtain rfl := a.elected g hs ht
      obtain rfl : b' = true := by cases b' <;> simp at eq ⊢;omega
      simp only [Bool.toNat_true] at eq
      obtain rfl : i = i' := by omega
      obtain rfl : u = v := by omega
      have same : I+j = J+l := by omega
      rw [same] at a
      exact a.alone clock g wr (g.body.writes.mpr rfl)
  | @lane _ _ _ _ I j _ st hs row hj role a =>
    obtain rfl := a.body.writes.mp wr
    cases role with
    | @scale u _ _ inside =>
      cases right with
      | @step _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ => cases b <;> simp at eq <;> omega
      | @lane _ _ _ _ J l _ st' ht row' hl role' g =>
        obtain rfl := a.sameLane g row row'
        obtain rfl : st' = true := by cases st' <;> simp at eq ⊢;omega
        cases role' with
        | @scale v _ _ inside' =>
          obtain rfl : u = v := by omega
          have same : I+j = J+l := by omega
          rw [same] at a
          exact a.alone clock g wr (g.body.writes.mpr rfl)

end ProductCell
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.ProductCell.alone
