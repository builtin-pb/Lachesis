import Kernels.SparseAttention.MemoryProduct

/-! # The replacement order for physical accumulator cells

A rescale store is forbidden between two chained products on a
keep step by the trace's absence of both transfer instructions.
Here the load and store are ordered if present. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i i' w p I h z c m n j J p' w' j' : Nat} {e f : H.E} {S T : Cursor} {st st' : Bool}

private theorem later (lt : I+j < J+j') :
    Job.pv k ⟨w,p,I⟩ j < Job.pv k ⟨w',p',J⟩ j' ∧
    Job.receive k ⟨w,p,I⟩ j < Job.receive k ⟨w',p',J⟩ j' := by
  simp only [Job.pv,Job.receive,time]
  split_ifs <;> omega

private theorem lane_order (clock : Bank.Clock H)
    (hw : wp t < 4) (hj : j < tiles k w) (r : LaneAt t w I j z S st)
    (a : Use H c h z e t i w p I S (io st) (input st) st)
    (hj' : j' < tiles k w') (r' : LaneAt t w' J j' z T st')
    (g : Use H c h z f t i' w' p' J T (io st') (input st') st')
    (wr : H.X.Writes e ∨ H.X.Writes f)
    (lt : 10*(I+j)+8+st.toNat < 10*(J+j')+8+st'.toNat) : H.X.Cause e f := by
  have ord : i < i' := by
    rcases Nat.lt_or_ge (I+j) (J+j') with before|after
    · exact Stamp.before clock (r.atTime hw a.visit hj) (r'.atTime hw g.visit hj')
        a.prior g.prior (later before).2
    have old : st = false := by cases st <;> cases st' <;> simp at lt ⊢ <;> omega
    have new : st' = true := by cases st <;> cases st' <;> simp at lt ⊢ <;> omega
    subst st; subst st'
    have eq : I+j=J+j' := by simp at lt; omega
    refine a.toTensor.before clock g.toTensor (by rw [r.mark,r'.mark,eq]) ?_
    have visits := a.compare g
    cases r' with
    | scale =>
      cases r with
      | finalIn last _ =>
        rcases visits with ⟨_,rfl,rfl⟩|_|_ <;> omega
      | scale =>
        simp only [scaled,Bool.toNat_true,Bool.toNat_false];omega
  have yes : st = true ∨ st' = true := wr.imp a.body.writes.mp g.body.writes.mp
  refine a.toTensor.pipe g.toTensor a.hit g.hit ord ?_
  cases st <;> cases st' <;> first | rfl | simp at yes

namespace ProductCell

theorem earlier (O : Order H) (left : ProductCell H c h z e m) (right : ProductCell H c h z f n)
    (wr : H.X.Writes e ∨ H.X.Writes f) (lt : m < n) (ext : External H e f) :
    H.X.Cause e f := by
  cases left with
  | @step _ _ _ _ I j u i _ b hs hj hi inside d a =>
    cases right with
    | @step _ _ _ _ J l v i' _ b' ht hl hi' inside' d' g =>
      obtain rfl := a.elected g hs ht
      obtain rfl : u = v := by omega
      refine a.accum g d d' wr ext lt ?_ ?_
      · intro low
        by_cases tile : I+j = J+l
        · refine a.toTensor.before O.clock g.toTensor ?_ ?_
          · simp only [block,tile]
          · simp only [block];omega
        · exact Stamp.before O.clock (.product hs a.visit hj) (.product ht g.visit hl)
            a.prior g.prior (later (by omega)).1
      · intro same
        obtain rfl : i = i' := by omega
        have tile : I+j = J+l := by omega
        rw [tile] at a
        exact a.toTensor.same O.clock g.toTensor
    | @lane _ _ _ _ J l _ st ht _ hl role g =>
      have tile : I+j ≤ J+l := by cases st <;> simp at lt <;> omega
      have route := a.route
      rw [a.cta_eq g] at route
      refine a.toTensor.bridge O (a.cta_eq g) g.toTensor a.hit g.hit rfl
        (.product hs a.visit hj) (role.atTime ht g.visit hl) ?_
        a.route (.pvDone hs hj) route (.received ht hj) ?_ ?_ ?_
      · omega
      · exact Nat.lt_succ_self _
      · simp only [Job.pv,Job.receive,time]; split_ifs <;> omega
      · have visits := a.compare g
        simp only [Job.receive,time]
        rcases visits with ⟨_,rfl,rfl⟩|_|_ <;> split_ifs <;> omega
  | @lane _ _ _ _ I j _ st hs row hj role a =>
    cases right with
    | @lane _ _ _ _ J l _ st' ht row' hl role' g =>
      obtain rfl := a.sameLane g row row'
      exact lane_order O.clock hs hj role a hl role' g wr lt
    | @step _ _ _ _ J l u i x b ht hl hi inside d g =>
      have sep : I+j < J+l := by cases b <;> simp at lt <;> omega
      have route := g.route
      rw [← a.cta_eq g] at route
      refine Tensor.returned (st := st) O (a.cta_eq g) hs ht.1 a.toTensor g.toTensor a.hit g.hit
        (role.atTime hs a.visit hj) (.product ht g.visit hl) (by decide)
        route (.pFull hs hl) g.route (.pReady ht hl) ?_ le_rfl
      simp only [Job.receive,time]; split_ifs <;> omega

def ranked (O : Order H) (life : Lifetime H) (box : z < 256) :
    Mma.Ranked H.X (.cell c h z) where
  uses := ProductCell H c h z
  present {_ _} a := ⟨a.here.mem,a.here.hit,a.here.ni⟩
  cover e mem hit ni := by
    by_cases issued : H.X.issueOf e = none
    · exact .inl (life mem hit ni issued)
    · exact .inr (cover O.clock box ⟨mem,hit,ni⟩ issued)
  alone {_ _ _} a b := alone O.clock a b rfl
  earlier {_ _ _ _} a b wr lt ext := earlier O a b wr lt ext

end ProductCell
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.ProductCell.ranked
