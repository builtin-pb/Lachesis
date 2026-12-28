import Kernels.FA4SplitContext.SoftReadSource

/-! # Each softmax input is a cell of the twelfth product -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j m : Nat}
  {g : Groups H} {t : S.Thread}

theorem score (A : Book H B x u) (M : Recorded H B x u g) (W : Sources H B x u g)
    (h : Link.Lane x u t) (hj : j<size B) (hm : m<64) :
    (actual H t B).raw j m = Lachesis.bits (g.qk j 11).packed (32*(64*(t.2.2.val%128)+m)) 32 := by
  obtain ⟨r,L⟩ := A.load h hj hm
  obtain ⟨q,iss,unit⟩ := L
  have load : A.Load h j m r := ⟨q,iss,unit⟩
  have hr : t.2.2.val%128<128 := by omega
  have pa := M.score j hj 11 (by decide)
  have first := load.at_site.score hj
    (by unfold sourceIndex; split <;> omega) (.inl rfl) M le_rfl
    (by decide : 11<12) pa.issue_write
  have rd : H.X.Reads r := by rw [Exec.Reads,acc?,unit] <;> rfl
  have pure : ¬H.X.Writes r := by rw [Writes,acc?,unit]; intro p; cases p
  apply from_rectangle unit pa.stored hr hm
  refine A.selected M W hr hm (pa.written hr hm) (.read unit) pa.writes rd pure first ?_ ?_
  · intro s hs eq k hk i hi _ z st _
    have same := same_row h hs eq
    subst s
    rcases lt_or_ge k j with lt|ge
    · exact .inl (st.before_score M hk hi hj lt (by decide : 11<12))
    exact .inr (load.earlier st ge hm)
  intro k hk i hi ne
  rcases lt_or_ge j k with lt|ge
  · exact .inr (.inl (before_next load.at_site M hj (by omega) hk lt hi))
  have order : 12*k+i < 12*j+11 := by
    by_contra! bad
    have same : k=j := by omega
    have offset : i=11 := by omega
    exact ne (by rw [same,offset])
  exact .inl ((M.score k hk i hi).write_write pa
    (M.scoreOrder k hk i hi j hj 11 (by decide) order)).reach

end Lachesis.FA4SplitContext.Soft.Order.Book
#print axioms Lachesis.FA4SplitContext.Soft.Order.Book.score
