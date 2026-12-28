import Kernels.FA4SplitContext.SoftReadSource

/-! # The PV matrix reads exactly the packed probabilities
Only the lower-half barrier is needed for the first two slices.
The last two use the elected release of the upper half. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u row j d k : Nat}
  {g : Groups H} {t : S.Thread}

private theorem from_store (A : Book H B x u) (M : Recorded H B x u g)
    (W : Sources H B x u g) (hj : j<size B) (hd : d<4) (h : Link.Lane x u t) (hk : k<8) :
    let l := (some 1,Loc.cell x (t.2.2.val%128) (32+64*u+8*d+k))
    ∃ w z, H.X.ev w = .unit z ⟨[l],.write .weak ((actual H t B).cell j (8*d+k))⟩ ∧
      (actual H t B).cell j (8*d+k)<2^32 ∧ H.X.rf w l (g.pv j d).left := by
  have hr : t.2.2.val%128<128 := by omega
  have hm : 8*d+k<32 := by omega
  obtain ⟨w,st,small⟩ := A.store h hj hm
  obtain ⟨q,unit⟩ := st.unit
  have prob := M.probability j hj d hd
  have rc := UnitCell.load prob hr hk (.inr rfl)
  have rd : H.X.Reads (g.pv j d).left := by rw [Exec.Reads,acc?,prob] <;> rfl
  have pure : ¬H.X.Writes (g.pv j d).left := by rw [Writes,acc?,prob]; intro z; cases z
  dsimp only
  rw [show 32+64*u+8*d+k=64*u+(32+(8*d+k)) by omega] at rc ⊢
  refine ⟨w,q,unit,small,A.selected M W hr (by omega : 32+(8*d+k)<64)
    (.write unit) rc st.writes rd pure (st.before_value M hj hd hk) ?_ ?_⟩
  · intro s hs eq n hn i hi col y other ne
    have same := same_row h hs eq
    have off : i=8*d+k := by omega
    subst s i
    rcases lt_trichotomy n j with lt|rfl|gt
    · exact .inl (other.earlier st lt hm)
    · exact (ne (other.unique st hj hm)).elim
    exact .inr (other.after_pv hn M gt hd)
  intro n hn i hi _
  rcases le_or_gt n j with le|gt
  · exact .inl (st.at_site.score hj (by unfold storeIndex; split <;> omega) (.inr rfl)
      M le hi (M.score n hn i hi).issue_write)
  exact .inr (.inl (before_score M hn gt hd hi))

theorem probability (A : Book H B x u) (M : Recorded H B x u g)
    (W : Sources H B x u g) (hj : j<size B) (hd : d<4) :
    ∃ v, H.X.rv (g.pv j d).left = .num v ∧ ∀ t : S.Thread, Link.Lane x u t →
      ∀ k<8, Lachesis.bits v (32*(8*(t.2.2.val%128)+k)) 32 = (actual H t B).cell j (8*d+k) := by
  have prob := M.probability j hj d hd
  have rd : H.X.Reads (g.pv j d).left := by rw [Exec.Reads,acc?,prob] <;> rfl
  have good : ∀ w l, H.X.rf w l (g.pv j d).left → ∃ y, H.X.wv w=.num y := by
    intro w l rf
    obtain ⟨row,hr,k,hk,rfl⟩ := coordinates prob (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    obtain ⟨b,_,⟨hb,bx,_⟩,_⟩ := (M.value j hj d hd).issued
    have := A.small
    obtain ⟨s,hs,sx,sl⟩ := W15.at_lane H hb (l:=128*u+row) (by omega)
    have lane : Link.Lane x u s := ⟨hs,sx.trans bx,by omega⟩
    obtain ⟨q,_,ev,_,src⟩ := A.from_store M W hj hd lane hk
    rw [show s.2.2.val%128=row by omega] at src
    rw [H.ok.wf.rf_unique _ _ _ _ rf src,wv,acc?,ev]
    exact ⟨_,rfl⟩
  obtain ⟨v,eq⟩ := read_number rd good
  refine ⟨v,eq,?_⟩
  intro s hs k hk
  obtain ⟨_,_,ev,small,src⟩ := A.from_store M W hj hd hs hk
  dsimp only at prob
  rw [eq] at prob
  exact into_rectangle prob ev (by omega) hk small src

end Lachesis.FA4SplitContext.Soft.Order.Book
#print axioms Lachesis.FA4SplitContext.Soft.Order.Book.probability
