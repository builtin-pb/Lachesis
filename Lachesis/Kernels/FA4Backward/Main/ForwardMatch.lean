import Kernels.FA4Backward.Main.ForwardTurns

/-! # Matching counted visits across warps

A reducer never visits a spill barrier. Compute groups either agree
through all their visits or separate after their final joint sync.
On both sides of a joint visit, the number of preceding counted
barriers, including those of other IDs, is equal. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

variable {S : Launches} {t u : S.Thread} {D : Setup S} {a : Act} {p : Point}
  {i m j pc x y n : Nat} {b : BarId} {xs ys : List Nat}

theorem four_or_eight (st : Seat t b) (small : 1 ≤ b.val ∧ b.val ≤ 4) :
    (b = 4 ∧ warp t < 4) ∨
    ((4 ≤ warp t ∧ warp t < 12) ∧ (b = 3 ∨ Final.bid t = b)) := by
  have lo := st.low
  have hi := st.high
  have id : (Final.bid t).val = warp t/4%2 + 1 := rfl
  have casesB : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by
    rcases (show b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=4 by omega) with e|e|e|e
    · exact .inl (Fin.ext e)
    · exact .inr (.inl (Fin.ext e))
    · exact .inr (.inr (.inl (Fin.ext e)))
    exact .inr (.inr (.inr (Fin.ext e)))
  unfold warp at *
  rcases casesB with rfl|rfl|rfl|rfl
  · change 256 ≤ tid t at lo
    change tid t < 384 at hi
    exact .inr ⟨⟨by omega,by omega⟩,.inr (Fin.ext (show (Final.bid t).val = 1 by omega))⟩
  · change 128 ≤ tid t at lo
    change tid t < 256 at hi
    exact .inr ⟨⟨by omega,by omega⟩,.inr (Fin.ext (show (Final.bid t).val = 2 by omega))⟩
  · change 128 ≤ tid t at lo
    change tid t < 384 at hi
    exact .inr ⟨⟨by omega,by omega⟩,.inl rfl⟩
  change tid t < 128 at hi
  exact .inl ⟨rfl,by omega⟩

private theorem parallel (st : Seat t b) (su : Seat u b) (same : block u = block t)
    (small : 1 ≤ b.val ∧ b.val ≤ 4) (tag : Tag D t b i true) :
    ∃ xs ys, Marks t (actions D t) xs ∧ Marks u (actions D u) ys ∧
      ys[(marks D t i).length]? = some b.val ∧
      ys.take (marks D t i).length = marks D t i := by
  have wk := work_eq D same
  rcases four_or_eight st small with ⟨rfl,wt⟩|⟨wt,part⟩
  · have wu : warp u < 4 := by
      have limit : tid u < 128 := su.high
      unfold warp; omega
    have tmap := Marks.reduce D wt
    have umap := Marks.reduce D wu
    rw [wk] at umap
    exact ⟨_,_,tmap,umap,tmap.present tag small,tmap.take _⟩
  rcases four_or_eight su small with ⟨rfl,_⟩|⟨wu,side⟩
  · have high : tid t < 128 := st.high
    unfold warp at wt
    omega
  have tmap := Marks.compute D wt
  have umap := Marks.compute D wu
  rw [wk] at umap
  by_cases eq : Final.bid u = Final.bid t
  · rw [eq] at umap
    exact ⟨_,_,tmap,umap,tmap.present tag small,tmap.take _⟩
  have hb : b = 3 := by
    rcases part with eq|other
    · exact eq
    rcases side with eq|other'
    · exact eq
    exact (eq (other'.trans other.symm)).elim
  subst b
  have atT := tmap.present tag small
  have lt : (marks D t i).length < (List.replicate (5 * work D t) 3).length := by
    by_contra! ge
    rw [List.getElem?_append_right ge] at atT
    have mem := List.mem_replicate.mp (List.mem_of_getElem? atT)
    have no := (Marks.small t).2
    have e : 3 = (Final.bid t).val := mem.2
    omega
  have take := tmap.take i
  rw [List.getElem?_append_left lt] at atT
  rw [List.take_append_of_le_length lt.le] at take
  exact ⟨_,_,tmap,umap,by rw [List.getElem?_append_left lt]; exact atT,
    by rw [List.take_append_of_le_length lt.le]; exact take⟩

theorem matching (st : Seat t b) (su : Seat u b) (same : block u = block t)
    (small : 1 ≤ b.val ∧ b.val ≤ 4) (tag : Tag D t b i true) :
    ∃ j, Tag D u b j true ∧ phase D u b j = phase D t b i ∧
      marks D u j = marks D t i := by
  obtain ⟨_,_,tmap,umap,atU,eq⟩ := parallel st su same small tag
  obtain ⟨j,tg,le⟩ := umap.locate atU
  have mv : marks D u j = marks D t i := by rw [← umap.take j,le,eq]
  refine ⟨j,tg,?_,mv⟩
  obtain ⟨_,atI⟩ := tag.2
  obtain ⟨_,atJ⟩ := tg.2
  rw [tmap.count small (List.getElem?_eq_some_iff.mp atI).1.le,
      umap.count small (List.getElem?_eq_some_iff.mp atJ).1.le,mv]

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.matching
