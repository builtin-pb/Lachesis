import Proofs.FA4Clc.Output.Touch

/-!
# Passing a half-tile between correction and epilogue

The output warp waits for all correction lanes. Every correction
lane waits for the return before reusing that half on another tile.
The phases count tiles within the CTA's response stream.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow
open FA4 (Point Profile Thread prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (Link)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {g r i i' k u : Nat} {z : Bool} {e j x : E} {p q : Point}

theorem tail_lt {a b : Nat} (lt : a < b) : tail w i a < tail w i b :=
  .inr ⟨rfl,.inr ⟨rfl,lt⟩⟩

theorem store_bounds (hg : g < 2) (u : Nat) :
    241+13*g < storePC g u ∧ storePC g u < 253+7*g := by
  unfold storePC
  split <;> omega

variable (H : Context w f tape G)
include H

private theorem Context.arrive {b n m a : Nat} (same : t.1 = t'.1)
    (hx : Routing.Site w f t p (.arrive b n a)) (hy : Routing.Site w f t' q (.wait b m))
    (hr : f.reached t' q) (hlt : n < m) : Link f G t p t' q := by
  obtain ⟨-,x,y,h1,h2,-,ho,hs,ha,hc⟩ := H.flow.hand hy rfl hr same hx rfl hlt
  have hb := Exec.Obs.path H.run.admitted ho hs
  exact ⟨x,y,0,1,h1,h2,hb,ha,hc⟩

theorem Drain.publish (h : Drain w f G t i g u j e)
    (home : t'.1 = w.home) (lane : t'.2.val/128 = 2) (hi : i' ≤ i) :
    Link f G t' (tail w i' (6216+354*g)) t (tail w i (241+13*g)) := by
  have send := (Routing.correction (f := f) home (hi.trans h.tile) lane h.half).1
  have wait := (Routing.epilogue (f := f) h.home h.tile h.warp h.half).1
  have done := prior_reached (H.chart.prior wait) h.payload.point.reached (tail_lt (store_bounds h.half u).1)
  exact H.arrive (home.trans h.home.symm) send wait done (Nat.lt_succ_of_le hi)

theorem Drain.returned (h : Drain w f G t i g u j e)
    (next : Write w f G t' i' g r k z x) (hi : i < i') :
    Link f G t (tail w i (264+3*g)) t' (tail w i' (5873+352*g)) := by
  have send := (Routing.epilogue (f := f) h.home h.tile h.warp h.half).2
  have wait := (Routing.correction (f := f) next.home next.tile next.lane next.half).2
  have done := prior_reached (H.chart.prior wait) next.point.reached (tail_lt (vector_bounds next.half next.vector z).1)
  exact H.arrive (h.home.trans next.home.symm) send wait done hi

theorem Context.correction_fence (home : t.1 = w.home) (lane : t.2.val/128 = 2)
    (tile : i ≤ w.stream.extra) (hg : g < 2) (done : f.reached t (tail w i (6216+354*g))) :
    ∃ a n, At f G t (tail w i (6212+354*g)) 0 a ∧ G.ev a = .own t (t,n) 0 proxy := by
  have pos : f.Prior d t (tail w i (6212+354*g)) :=
    H.chart.extra home tile (.inl ⟨lane,by
      rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> decide⟩)
  have used := prior_reached pos done (tail_lt (by omega))
  exact H.mark home (List.mem_flatMap.mpr ⟨g,List.mem_range.mpr hg,List.mem_cons_self⟩) used

theorem Context.committed (home : t.1 = w.home) (warp : t.2.val/32 = 13)
    (tile : i ≤ w.stream.extra) (hg : g < 2) (done : f.reached t p)
    (lt : tail w i (253+7*g) < p) :
    ∃ a n, At f G t (tail w i (253+7*g)) 0 a ∧ G.ev a = .own t (t,n) 0 (.commitGroup true) := by
  have pos : f.Prior d t (tail w i (253+7*g)) :=
    H.chart.extra home tile (.inr ⟨warp,by
      rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> decide⟩)
  exact H.mark home (List.mem_flatMap.mpr ⟨g,List.mem_range.mpr hg,by simp⟩) (prior_reached pos done lt)

theorem Context.group_wait (home : t.1 = w.home) (warp : t.2.val/32 = 13)
    (tile : i ≤ w.stream.extra) (hg : g < 2) (done : f.reached t (tail w i (262+4*g))) :
    ∃ a n, At f G t (tail w i (261+4*g)) 0 a ∧
      G.ev a = .own t (t,n) 0 (.asyncWait (.groupRead (1-g))) := by
  have pos : f.Prior d t (tail w i (261+4*g)) :=
    H.chart.extra home tile (.inr ⟨warp,by
      rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> decide⟩)
  have used := prior_reached pos done (tail_lt (by omega))
  exact H.mark home (List.mem_flatMap.mpr ⟨g,List.mem_range.mpr hg,by simp⟩) used

theorem Context.epilogue_fence (home : t.1 = w.home) (warp : t.2.val/32 = 13)
    (tile : i ≤ w.stream.extra) (hg : g < 2) (done : f.reached t (tail w i (264+3*g))) :
    ∃ a n, At f G t (tail w i (262+4*g)) 0 a ∧ G.ev a = .own t (t,n) 0 proxy := by
  have pos : f.Prior d t (tail w i (262+4*g)) :=
    H.chart.extra home tile (.inr ⟨warp,by
      rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> decide⟩)
  have used := prior_reached pos done (tail_lt (by omega))
  exact H.mark home (List.mem_flatMap.mpr ⟨g,List.mem_range.mpr hg,by simp⟩) used

end Lachesis.FA4Clc.Proof.Output
