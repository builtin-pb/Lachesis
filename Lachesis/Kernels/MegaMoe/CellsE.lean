import Kernels.MegaMoe.CellsD
import Kernels.MegaMoe.OthersS
import Proofs.Kit.Allocator.History

/-! # The grant is there, and comes before the free -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i i' j j' c c' : Nat} {e e' f g : W.E} {b : Access Loc Empty .thread} {y : Ev Loc}

namespace World
theorem in_runs (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨_, _, _, h1, h2, -⟩ := own_pos h; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1

/-- The allocation comes before the last arrival of the opening. -/
theorem lt240 {i0 iu : Nat} (h0 : i0 < (W.runs u).length) (h1 : W.pc u i0 = 146) (h2 : W.pc u iu = 240) (h3 : iu < (W.runs u).length) : i0 < iu := by
  by_contra hc
  have h7 := (W.way u).pot clu_pot h0.le ((W.way u).pc_lt h0) (a := 2) (by rw [show (W.st u i0).pc = 146 from h1]; decide)
  have h8 := (W.way u).pot clu_pot (i := iu) h3.le ((W.way u).pc_lt h3) (a := 2) (by rw [show (W.st u iu).pc = 240 from h2]; decide)
  have h9 : iu ≠ i0 := fun e => by rw [e, h1] at h2; cases h2
  have h10 := weigh_mono (st := W.st u) (w := clus) (by decide) (i := iu + 1) (j := i0) (by omega)
  rw [weigh_succ, show (W.st u iu).pc = 240 from h2, show wt clus 240 = 1 by decide] at h10
  omega

/-- **What is done in the allocation comes before what any thread of the pair does behind the opening**: before its last wait there, which lies before. -/
theorem early (hg : W.H.ev g = .own u (u, i') j' (.acc b)) (h1 : W.pc u i' = 146) (he : W.H.ev e = .own t (t, i) j y) (h2 : 242 ≤ W.pc t i) (hc : ld u.1 = ld t.1) :
    ∃ (q : W.E) (it : Nat) (v : Val), it < i ∧ W.H.ev q = .own t (t, it) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) ∧ W.H.BaseCause g q := by
  obtain ⟨a, q, iu, it, v, v', h3, h4, -, h5, h6, -, h7⟩ := dawned he h2 hc
  exact ⟨q, it, v', h3, h6, (BaseCause.of_po_acc (po hg h5 (.inl (lt240 (in_runs hg) h1 h4 (in_runs h5)))) hg h5).path h7⟩

/-- What a thread did before comes before its step at an allocator. -/
theorem to_alloc (h : W.H.ev e = .own t (t, i) j y) (h' : W.H.ev f = .own t (t, i') j' (.acc b)) (hlt : i < i') (hy : W.H.tcgen05 e = false) (hb : W.H.allocator f = true) : W.H.BasePath e f :=
  CausalPo.base ⟨po h h' (.inl hlt), not_allocator hy, .inr (.inr (.inr hb))⟩

theorem grant_free (hg : W.H.ev g = .own u (u, i') j' (.acc b)) (h1 : W.pc u i' = 146) {b' : Access Loc Empty .thread} (hf : W.H.ev f = .own t (t, i) j (.acc b')) (h2 : W.pc t i = 5399) (hb : W.H.allocator f = true) (hc : ld u.1 = ld t.1) : W.H.BaseCause g f := by
  obtain ⟨q, it, v, h3, h4, h5⟩ := early hg h1 hf (by rw [h2]; decide) hc
  exact h5.path (to_alloc h4 hf h3 (by simp [Exec.tcgen05, h4]) hb)

/-- **The grant is there**, of both blocks' cells, once anybody of the pair is past the opening. -/
theorem granted (he : W.H.ev e = .own t (t, i) j y) (h2 : 242 ≤ W.pc t i) :
    ∃ (u : Thread k) (i0 : Nat) (v0 v2 : Val) (cs : List Loc) (g0 g2 : W.E), u.1.val = ld t.1 ∧ ln u = 0 ∧ W.pc u i0 = 146 ∧ W.H.ev g0 = .own u (u, i0) 2 (.acc (grantA (ld t.1) 0 v0)) ∧
      W.H.ev g2 = .own u (u, i0) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v2⟩) ∧ ∀ l, l ∈ cs ↔ CellOf (ld t.1) l ∨ CellOf (ld t.1 + 1) l := by
  have h148 : ld t.1 < 148 := by have := W.set.cta t; unfold ld; omega
  obtain ⟨u, h1, h2w, h3⟩ := thread W (ld t.1) 3 0 h148 (by decide) (by decide)
  obtain ⟨a, q, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned he h2 (u := u) (by rw [h1]; unfold ld; omega)
  have hpa := past_of h7
  have hiu := in_runs h7
  obtain ⟨m, rfl⟩ : ∃ m, iu = m + 1 := by
    cases iu with
    | zero => exact absurd ((W.way u).pc0.symm.trans h5) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs u).length := by omega
  have hpr := came_from W hm h5 (by decide) (by decide +kernel)
  obtain ⟨a1, a2, a3, a4⟩ := edges240
  rw [a1] at hpr
  have h147 : W.pc u m = 147 := by
    by_contra hc
    have h24 : 24 ≤ W.pc u m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr; omega
    have hrole := role hm (hpa.mono (Nat.le_succ m)) h24
    have hmem : W.pc u m ∈ [126, 137, 142, 149, 154, 239] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr ⊢; tauto
    rw [h2w, a2 _ hmem _ (rk_lt u)] at hrole; cases hrole
  obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 146) hm.le h147 (by decide) a3 (by decide)
  obtain ⟨i0, h0⟩ : ∃ i0, i0 = m - (147 - 146) := ⟨_, rfl⟩
  rw [← h0] at m2 m3
  have hi0 : i0 < m + 1 := by omega
  have hp0 : W.Past u i0 := hpa.mono hi0.le
  have hr := List.getElem?_eq_getElem m3
  have Nx := W.nx hr
  obtain ⟨hl, hn⟩ := at146 hr m2
  have hf := W.all_good hr (by rw [show line (W.pc u i0) = _ from hl]; rfl) (hpa i0 hi0) hp0
  have hv : Valid (env k d u) (W.st u i0) (W.runs u)[i0] (W.st u (i0 + 1)) := by
    rcases Nx.next with h | h
    · exact h
    · rw [h.fail] at hf; cases hf
  have hld : ld u.1 = ld t.1 := by rw [h1]; unfold ld; omega
  obtain ⟨bb, v0, v2, cs, r2, r3, hb, hcs⟩ := alloc_even W.set Nx hv hl hn h3 (by unfold rk; rw [h1]; unfold ld; omega) (.inl hf)
  rw [hld] at r2 hcs
  obtain ⟨g0, hg0⟩ := hpa i0 hi0 ((own_of hr).2 (by rw [r2]; rfl) : ownAt W.runs u i0 2 0 = some _)
  obtain ⟨g2, hg2⟩ := hpa i0 hi0 ((own_of hr).2 (by rw [r3]; rfl) : ownAt W.runs u i0 3 0 = some _)
  obtain rfl := room_zero hg0 hb
  exact ⟨u, i0, v0, v2, cs, g0, g2, h1, h3, m2, hg0, hg2, hcs rfl⟩
end World
end Lachesis.MegaMoe
