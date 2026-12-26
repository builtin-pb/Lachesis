import Kernels.MegaMoe.OthersB
import Kernels.MegaMoe.Others3
import Kernels.MegaMoe.HaltP

/-! # Nobody halts at the allocation

The pair's first block finds both allocators free, hands the place over by a byte and may wait until the second has taken it; the second waits for the byte. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

/-- How often warp 3 has been at the allocation, by line. -/
def w146 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 142, 0), (143, 147, 0), (147, 148, 1), (240, 245, 1), (246, 587, 1), (603, 872, 1), (891, 1170, 1), (5923, 5929, 1)]
theorem a146 : (tabX 192 [] w146 [(146, 1)] && aheadOk 192 w146 146 [119]) = true := by decide +kernel

namespace World
/-- The first lane of warp 3 of the pair's block of rank `r`. -/
theorem lead_is (hw : wp t = 3) (hu : wp u = 3) (h0 : ln t = 0) (h0' : ln u = 0) (hc : ld t.1 = ld u.1) (hr : rk t = rk u) : t = u :=
  thr_ext (by unfold ld at hc; unfold rk at hr; omega) (hw.trans hu.symm) (h0.trans h0'.symm)

/-- Warp 3 comes to the allocation. -/
theorem come_146 (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hw : wp t = 3) : W.Comes t 146 0 :=
  all_come S R (P := fun t => wp t = 3) (fun h h' => h.2.symm.trans h') (by decide +kernel) (by decide +kernel) (fun {t i} hw hs =>
    stand_ahead a146 ((by decide : ∀ r < 2, (192 : Nat).testBit (2 * 3 + r) = true) _ (rk_lt t) ▸ by rw [hw]) shuns_nil hs fun hr h => no_119 S R (List.mem_singleton.1 h) hr) (by decide) t hw

/-- What the allocation's record is, for a thread that is done with it or rests in it. -/
theorem alloc_at (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 146) (h : W.Done t i ∨ W.Rests t i) :
    ∃ rc rest, (W.runs t)[i]? = some rc ∧ AllocRest t (.meet t.1 (wp t) full (W.st t i).meets) rest ∧ ∀ q < rest.length, rc.own[q + 2]? = rest[q]? := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨hl, hn⟩ := at146 hr hpc
  have hm : (line (W.pc t i)).2.mask.isSome := by rw [show line (W.pc t i) = _ from hl]; rfl
  rcases h with hd | ⟨j, a, hh, hno⟩
  · have hf := W.all_good hr hm hd hp
    have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      rcases N.next with h1 | h1
      · exact h1
      · rw [h1.fail] at hf; cases hf
    obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set N hv hl hn
    refine ⟨_, rest, hr, h2, fun q hq => ?_⟩
    rcases meet_two (by fullmask) h1 with ⟨l2, h3⟩ | h3
    · rw [h3]; exact List.getElem?_append_left hq
    · exfalso; rw [fails_iff, h3] at hf; exact hf [.fail] (by simp) (by simp)
  · obtain ⟨-, -, rc, hr', hv, -⟩ := hh.wait hno
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set N hv hl hn
    obtain ⟨_, -, -, h3⟩ := hh.own_stage hno hr (by fullmask) h1
    exact ⟨_, rest, hr, h2, h3⟩

/-- Where a lane may rest in the allocation, and its record there. -/
theorem Halts.alloc (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) (hpc : W.pc t i = 146) :
    ∃ rc rest j', (W.runs t)[i]? = some rc ∧ AllocRest t (.meet t.1 (wp t) full (W.st t i).meets) rest ∧ (∀ q < rest.length, rc.own[q + 2]? = rest[q]?) ∧ j = j' + 2 ∧ rest[j']? = some [Ev.acc a] := by
  obtain ⟨rc, rest, hr, h1, h2⟩ := alloc_at h.lt h.past hpc (.inr ⟨_, _, h, hno⟩)
  have N := W.nx hr
  obtain ⟨hl, hn⟩ := at146 hr hpc
  obtain ⟨-, -, rc', hr', hv, -⟩ := h.wait hno
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  obtain ⟨x, told, pick, rest', ok, h3, h4⟩ := alloc_rest W.set N hv hl hn
  obtain ⟨j', rfl, ⟨m, hm⟩, h5⟩ := h.own_stage hno hr (by fullmask) h3
  refine ⟨_, rest', j', hr, h4, h5, rfl, ?_⟩
  obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 hm
  rw [h6]
  obtain ⟨y, rfl⟩ := h4.one h6
  rcases m with _ | m
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h7; rw [h7]
  · simp at h7
end World
end Lachesis.MegaMoe
