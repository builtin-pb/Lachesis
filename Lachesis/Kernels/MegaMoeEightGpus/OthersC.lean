import Kernels.MegaMoeEightGpus.Others3
import Kernels.MegaMoeEightGpus.CellsE

/-! # What the pair's two first lanes of warp 3 have done of the allocation

The first finds the pair's allocator free, hands the place over by a byte and may wait until the second has taken it; the second waits for the byte. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j n : Nat} {a : Access Loc Empty .thread} {l : Loc}

/-- How often warp 3 has been at the allocation, by line. -/
def w146 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 142, 0), (143, 147, 0), (147, 148, 1), (277, 283, 1), (284, 800, 1), (816, 856, 1), (875, 1088, 1), (6486, 6492, 1)]
theorem a146 : (tabX 192 [] w146 [(146, 1)] && aheadOk 192 w146 146 [119]) = true := by decide +kernel
theorem mask146 : ∀ r < 2, (192 : Nat).testBit (2 * 3 + r) = true := by decide

/-- The two lists of stages, stage by stage. -/
theorem even_at {c0 c b : Nat} {l : Loc} {v0 v2 v3 v4 v5 : Val} {cs : List Loc} {m : List (List (Ev Loc))} (hm : m = [] ∨ ∃ v, m = [[.acc (handA k c .eq v)]]) {q : Nat} {y : Access Loc Empty .thread}
    (h : ([[.acc (grantA k c b v0)], [.acc ⟨cs, .rmw .weak (.alloc b 16) none v2⟩], [.acc (handA k c .eq v3)], [.acc (giveA k c (b + 1))], [.acc (colA k c0 b)]] ++ m ++ [[.acc (lastA l v4)], [.acc (allA l v5)]] : List (List (Ev Loc)))[q]? = some [.acc y]) :
    q = 0 ∧ y = grantA k c b v0 ∨ q = 1 ∧ y = ⟨cs, .rmw .weak (.alloc b 16) none v2⟩ ∨ q = 2 ∧ y = handA k c .eq v3 ∨ q = 3 ∧ y = giveA k c (b + 1) ∨ q = 4 ∧ y = colA k c0 b ∨
      (q = 5 ∧ ∃ v, y = handA k c .eq v) ∨ 5 ≤ q ∧ (y = lastA l v4 ∨ 6 ≤ q ∧ y = allA l v5 ∧ q = m.length + 6) := by
  rcases hm with rfl | ⟨v, rfl⟩ <;> rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> simp at h <;> subst h <;> simp
theorem odd_at {c c0 : Nat} {l : Loc} {v0 v1 v2 : Val} {x : Nat} {q : Nat} {y : Access Loc Empty .thread}
    (h : ([[.acc (handA k c .ne v0)], [.acc (colA k c0 x)], [.acc (giveA k c 0)], [.acc (lastA l v1)], [.acc (allA l v2)]] : List (List (Ev Loc)))[q]? = some [.acc y]) :
    q = 0 ∧ y = handA k c .ne v0 ∨ q = 1 ∧ y = colA k c0 x ∨ q = 2 ∧ y = giveA k c 0 ∨ q = 3 ∧ y = lastA l v1 ∨ q = 4 ∧ y = allA l v2 := by
  rcases q with _ | _ | _ | _ | _ | q <;> simp at h <;> subst h <;> simp

namespace World
/-- Warp 3 comes to the allocation. -/
theorem come_146 (S : W.Stopped) (hw : wp t = 3) : W.Comes t 146 0 :=
  all_come S (P := fun t => wp t = 3) (fun h h' => h.2.symm.trans h') (by decide +kernel) (by decide +kernel) (fun {t i} hw hs =>
    stand_ahead a146 (by rw [show wp t = 3 from hw]; exact mask146 _ (rk_lt t)) shuns_nil hs fun hr h => no_119 S (List.mem_singleton.1 h) hr) (by decide) t hw

/-- What the allocation's record is, for a thread that is done with it or rests in it. -/
theorem alloc_at (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 146) (h : W.Done t i ∨ W.Rests t i) :
    ∃ rc rest, (W.runs t)[i]? = some rc ∧ AllocRest t (k.own (.meet t.1 (wp t) full (W.st t i).meets)) rest ∧ ∀ q < rest.length, rc.own[q + 2]? = rest[q]? := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at146 hr hpc
  have hm : (line (W.pc t i)).2.mask.isSome := by rw [show line (W.pc t i) = _ from hl]; rfl
  rcases h with hd | ⟨j, a, hh, hno⟩
  · have hf := W.all_good hr hm hd hp
    have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      rcases N.next with h1 | h1
      · exact h1
      · rw [h1.fail] at hf; cases hf
    obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set N hv hl ha hn
    rw [meet_word] at h2
    refine ⟨_, rest, hr, h2, fun q hq => ?_⟩
    rcases meet_two h1 with ⟨l2, -, h3⟩ | h3
    · rw [h3]; exact List.getElem?_append_left hq
    · exfalso; rw [fails_iff, h3] at hf; exact hf [.fail] (by simp) (by simp)
  · obtain ⟨-, -, rc, hr', hv, -⟩ := hh.wait hno
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set N hv hl ha hn
    rw [meet_word] at h2
    obtain ⟨_, -, -, h3⟩ := hh.own_stage hno hr h1 (N.whole hl rfl)
    exact ⟨_, rest, hr, h2, h3⟩

/-- Where a lane may rest in the allocation, and its record there. -/
theorem Halts.alloc (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) (hpc : W.pc t i = 146) :
    ∃ rc rest j', (W.runs t)[i]? = some rc ∧ AllocRest t (k.own (.meet t.1 (wp t) full (W.st t i).meets)) rest ∧ (∀ q < rest.length, rc.own[q + 2]? = rest[q]?) ∧ j = j' + 2 ∧ rest[j']? = some [Ev.acc a] := by
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at146 hr hpc
  obtain ⟨x, told, pick, rest, ok, h3, h4⟩ := alloc_rest W.set N hv hl ha hn
  rw [meet_word] at h4
  obtain ⟨j', rfl, ⟨m, hm⟩, h5⟩ := h.own_stage hno hr h3 (N.whole hl rfl)
  refine ⟨_, rest, j', hr, h4, h5, rfl, ?_⟩
  obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 hm
  rw [h6]
  obtain ⟨y, rfl⟩ := h4.one h6
  rcases m with _ | m
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h7; rw [h7]
  · simp at h7

/-- What a first lane of warp 3 has done of its allocation, up to the stage `N` where it rests, if it does. -/
theorem lead_at (h : W.Comes u 146 0) : ∃ (i : Nat) (rc : Rec) (rest : List (List (Ev Loc))) (N : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 146 ∧ (W.runs u)[i]? = some rc ∧ AllocRest u (k.own (.meet u.1 (wp u) full (W.st u i).meets)) rest ∧ (∀ q < rest.length, rc.own[q + 2]? = rest[q]?) ∧
    (∀ {q : Nat} {y : Ev Loc}, q < N → rest[q]? = some [y] → ∃ e, W.H.ev e = .own u (u, i) (q + 2) y) ∧ (rest.length ≤ N ∨ ∃ a, rest[N]? = some [.acc a] ∧ W.Halts u i (N + 2) a ∧ ¬W.AtMeet u i a) := by
  obtain ⟨i, hi, hp, hpc, -, h⟩ := h
  rcases h with hd | ⟨j, a, hh, hno⟩
  · obtain ⟨rc, rest, hr, h1, h2⟩ := alloc_at hi hp hpc (.inl hd)
    refine ⟨i, rc, rest, rest.length, hi, hp, hpc, hr, h1, h2, fun {q y} hq hy => ?_, .inl le_rfl⟩
    exact hd ((own_of hr).2 (by rw [h2 q hq, hy]; rfl) : ownAt W.X.all u i (q + 2) 0 = some y)
  · obtain ⟨rc, rest, j', hr, h1, h2, rfl, h3⟩ := hh.alloc hno hpc
    refine ⟨i, rc, rest, j', hi, hp, hpc, hr, h1, h2, fun {q y} hq hy => ?_, .inr ⟨a, h3, hh, hno⟩⟩
    have hq' := (List.getElem?_eq_some_iff.1 hy).1
    exact hh.before (j' := q + 2) (m := 0) (by omega) ((own_of hr).2 (by rw [h2 q hq', hy]; rfl))

/-- The first lane of the pair's other block, or of a thread's own. -/
theorem lead_of (W : World k C) (t : Thread k) {r : Nat} (hr : r < 2) : ∃ u : Thread k, wp u = 3 ∧ ln u = 0 ∧ rk u = r ∧ ld u.1 = ld t.1 := by
  have := W.set.cta t
  obtain ⟨u, h1, h2, h3⟩ := W.thread (ld t.1 + r) 3 0 (by unfold ld; omega) (by decide) (by decide)
  exact ⟨u, h2, h3, by unfold rk; rw [h1]; unfold ld; omega, by rw [h1]; unfold ld; omega⟩
end World
end Lachesis.MegaMoeEightGpus
