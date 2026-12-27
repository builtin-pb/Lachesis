import Kernels.GatedDelta.TruthEasy

/-! # Every lane knows its warp

The first three shuffles go well, so register 101 holds the warp's number wherever the launch is past them. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable (H : History k d) {t u : Thread k} {i j n : Nat} {r s : Rec}

/-- The count in the prologue, up to its third shuffle. -/
def early (i : Nat) : Nat := if i ≤ 69 then 0 else if i ≤ 72 then 1 else if i ≤ 73 then 2 else 3

theorem early_mask : (List.range 78).all (fun p => (line p).2.mask.isNone || p == 69 || p == 72 || p == 73) = true := by decide +kernel
theorem early_easy : [69, 72, 73].all (fun p => easy (line p).2) = true := by decide +kernel

theorem count_early : ∀ {i : Nat}, i ≤ 78 → i ≤ (H.runs t).length → (H.st t i).meets = early i
  | 0, _, _ => by rw [(H.st_tape t).zero]; rfl
  | i + 1, h, hi => by
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have ih := count_early (i := i) (by omega) (by omega)
    have hp := H.straight (t := t) (i := i) (by omega) (by omega)
    have T := H.st_tape t
    by_cases h3 : i = 69 ∨ i = 72 ∨ i = 73
    · rw [T.counts H.setup hr (H.easy_meets hr ?_), ih]
      · rcases h3 with rfl | rfl | rfl <;> rfl
      · rw [hp]; exact List.all_eq_true.1 early_easy i (by simpa using h3)
    · have hm : (line (H.st t i).pc).2.mask = none := by
        have := List.all_eq_true.1 early_mask i (List.mem_range.2 (by omega))
        rw [hp]
        simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at this
        rcases this with ((h | h) | h) | h
        · exact h
        all_goals exact (h3 (by omega)).elim
      rw [(T.mute H.setup hr hm).1, ih]
      simp only [early]; split_ifs <;> omega

/-- An offer at one of the first three counts is from the shuffle of that count. -/
theorem early_offer (hr : (H.runs t)[i]? = some r) (hm : ∃ l o ins, MeetR r l o ins) (hc : (H.st t i).meets < 3) :
    i ≤ 73 ∧ (i = 69 ∨ i = 72 ∨ i = 73) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have h1 : i ≤ 73 := by
    by_contra h
    have := (H.st_tape t).mono H.setup (i := 74) (j := i) (by omega) hi.le
    rw [H.count_early (by omega) (by omega)] at this
    simp [early] at this; omega
  refine ⟨h1, ?_⟩
  obtain ⟨l, o, ins, hx⟩ := hm
  have h2 := (H.offer hr hx).2.2.1
  rw [H.straight (by omega) hi.le] at h2
  have := List.all_eq_true.1 early_mask i (List.mem_range.2 (by omega))
  rw [h2] at this
  simpa [or_assoc] using this

theorem early_good (hr : (H.runs t)[i]? = some r) (hh : H.Here t i) (hi : i = 69 ∨ i = 72 ∨ i = 73) : r.fails = false := by
  have hlt := (List.getElem?_eq_some_iff.1 hr).1
  have hp := H.straight (t := t) (i := i) (by omega) hlt.le
  refine H.easy_good hr ?_ hh fun {u j s l o ins} h1 h2 hs hx hm => ?_
  · rw [hp]; exact List.all_eq_true.1 early_easy i (by simpa using hi)
  have hct := H.count_early (t := t) (i := i) (by omega) hlt.le
  have hj := (List.getElem?_eq_some_iff.1 hs).1
  obtain ⟨h3, h4⟩ := H.early_offer hs ⟨_, _, _, hx⟩ (by rw [hm, hct]; rcases hi with rfl | rfl | rfl <;> decide)
  have hcu := H.count_early (t := u) (i := j) (by omega) hj.le
  rw [hp, H.straight (by omega) hj.le]
  rw [hcu, hct] at hm
  rcases hi with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;> first | rfl | (revert hm; decide)

/-- The lane that a shuffle names is past the lines before it. -/
theorem shfl_past (hr : (H.runs t)[i]? = some r) (hh : H.Here t i) (he : easy (line (H.st t i).pc).2 = true) (hf : r.fails = false)
    (h1 : u.1 = t.1) (h2 : wp u = wp t) (hs : (H.runs u)[j]? = some s) (hx : ∃ l o ins, MeetR s l o ins) (hm : (H.st u j).meets = (H.st t i).meets) : H.Past u j := by
  obtain ⟨sem, x, hw⟩ := H.easy_waits hr he hf
  obtain ⟨e, he⟩ := hh i le_rfl hw
  obtain ⟨j', s', hs', ⟨o, ins, hx'⟩, hm', hp, -⟩ := H.mate he h1 h2
  obtain ⟨_, _, _, hx⟩ := hx
  rwa [H.once hs hs' hx hx' (hm.trans hm'.symm)]

/-- The prologue is never come back to. -/
theorem early_pc : ∀ {i : Nat}, i ≤ (H.runs t).length → (H.st t i).pc < 78 → i = (H.st t i).pc
  | 0, _, _ => by rw [(H.st_tape t).zero]; rfl
  | i + 1, hi, hp => by
    have T := H.st_tape t
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have hlt := T.lt H.setup hr
    have hc : closed [(0, 77)] [] = true := by decide +kernel
    have hs : ∀ {p}, inS [(0, 77)] p = true ↔ p < 78 := fun {p} => by simp [inS]; omega
    have h78 : 78 < Site.length := by decide
    rcases (T.went H.setup hr).goes with hg | hg
    · rcases closed_in hc hlt hg (hs.2 hp) with h | h
      · have := early_pc (i := i) (by omega) (hs.1 h)
        exact (H.straight (by have := hs.1 h; omega) hi).symm
      · cases h
    · rw [hg, H.setup.length t] at hp; omega

/-- What a shuffle of the prologue gives. -/
theorem early_shfl (past : H.Past t n) (hi : i < n) (hr : (H.runs t)[i]? = some r) {p x q sh a : Nat} {m : Src Nat} (hp : (H.st t i).pc = p) (h3 : p = 69 ∨ p = 72 ∨ p = 73)
    (hl : line p = (none, .shfl .idx x q (.reg a) (.imm sh) (.imm 31) m)) (hq : x ≠ q) {c : Nat} {K : Thread k → Regs}
    (kn : ∀ (u : Thread k) (m : Nat), m ≤ (H.runs u).length → H.Past u m → H.Known u m (K u)) (hc : ∀ u : Thread k, u.1 = t.1 → wp u = wp t → (K u).lookup a = some c) (lt : c < 2 ^ 32)
    (side : (Nat.blt p Site.length && inS (spanOf a) p) = true) : (H.st t (i + 1)).regs x = some c := by
  have hlt := (List.getElem?_eq_some_iff.1 hr).1
  have e := H.early_pc hlt.le (by omega)
  have hf := H.early_good hr (past i hi) (by omega)
  obtain ⟨u, j, v, s, h1, h2, -, h4, h5, h6, h7, h8, h9⟩ := H.shfl hr hf (by rw [hp]; exact hl) hq
  have pu := H.shfl_past hr (past i hi) (by rw [hp]; exact List.all_eq_true.1 early_easy p (by simpa using h3)) hf h1 h2 h4 h5 h6
  have := (kn u j (List.getElem?_eq_some_iff.1 h4).1.le pu).get le_rfl (h7.trans hp) a (hc u h1 h2) side
  rw [show (H.st u j).val (env k d u) (.reg a) = (H.st u j).regs a from rfl, this] at h8
  cases h8
  rw [h9, Nat.mod_eq_of_lt lt]

theorem wp_lt (H : History k d) (t : Thread k) : wp t < 12 := by
  have := H.setup.tid t
  change t.2.val / 32 < 12
  omega

theorem known_warp {t : Thread k} {n : Nat} (hn : n ≤ (H.runs t).length) (past : H.Past t n) :
    H.Known t n [(101, wp t), (99, wp t), (95, 1024), (94, 1024), (98, wp t), (97, t.2.val), (0, t.2.val)] := by
  have h1 : ∀ (u : Thread k) (m : Nat), m ≤ (H.runs u).length → H.Past u m → H.Known u m [(94, 1024), (98, wp u), (97, u.2.val), (0, u.2.val)] := fun u m hm _ =>
    (H.known_tid u hm).alu hm 68 rfl (by decide +kernel) rfl (by decide +kernel)
  have h2 : ∀ (u : Thread k) (m : Nat), m ≤ (H.runs u).length → H.Past u m → H.Known u m [(95, 1024), (94, 1024), (98, wp u), (97, u.2.val), (0, u.2.val)] := fun u m hm hp =>
    (h1 u m hm hp).add hm 95 1024 rfl (.inl (by decide +kernel)) fun {i r} hi hr hd => by
      rw [show defsOf 95 = [69] by decide +kernel, List.mem_singleton] at hd
      exact H.early_shfl hp hi hr hd (by simp) rfl (by decide) h1 (fun _ _ _ => rfl) (by decide) (by decide +kernel)
  have h3 : ∀ (u : Thread k) (m : Nat), m ≤ (H.runs u).length → H.Past u m → H.Known u m [(99, wp u), (95, 1024), (94, 1024), (98, wp u), (97, u.2.val), (0, u.2.val)] := fun u m hm hp =>
    (h2 u m hm hp).add hm 99 (wp u) rfl (.inl (by decide +kernel)) fun {i r} hi hr hd => by
      rw [show defsOf 99 = [72] by decide +kernel, List.mem_singleton] at hd
      exact H.early_shfl hp hi hr hd (by simp) rfl (by decide) h2 (fun v _ hv => by rw [← hv]; rfl) (by have := H.wp_lt u; omega) (by decide +kernel)
  exact (h3 t n hn past).add hn 101 (wp t) rfl (.inl (by decide +kernel)) fun {i r} hi hr hd => by
      rw [show defsOf 101 = [73] by decide +kernel, List.mem_singleton] at hd
      exact H.early_shfl past hi hr hd (by simp) rfl (by decide) h3 (fun v _ hv => by rw [← hv]; rfl) (by have := H.wp_lt t; omega) (by decide +kernel)

end History
end Lachesis.GatedDelta
