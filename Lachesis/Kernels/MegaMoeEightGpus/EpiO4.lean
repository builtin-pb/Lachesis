import Kernels.MegaMoeEightGpus.EpiO3
import Kernels.MegaMoeEightGpus.Full
import Kernels.MegaMoeEightGpus.Init
import Kernels.MegaMoeEightGpus.Heard

/-! # When the copies out of the rows' buffer are done

A lane waits for all its copies before a task's last barrier, line 5157; and before the third round's barrier, line 5002, for all but the newest, which is the second round's, as its warp elects one lane each time. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- A task of the first matrix, up to its last barrier: no way out but by it. -/
def firstL : List (Nat × Nat) := [(3478, 5161), (6492, 6497)]
theorem first_shut : ((List.range len).all fun p => !within firstL p || Nat.beq p 5160 || (Warp.succs p (line p).1 (line p).2).all (within firstL)) = true := by decide +kernel
theorem cp_lines : ∀ p ∈ rowCp, within firstL p = true ∧ line (p + 1) = (none, .groupCommit true) ∧ Warp.succs p (line p).1 (line p).2 = [p + 1] ∧ p < 5157 := by
  intro p hp
  simp only [rowCp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl, by decide +kernel, by decide⟩
theorem wait_lines : line 5157 = (none, .asyncWait (.group true 0)) ∧ line 5002 = (none, .asyncWait (.group true 1)) ∧ headOf 5160 ≤ 5157 ∧ headOf 5004 ≤ 5002 ∧ line 4602 = (none, .groupCommit true) := ⟨rfl, rfl, by decide +kernel, by decide +kernel, rfl⟩

theorem good_valid {j : Nat} {rc : Rec} (hr : (W.runs t)[j]? = some rc) (hf : rc.fails = false) : Valid (env k t) (W.st t j) rc (W.st t (j + 1)) := by
  rcases (W.nx hr).next with h | h
  · exact h
  · rw [h.fail] at hf; cases hf

/-- A plain event of a record: its thread has it, if it is past it. -/
theorem plain_there {i i1 : Nat} (hp : W.Past t i) (hlt : i1 < i) (hi : i1 < (W.runs t).length) {x : Ev Loc} {i0 : Instr Nat} (hl : line (W.pc t i1) = (none, i0)) (hs : ∀ (s : State) told pick, i0.step (env k t) s told pick = some (⟨[[x]], []⟩, s.adv)) : ∃ e', W.H.ev e' = .own t (t, i1) 0 x := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hv := N.takes (N.valid_of hl (hs _ ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h7⟩ := N.step_of hl hv
  rw [hs] at h7
  have hrc := (Prod.mk.inj (Option.some.inj h7)).1.symm
  exact hp i1 hlt ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.runs t i1 0 0 = some x)

/-- From a copy to the task's last barrier. -/
theorem first_until {i iu : Nat} (hi : iu < (W.runs t).length) (h : within firstL (W.pc t i) = true) (hle : i ≤ iu) (hT : tk W t iu = tk W t i) : ∀ m, i ≤ m → m ≤ iu → within firstL (W.pc t m) = true := by
  intro m h1
  induction m, h1 using Nat.le_induction with
  | base => exact fun _ => h
  | succ m h1 ih =>
    intro h2
    have h3 := ih (by omega)
    have h4 := List.all_eq_true.1 first_shut _ (List.mem_range.2 (show W.pc t m < len from (W.way t).pc_lt (by omega)))
    rw [h3, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h4
    rcases h4 with h5 | h4
    swap
    · exact List.all_eq_true.1 h4 _ (goes_in (by omega) rfl rfl)
    · exfalso
      have h6 : (W.st t m).pc ∈ barLs 2 := by rw [show (W.st t m).pc = 5160 from Nat.eq_of_beq_eq_true h5]; decide
      have h7 := cntL_mono (L := barLs 2) (st := W.st t) h1
      have h8 := cntL_mono (L := barLs 2) (st := W.st t) (show m + 1 ≤ iu from h2)
      rw [cntL_step, ite_eq_left h6] at h8
      change cntL _ _ _ = cntL _ _ _ at hT; omega

/-- What a copy issued is complete at a group wait behind enough commits. -/
theorem complete {i iw n : Nat} {i0 w x : W.E} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkGroup)) (hw : W.H.ev w = .own t (t, iw) 0 (.asyncWait (.group true n))) (hx : W.H.issueOf x = some i0) (hob : W.H.obj x = false) (hc : W.H.CommitsBetween true i0 w (n + 1)) : W.H.CompletedBy x w := by
  refine ⟨hob, .inr ⟨i0, .bulkGroup, ⟨hx, by simp [Exec.asyncOp, h0]⟩, ?_⟩⟩
  simp only [Exec.TrackedByArm, hw]
  exact ⟨by simp, hc⟩

/-- The commit right behind a copy. -/
theorem commit_next {i i' p : Nat} (hp : W.Past t i') (hi' : i' < (W.runs t).length) (hlt : i + 1 < i') (hpc : W.pc t i = p) (hm : p ∈ rowCp) : W.pc t (i + 1) = p + 1 ∧ ∃ c, W.H.ev c = .own t (t, i + 1) 0 (.commitGroup true) := by
  obtain ⟨-, h1, h2, -⟩ := cp_lines p hm
  have h3 : W.pc t (i + 1) = p + 1 := List.mem_singleton.1 (goes_in (by omega) hpc h2)
  exact ⟨h3, plain_there hp hlt (by omega) (by rw [h3]; exact h1) fun _ _ _ => rfl⟩

/-- **At a task's last barrier all its copies are done.** -/
theorem drained {i iu p : Nat} {i0 : W.E} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkGroup)) (hpc : W.pc t i = p) (hm : p ∈ rowCp) (hi : iu < (W.runs t).length) (hp : W.Past t iu) (hb : W.pc t iu ∈ barLs 2) (hT : tk W t iu = tk W t i) :
    ∃ iw < iu, W.pc t iw = 5157 ∧ ∃ w, W.H.ev w = .own t (t, iw) 0 (.asyncWait (.group true 0)) ∧ tk W t iw = tk W t i ∧ i < iw ∧ ∀ x, W.H.issueOf x = some i0 → W.H.obj x = false → W.H.CompletedBy x w := by
  have T := W.way t
  obtain ⟨h1, -, -, h2⟩ := cp_lines p hm
  have hlt : i < iu := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 hc) with h | h
    · have h3 := cntL_mono (L := barLs 2) (st := W.st t) (show iu + 1 ≤ i from h)
      rw [cntL_step, ite_eq_left (show (W.st t iu).pc ∈ barLs 2 from hb)] at h3
      change cntL _ _ _ = cntL _ _ _ at hT; omega
    · rw [h, hpc] at hb
      have : ∀ p ∈ rowCp, p ∉ barLs 2 := by decide
      exact this _ hm hb
  have h3 := first_until hi (by rw [hpc]; exact h1) hlt.le hT iu hlt.le le_rfl
  have h4 : W.pc t iu = 5160 := by
    have : ∀ q ∈ barLs 2, within firstL q = true → q = 5160 := by decide
    exact this _ hb h3
  obtain ⟨g1, g2, g3, -⟩ := T.at_ (q := 5157) hi.le h4 (by decide) wait_lines.2.2.1 (by decide)
  have g2 : W.pc t (iu - 3) = 5157 := g2
  have hst := (T.stretch (i := iu) (p := 5160) hi.le h4 (by decide)).2
  have hgap : i < iu - 3 := by
    by_contra hc
    have := hst (iu - i) (by have := wait_lines.2.2.1; omega)
    rw [show iu - (iu - i) = i by omega, show (W.st t i).pc = p from hpc] at this
    omega
  obtain ⟨c1, c, c2⟩ := commit_next (i := i) hp hi (by omega) hpc hm
  have hgap2 : i + 1 < iu - 3 := by
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ iu - 3 from hgap) with h | h
    · exact h
    · exfalso; rw [h, g2] at c1
      have : ∀ p ∈ rowCp, 5157 ≠ p + 1 := by decide
      exact this _ hm c1
  obtain ⟨w, hw⟩ := plain_there (t := t) (i1 := iu - 3) (x := .asyncWait (.group true 0)) hp (by omega) (by omega) (by rw [g2]; exact wait_lines.1) fun _ _ _ => rfl
  refine ⟨iu - 3, by omega, g2, w, hw, ?_, hgap, fun x hx hob => complete h0 hw hx hob ⟨c, po h0 c2 (.inl (Nat.lt_succ_self i)), ⟨_, _, _, c2⟩, po c2 hw (.inl hgap2)⟩⟩
  have a1 := cntL_mono (L := barLs 2) (st := W.st t) hgap.le
  have a2 := cntL_mono (L := barLs 2) (st := W.st t) (show iu - 3 ≤ iu by omega)
  change cntL _ _ _ = cntL _ _ _ at hT ⊢; omega

theorem second_lines : soleOk 4035 4041 = true ∧ soleOk 4594 4602 = true ∧ straightOk 4594 4602 = true ∧ domOk 4604 [(4605, 5005)] = true ∧ predT 4604 = [4578, 4580, 4590, 4603] ∧ (cutOf 4604).isSome ∧ predT 4603 = [4598, 4602] ∧ (cutOf 4603).isSome ∧ headOf 4598 ≤ 4594 ∧ headOf 4041 ≤ 4035 ∧
    (∀ p ∈ [4578, 4580, 4590], ∀ w ∈ [8, 12], ∀ r < 2, (roleAt p).testBit (2 * w + r) = false) ∧ (∀ j < 32, (roleAt 4041).testBit j = true → j / 2 = 8 ∨ j / 2 = 12) ∧ (∃ x c m, line 4594 = (none, .elect x c m) ∧ x ≠ c) ∧ ∃ x c m, line 4035 = (none, .elect x c m) ∧ x ≠ c := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, rfl, by decide⟩, ⟨_, _, _, rfl, by decide⟩⟩

/-- **At the third round's barrier the first round's copy is done**: its lane has ended two groups since. -/
theorem drained3 {i iu : Nat} {i0 : W.E} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkGroup)) (hpc : W.pc t i = 4041) (hi : iu < (W.runs t).length) (hp : W.Past t iu) (hb : W.pc t iu = 5004) (hT : tk W t iu = tk W t i) (hlt : i < iu) :
    ∃ iw < iu, W.pc t iw = 5002 ∧ ∃ w, W.H.ev w = .own t (t, iw) 0 (.asyncWait (.group true 1)) ∧ tk W t iw = tk W t i ∧ ∀ x, W.H.issueOf x = some i0 → W.H.obj x = false → W.H.CompletedBy x w := by
  have T := W.way t
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, ⟨x2, c2', m2, l2, n2⟩, x1, c1', m1, l1, n1⟩ := second_lines
  have hil : i < (W.runs t).length := by omega
  have hpi : W.Past t i := hp.mono hlt.le
  have hwp : wp t = 8 ∨ wp t = 12 := by
    have h := s12 (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) (by rw [← hpc]; exact role hil hpi (by rw [hpc]; decide))
    have := rk_lt t; omega
  -- the first election
  obtain ⟨-, e1, e2, -, -, -, l0, e4, e5⟩ := sole hil hpc (W.clean hpi) s1
  generalize hj1 : i - (4041 - 4035) = j1 at e2
  -- between the copy and the barrier the lane comes to line 4604, from line 4603
  obtain ⟨j0, f1, f2, f3⟩ := T.since_dom s4 hi.le (by rw [show (W.st t iu).pc = 5004 from hb]; decide) (by rw [show (W.st t iu).pc = 5004 from hb]; decide)
  have f2 : W.pc t j0 = 4604 := f2
  have hij0 : i < j0 := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 hc) with h | h
    · have := f3 i h hlt.le
      rw [show (W.st t i).pc = 4041 from hpc] at this; revert this; decide
    · rw [h, hpc] at f2; cases f2
  obtain ⟨m, rfl⟩ : ∃ m, j0 = m + 1 := ⟨j0 - 1, by omega⟩
  have hm : m < (W.runs t).length := by omega
  have h9 : W.pc t m = 4603 := by
    have h := came_from W hm f2 (by decide) (by decide) s6
    rw [s5] at h
    by_contra hc
    have hmem : W.pc t m ∈ [4578, 4580, 4590] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega
    have h24 : 24 ≤ W.pc t m ∧ W.pc t m < 6503 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    have hro := role hm (hp.mono (by omega)) h24
    rw [s11 _ hmem _ (by rcases hwp with h | h <;> rw [h] <;> decide) _ (rk_lt t)] at hro; cases hro
  have him : i < m := by
    rcases Nat.lt_or_eq_of_le (show i ≤ m by omega) with h | h
    · exact h
    · rw [← h, hpc] at h9; cases h9
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : n < (W.runs t).length := by omega
  have h10 := came_from W hn h9 (by decide) (by decide) s8
  rw [s7] at h10
  have h11 : W.pc t n = 4602 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
    rcases h10 with h10 | h10
    · exfalso
      -- the lane elected would have gone on
      obtain ⟨g1, g2, g3, g4⟩ := T.at_ (q := 4594) hn.le h10 (by decide) s9 (by decide)
      generalize hj2 : n - (4598 - 4594) = j2 at g2 g3 g4
      have g2 : W.pc t j2 = 4594 := g2
      have hl : line (W.pc t j2) = (none, .elect x2 c2' m2) := by rw [g2]; exact l2
      have hf := W.clean hp (show j2 < iu by omega) (List.getElem?_eq_getElem g3) (by rw [hl]; rfl)
      obtain ⟨l, -, ⟨l1', r4, r5⟩, r1, -⟩ := elect_gives g3 hl n2 (good_valid (List.getElem?_eq_getElem g3) hf) hf
      have r3 := T.gave g3 (k := 0) (r := x2) (by rw [show (W.st t j2).pc = 4594 from g2, l2]; rfl) (by decide)
      rw [e4] at r4
      rw [show (W.st t j2).pc = 4594 from g2, r1, Option.getD_some, ← r5, ← Option.some.inj r4, e5] at r3
      have := (goes_on s2 s3 hm (by rw [h9]; decide) g2 (by omega) (W.clean (hp.mono (by omega))) r3 (by decide) 5 (by decide)).2
      rw [show j2 + 5 = n + 1 by omega, h9] at this; omega
    · exact h10
  have hin : i < n := by
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with h | h
    · exact h
    · rw [← h, hpc] at h11; cases h11
  -- the two commits and the wait
  obtain ⟨c1, c, c2⟩ := commit_next (i := i) hp hi (by omega) hpc (by decide)
  have hin2 : i + 1 < n := by
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ n from hin) with h | h
    · exact h
    · rw [h, h11] at c1; cases c1
  obtain ⟨c', c3⟩ := plain_there (t := t) (i1 := n) (x := .commitGroup true) hp (by omega) hn (by rw [h11]; exact wait_lines.2.2.2.2) fun _ _ _ => rfl
  obtain ⟨g1, g2, g3, -⟩ := T.at_ (q := 5002) hi.le hb (by decide) wait_lines.2.2.2.1 (by decide)
  have g2 : W.pc t (iu - 2) = 5002 := g2
  have hnw : n < iu - 2 := by
    by_contra hc
    have hst := (T.stretch (i := iu) (p := 5004) hi.le hb (by decide)).2 (iu - n) (by have := wait_lines.2.2.2.1; omega)
    rw [show iu - (iu - n) = n by omega, show (W.st t n).pc = 4602 from h11] at hst; omega
  obtain ⟨w, hw⟩ := plain_there (t := t) (i1 := iu - 2) (x := .asyncWait (.group true 1)) hp (by omega) (by omega) (by rw [g2]; exact wait_lines.2.1) fun _ _ _ => rfl
  refine ⟨iu - 2, by omega, g2, w, hw, ?_, fun x hx hob => complete h0 hw hx hob ⟨c, po h0 c2 (.inl (Nat.lt_succ_self i)), ⟨_, _, _, c2⟩, c', po c2 c3 (.inl hin2), ⟨_, _, _, c3⟩, po c3 hw (.inl hnw)⟩⟩
  have a1 := cntL_mono (L := barLs 2) (st := W.st t) (show i ≤ iu - 2 by omega)
  have a2 := cntL_mono (L := barLs 2) (st := W.st t) (show iu - 2 ≤ iu by omega)
  change cntL _ _ _ = cntL _ _ _ at hT ⊢; omega
end Lachesis.MegaMoeEightGpus.Epi
