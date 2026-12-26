import Kernels.MegaMoeEightGpus.DataDef
import Kernels.MegaMoeEightGpus.OwnEarly
import Kernels.MegaMoeEightGpus.LoadM
import Kernels.MegaMoeEightGpus.BetweenFetch
import Kernels.MegaMoeEightGpus.FineT
import Kernels.MegaMoeEightGpus.Told13

/-! # What is read before the farewell is not from after it

The bytes below 114,688 are used again, to add up the results. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}

theorem Finished.told (F : Finished W) : ToldAll W := World.told_all F.totals.toSums F.counted
theorem Finished.fetched (F : Finished W) : Fetched W := fun _ re _ _ hl => Run.fetched F.uses re hl
/-- A loader's copy copies its own read of the device's memory. -/
theorem fill_read (S : Sums W) (TN : ToldAll W) {c j g : Nat} {e i0 q : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (h : b.op = .copy q) : ∃ ls v, W.H.ev q = .unit i0 ⟨ls, .read .weak (.feed .src) v⟩ := by
  have hi := ev_lt F.issue
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨ls, ld, lf, u0, u1, k9, -⟩ := put_rec S F.line hi (past_of F.issue) hr (valid_ev TN F.issue) F.step
  obtain ⟨name, hinj, h2⟩ := W.named
  obtain ⟨t', n, u', j', rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 F.ev
  obtain ⟨rfl, rfl⟩ : t' = k.th t ∧ n = i := by
    obtain ⟨a, c', h11, h12, -⟩ := Prog.own_name h2 F.issue
    rw [h12] at h6; cases h6; cases h11; exact ⟨rfl, rfl⟩
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain ⟨-, h11⟩ := Access.mk.inj h7
  rw [h] at h11
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
  rw [k9] at h8
  obtain ⟨rfl, hun⟩ : u' = 0 ∧ un = [⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩, .signal (mb k t.1 (229472 + 8 * (g % 6))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1] ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) := by
    match u', h8 with
    | 0, h8 => exact ⟨rfl, (Option.some.inj h8).symm⟩
    | _ + 1, h8 => simp at h8
  have hb : b0.op = .copy 0 ∧ name q = .unit (k.th t) n 0 0 := by
    have hm := List.mem_of_getElem? h9
    rw [hun] at hm
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp [Op.mapR, Access.signal] at h11
      exact ⟨rfl, h11⟩
    · split at hm
      · cases hm
      · rw [List.mem_singleton] at hm; subst hm; simp [Op.mapR] at h11
  obtain ⟨i1, b1, q1, q2, q3⟩ := Prog.unit_ev h2 hb.2 hr (b0 := ⟨ls, .read .weak (.feed .src) u0⟩) (by rw [k9]; rfl)
  obtain rfl : i1 = i0 := hinj (q2.trans h6.symm)
  refine ⟨ls, u0, ?_⟩
  rw [q1]
  rcases b1 with ⟨f, op⟩
  obtain ⟨q4, q5⟩ := Access.mk.inj q3
  simp only at q4; subst q4
  cases op <;> simp [Op.mapR] at q5
  obtain ⟨rfl, rfl, rfl⟩ := q5; rfl
theorem Finished.first (F : Finished W) : ∀ c, ∀ o < 114688, FirstUse W c o :=
  (front F.told F.fetched (experts F.uses) fun c o h1 h2 => stage_first F.totals.toSums F.told (fun Z h => by
    obtain ⟨ls, v, h⟩ := fill_read F.totals.toSums F.told Z h
    exact F.num (by simp [Exec.Reads, Exec.acc?, h, Op.reads]) (by simp [Exec.obj, Exec.acc?, h, Op.obj])) F.runs F.sound c o h1 h2).1

/-- **What a use from before the farewell reads there is from before it, too.** -/
theorem first_old (F : Finished W) {r w : W.E} {c o : Nat} (h : W.H.rf w (sm k c o) r) (hr : Old W r) (ho : o < 114688) (hi : ¬W.H.IsInit w) : Old W w := by
  obtain ⟨hw, hrd, hl, hlr⟩ := W.ha.wf.rf_wf _ _ _ h
  obtain ⟨u, j, hof⟩ := of_any hi ⟨_, _, hl⟩
  by_cases h0 : cnt (W.st u) 5803 j = 0
  · exact ⟨u, j, hof, h0⟩
  obtain ⟨wr, n, L⟩ := late_use F.told F.fetched hof h0 (.inr hw) hl ho
  by_cases hne : r = w
  · subst hne; exact hr
  exact (W.ha.not_cause_rf h (old_late (F.first c o ho) hr (.inl hrd) hlr L hne)).elim
end Lachesis.MegaMoeEightGpus
