import Kernels.GatedDelta.TruthOnly

/-! # The output's copies and the edits of its map

What the elected lane did to the map before the barrier that a copying lane passed last is before the
copy's read of the map, and what it does after is after it. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t L : Thread k} {n i j : Nat} {r : Rec}

/-- A line that records one event. -/
theorem act (hi : i < (H.runs t).length) (past : H.Past t (i + 1)) {p : Nat} (hp : (H.st t i).pc = p) {a : Instr Nat} (hl : line p = (none, a)) {x : Ev Loc} {z : State}
    (hs : ∀ u v, Instr.step (env k d t) (H.st t i) u v a = some (⟨[[x]], []⟩, z)) : ∃ e, H.X.ev e = .own t (t, i) 0 x := by
  have T := H.st_tape t
  have hr := List.getElem?_eq_getElem hi
  have hc := T.fetch H.setup hr
  subst hp
  rw [hl] at hc
  have h : ∃ u v, Instr.step (env k d t) (H.st t i) u v a = some ((H.runs t)[i], H.st t (i + 1)) := by
    rcases T.next hr with hv | hn
    · exact Flow.took hc rfl hv
    · exfalso
      have can : Can (env k d t) (H.st t i) a := ⟨.all, .all, by rw [hs]; exact ⟨_, _, rfl⟩⟩
      obtain ⟨_, _, hz⟩ := can.valid hc rfl
      exact hn.noStep.2 _ _ hz
  obtain ⟨u, v, h⟩ := h
  rw [hs] at h
  have h := (Prod.mk.inj (Option.some.inj h)).1
  exact past i (by omega) i le_rfl (p := 0) (q := 0) (by rw [own_at hr, ← h]; rfl)

theorem lines3 {p : Nat} (h : lineMap p = 3) : (p ∈ seedLines → 6437 ≤ p ∧ p ≤ 6448) ∧ (p ∈ editLines → 6508 ≤ p ∧ p ≤ 6527) := by
  have key : seedLines.all (fun p => !(lineMap p == 3) || Nat.ble 6437 p && Nat.ble p 6448) = true ∧ editLines.all (fun p => !(lineMap p == 3) || Nat.ble 6508 p && Nat.ble p 6527) = true := by decide +kernel
  constructor <;> intro hp
  · have := List.all_eq_true.1 key.1 p hp
    simpa [h] using this
  · have := List.all_eq_true.1 key.2 p hp
    simpa [h] using this

/-- The length that goes into the output's map is that of a map of the step or less. -/
theorem out_dims (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ i < n, H.Edits t 3 i → isDim (H.st t i).pc = true → 0 < H.num t i (dimReg (H.st t i).pc) ∧ H.num t i (dimReg (H.st t i).pc) ≤ T k := by
  intro i hi he hd
  have hp : (H.st t i).pc = 6513 := by
    have h1 := (lines3 he.2.1).2 he.1
    simp only [isDim, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hd
    omega
  have T' := H.st_tape t
  have K := (Known.nil (H := H) (t := t) (n := n)).par hn past 65 0 (x := 91) rfl (by decide +kernel) rfl (by decide +kernel)
  have K := K.pick 91 (c' := T k) rfl H.setup.host.height .nil
  have h1 : ∀ i ≤ n, (H.st t i).pc = 6512 → ∃ a, (H.st t i).regs 7384 = some (AluOp.apply (.max 32 true) [a, 1]) := fun i hi hp =>
    T'.hold H.setup (I := [(6512, 6512)]) (X := [(6511, 6512)]) (by decide +kernel) [7384] [] (by decide +kernel) hn (fun f => ∃ a, f 7384 = some (AluOp.apply (.max 32 true) [a, 1]))
      (fun h h1 => by rw [h 7384 (by simp)]; exact h1) (fun h => by simp [inS] at h)
      (fun {i r} hi hr hx => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hx
        have hc := T'.fetch H.setup hr
        rw [hx.1] at hc
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (T'.some_ H.setup hr (x := 7363) (by rw [hx.1]; decide +kernel))
        exact ⟨a, alu_step (o := .max 32 true) (xs := [.reg 7363, .imm 1]) (ns := [a, 1]) (by rw [hx.1]; exact hc) rfl rfl (by simp [TState.val, ha]) (T'.next hr)⟩)
      (fun _ _ h => by cases h) hi (by rw [hp]; decide) (by rw [hp]; rfl)
  have h2 : ∃ a, (H.st t i).regs 7385 = some (AluOp.apply (.min 32 true) [AluOp.apply (.max 32 true) [a, 1], T k]) :=
    T'.hold H.setup (I := [(6513, 6513)]) (X := [(6512, 6513)]) (by decide +kernel) [7385] [] (by decide +kernel) hn (fun f => ∃ a, f 7385 = some (AluOp.apply (.min 32 true) [AluOp.apply (.max 32 true) [a, 1], T k]))
      (fun h h1 => by rw [h 7385 (by simp)]; exact h1) (fun h => by simp [inS] at h)
      (fun {i r} hi hr hx => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hx
        have hc := T'.fetch H.setup hr
        rw [hx.1] at hc
        obtain ⟨a, ha⟩ := h1 i hi.le hx.1
        exact ⟨a, alu_step (o := .min 32 true) (xs := [.reg 7384, .reg 91]) (ns := [_, T k]) (by rw [hx.1]; exact hc) rfl rfl (by simp [TState.val, ha, K.get hi.le hx.1 91 rfl (by decide +kernel)]) (T'.next hr)⟩)
      (fun _ _ h => by cases h) hi.le (by rw [hp]; decide) (by rw [hp]; rfl)
  obtain ⟨a, ha⟩ := h2
  rw [hp, show dimReg 6513 = 7385 by decide, num, ha, Option.getD_some]
  have := H.setup.clamp (a := a) rfl rfl
  exact ⟨this.1, this.2.1⟩

theorem out_order : ∀ i j, H.Seeds t 3 i → H.Edits t 3 j → i < j := by
  intro i j hs he
  by_contra h
  have h1 := (lines3 hs.2.1).1 hs.1
  have h2 := (lines3 he.2.1).2 he.1
  have := left (H := H) (t := t) (I := [(0, 6449)]) (by decide +kernel) (i := j) (j := i) (by
    rw [← Bool.not_eq_true, inS_iff]; simp; omega) (by omega) hs.2.2.le ((H.st_tape t).lt H.setup (List.getElem?_eq_getElem hs.2.2))
  rw [← Bool.not_eq_true, inS_iff] at this; simp at this; omega

end History
end Lachesis.GatedDelta
