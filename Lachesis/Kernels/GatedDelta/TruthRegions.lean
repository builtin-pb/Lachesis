import Kernels.GatedDelta.TruthWrites

/-! # A thread's own global writes stay in the pool and in its block's maps -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The register and the offset that such a line writes at. -/
def stForm : Flow.Line → Option (Nat × Nat)
  | (none, .st .weak (.sp .global) 8 (.disp x 64 (.ofNat o)) xs) => bif Nat.beq xs.length 4 then some (x, o) else none
  | _ => none
def editForm : Flow.Line → Option (Nat × Nat)
  | (none, .tmapReplace (.sp .global) (.disp x 64 (.ofNat o)) _ _) => some (x, o)
  | _ => none

theorem stForm_is {l : Flow.Line} {x o : Nat} (h : stForm l = some (x, o)) : ∃ xs, l = (none, .st .weak (.sp .global) 8 (.disp x 64 (o : Nat)) xs) ∧ xs.length = 4 := by
  unfold stForm at h
  split at h
  · rename_i xs
    cases hl : Nat.beq xs.length 4 <;> rw [hl] at h <;> cases h
    exact ⟨xs, rfl, Nat.beq_eq.mp hl⟩
  · cases h
theorem editForm_is {l : Flow.Line} {x o : Nat} (h : editForm l = some (x, o)) : ∃ f y, l = (none, .tmapReplace (.sp .global) (.disp x 64 (o : Nat)) f y) := by
  unfold editForm at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem stores_form : storeLines.all (fun p => match stForm (line p) with | some (x, o) => Nat.beq x 4739 && Nat.blt o 512 && Nat.beq (o % 32) 0 && inS (spanOf 4739) p && inS History.slotS p && Nat.blt p Site.length | none => false) = true := by decide +kernel
theorem seeds_form : seedLines.all (fun p => match stForm (line p) with | some (x, o) => Nat.beq x 2303 && Nat.blt o 512 && Nat.beq (o % 32) 0 && inS (spanOf 2303) p && (Nat.ble 384 o == Nat.ble 6426 p) && Nat.blt p Site.length | none => false) = true := by decide +kernel
theorem edits_form : editLines.all (fun p => match editForm (line p) with
  | some (x, o) => inS (spanOf x) p && Nat.blt p Site.length && ((Nat.beq x 2303 && Nat.blt o 384 && Nat.beq (o % 128) 0 && Nat.blt p 6426) || (Nat.beq x 7345 && Nat.beq o 0 && Nat.ble 6426 p)) | none => false) = true := by decide +kernel

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

/-- At a state store the slot is in range. -/
theorem slot_ok (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ {i}, i ≤ n → (H.st t i).pc ∈ storeLines → SlotOk k (H.num t i 4680) := by
  intro i hi hp
  have T := H.st_tape t
  have G := H.known_state hn past
  have L0 := (Local.nil (H := H) (t := t) (n := n) (I := slotS) (C := fun _ => True)).self hn 4680 rfl
  have dep : ∀ {f : Nat → Nat} (v v' : Nat → Nat), (∀ y ∈ [103, 4680], v y = v' y) → (True → True) ∧ f (v 4680) = f (v' 4680) := fun v v' h => ⟨id, by rw [h 4680 (by simp)]⟩
  have L1 := L0.alu hn G slot_closed _ slot_still 3748 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by simp only [h 4680 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have L2 := L1.alu hn G slot_closed _ slot_still 3751 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by simp only [h 4680 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have L3 := L2.alu hn G slot_closed _ slot_still 3752 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by simp only [h 4680 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have L4 := L3.alu hn G slot_closed _ slot_still 3777 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by simp only [h 4680 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have hs : ∀ p ∈ storeLines, inS [(3779, 3782), (3801, 3804), (3823, 3826), (3845, 3848)] p = true ∧ p < Site.length := by decide
  refine T.hold H.setup (I := [(3779, 3782), (3801, 3804), (3823, 3826), (3845, 3848)]) (X := [(3778, 3779), (3800, 3801), (3822, 3823), (3844, 3845)]) (by decide +kernel) [4680] [] (by decide +kernel) hn
    (fun f => SlotOk k ((f 4680).getD 0)) (fun h h1 => by rw [h 4680 (by simp)]; exact h1) (fun h => by simp [inS] at h) (fun {i r} hi hr hx => ?_) (fun _ _ h => by cases h) hi (hs _ hp).2 (hs _ hp).1
  have hlt := T.lt H.setup hr
  have hp : (H.st t i).pc ∈ [3778, 3800, 3822, 3844] ∧ (H.st t (i + 1)).pc = (H.st t i).pc + 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx ⊢; omega
  have hf : ∀ p ∈ [3778, 3800, 3822, 3844], ∃ q, line p = (some (4740, true), .bra q) ∧ inS slotS p = true ∧ inS (spanOf 4740) p = true ∧ q ≠ p + 1 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide +kernel, by decide +kernel, by decide⟩
  obtain ⟨q, h1, h2, h3, h4⟩ := hf _ hp.1
  have hg := (L4 i hi.le hlt h2 trivial).get 4740 rfl rfl h3
  obtain ⟨b1, b2⟩ := branch hr rfl h1 hg
  rw [b2]
  intro hz
  change AluOp.apply (.and 1) [_, _] = 0 at hz
  rw [show H.num t i 4680 = ((H.st t i).regs 4680).getD 0 from rfl, hz] at b1
  exact h4 (b1.symm.trans hp.2)

/-- **A state store** writes the pool. -/
theorem store_in (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc ∈ storeLines) {m j : Nat} {b : Access Loc Empty .thread} (hb : (r.own[m]?).bind (·[j]?) = some (Ev.acc b)) :
    ∀ l ∈ b.fp, ∃ y < Arr.pool.size k, k.allocLoc 1 (Arr.pool.addr k + y) = some l := by
  have s := H.setup
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  have hf := List.all_eq_true.1 stores_form _ hp
  split at hf
  · rename_i x o hform
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hf
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hf
    obtain ⟨xs, hl, hxs⟩ := stForm_is hform
    have ok := slot_ok hn past le_rfl hp
    obtain ⟨v, hv, hv'⟩ := (state_task hn past i le_rfl h5).2 (by simp [inS, slotS] at h4 ⊢; omega)
    have h103 : H.num t i 103 = v := by simp only [num, hv, Option.getD_some]
    have hx := (state_at hn past i le_rfl h5 h4 ⟨by rw [h103]; exact hv', ok⟩).get 4739 rfl rfl h3
    have b1 := Setup.state_bounds ok.lt
    have b2 := s.below .pool
    have b3 : v % 32 < 32 := Nat.mod_lt _ (by decide)
    have b4 : rowOf t < 128 := Nat.mod_lt _ (by decide)
    rw [h103] at hx
    generalize hE : stateAt k (H.num t i 4680 % 2 ^ 32) (v % 32) (rowOf t) 0 = E at hx
    have b5 : Arr.pool.addr k ≤ E ∧ E + 512 ≤ Arr.pool.addr k + Arr.pool.size k := by
      rw [← hE]; unfold stateAt; omega
    obtain ⟨e, he, hfp⟩ := st_in hr rfl hl hx (by omega) hb
    intro l hl
    rw [hfp] at hl
    obtain ⟨y, hy, hl⟩ := mem_gl hl
    exact ⟨E + o + e * 8 + y - Arr.pool.addr k, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
  · cases hf

/-- **A seed** writes eight bytes of a map of its block, the fourth in the output warp alone. -/
theorem seed_in (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc ∈ seedLines) {m j : Nat} {b : Access Loc Empty .thread} (hb : (r.own[m]?).bind (·[j]?) = some (Ev.acc b)) :
    ∃ q < 4, (q = 3 ↔ 6426 ≤ (H.st t i).pc) ∧ ∃ e < 16, b.fp = gl k (work k t.1 q + 8 * e) 8 := by
  have s := H.setup
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  have hf := List.all_eq_true.1 seeds_form _ hp
  split at hf
  · rename_i x o hform
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hf
    obtain ⟨xs, hl, hxs⟩ := stForm_is hform
    have hx := (known_work hn past).get le_rfl rfl 2303 rfl (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h5, h3⟩)
    have b1 := (s.work_bounds t.1.isLt (j := 3) (by decide)).2.1
    have b2 := s.below .work
    obtain ⟨e, he, hfp⟩ := st_in hr rfl hl hx (by unfold work at *; omega) hb
    refine ⟨o / 128, by omega, ?_, o % 128 / 8 + e, by omega, ?_⟩
    · rw [← Nat.ble_eq, ← h4, Nat.ble_eq]; omega
    · rw [hfp]; congr 1; unfold work; omega
  · cases hf

/-- **An edit** writes a map of its block, the fourth in the output warp alone. -/
theorem edit_at (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc ∈ editLines) {m j : Nat} {b : Access Loc Empty .thread} (hb : (r.own[m]?).bind (·[j]?) = some (Ev.acc b)) :
    ∃ q < 4, (q = 3 ↔ 6426 ≤ (H.st t i).pc) ∧ b.fp = gl k (work k t.1 q) 128 := by
  have s := H.setup
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  have hf := List.all_eq_true.1 edits_form _ hp
  have b1 := (s.work_bounds t.1.isLt (j := 3) (by decide)).2.1
  have b2 := s.below .work
  split at hf
  · rename_i x o hform
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hf
    obtain ⟨⟨h3, h5⟩, h⟩ := hf
    obtain ⟨f, y, hl⟩ := editForm_is hform
    rcases h with ⟨⟨⟨rfl, h1⟩, h2⟩, h4⟩ | ⟨⟨rfl, rfl⟩, h4⟩
    · have hx := (known_work hn past).get le_rfl rfl 2303 rfl (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h5, h3⟩)
      refine ⟨o / 128, by omega, by omega, (edit_in hr rfl hl hx (by unfold work at *; omega) hb).trans ?_⟩
      congr 1; unfold work; omega
    · have hx := (known_work hn past).get le_rfl rfl 7345 rfl (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h5, h3⟩)
      exact ⟨3, by omega, by omega, edit_in hr rfl hl hx (by omega) hb⟩
  · cases hf

end History
end Lachesis.GatedDelta
