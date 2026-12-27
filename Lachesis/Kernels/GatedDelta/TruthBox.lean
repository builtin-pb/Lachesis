import Kernels.GatedDelta.TruthLoads

/-! # The copies that read a map -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- Each copy under a map: its line, its election's, the register of the map's address, the map. -/
def boxTab : List (Nat × Nat × Nat × Nat) := [(5530, 5521, 6574, 1), (5540, 5531, 6582, 1), (5568, 5560, 2303, 0), (5577, 5569, 2303, 0), (5607, 5598, 6639, 2), (5617, 5608, 6647, 2), (5644, 5634, 6669, 1), (5655, 5645, 6678, 1), (5682, 5673, 2303, 0), (5692, 5683, 2303, 0), (5720, 5710, 6733, 2), (5731, 5721, 6742, 2), (5767, 5757, 6482, 1), (5778, 5768, 6482, 1), (5800, 5790, 2303, 0), (5811, 5801, 2303, 0), (5834, 5827, 6828, 2), (5857, 5850, 6843, 2), (5888, 5878, 6866, 1), (5899, 5889, 6875, 1), (5928, 5919, 2303, 0), (5938, 5929, 2303, 0), (5969, 5959, 6933, 2), (5980, 5970, 6942, 2), (6016, 6007, 6970, 1), (6026, 6017, 6978, 1), (6048, 6038, 2303, 0), (6059, 6049, 2303, 0), (6083, 6072, 7023, 2), (6095, 6084, 7033, 2), (6150, 6143, 7074, 1), (6158, 6151, 7080, 1), (6184, 6178, 2303, 0), (6191, 6185, 2303, 0), (6219, 6212, 7131, 2), (6227, 6220, 7137, 2), (6256, 6249, 7160, 1), (6264, 6257, 7166, 1), (6290, 6284, 2303, 0), (6297, 6291, 2303, 0), (6325, 6318, 7213, 2), (6333, 6326, 7219, 2), (7479, 0, 7345, 3), (7482, 0, 7345, 3)]

theorem boxTab_all : (List.range Site.length).all (fun p => match (line p).2 with | .cpBulk .. => boxTab.any fun e => Nat.beq e.1 p | _ => true) = true := by decide +kernel

theorem boxTab_form : boxTab.all (fun e => match line e.1 with
  | (none, .cpBulk (.sp .shared) (.sp .global) _ (.reg r) (.tile [_]) _ none false) => Nat.beq r e.2.2.1 && inS (spanOf r) e.1 && Nat.blt e.2.2.2 3 && inS [(5519, 6333)] e.1
  | (none, .cpBulk (.sp .global) (.sp .shared) (.reg r) _ (.tile [_]) none none false) => Nat.beq r e.2.2.1 && inS (spanOf r) e.1 && Nat.beq e.2.2.2 3 && copyLines.contains e.1
  | _ => false) = true := by decide +kernel

/-- Behind which election a line lies. -/
noncomputable def ledBy (p q : Nat) : Bool := match line p, line (p + 1), line (p + 2) with
  | (none, .elect _ a _), (none, .alu (.not 1) b [.reg a']), (some (b', true), .bra c) => Nat.beq a a' && Nat.beq b b' && (match defsOf a with | [x] => Nat.beq x p | _ => false) && (match defsOf b with | [x] => Nat.beq x (p + 1) | _ => false) &&
      closed [(p + 3, q)] [(p + 2, p + 3)] && Nat.ble (p + 3) q && (Nat.blt a regs && !inS (spanOf a) 0 && Nat.blt b regs && !inS (spanOf b) 0 && Nat.blt (p + 2) Site.length && inS (spanOf a) (p + 1) && inS (spanOf b) (p + 2) && !Nat.beq c (p + 3))
  | _, _, _ => false

theorem boxTab_led : boxTab.all (fun e => Nat.beq e.2.2.2 3 || ledBy e.2.1 e.1) = true := by decide +kernel

/-- Only a copy issues work of a bulk group or under a barrier word. -/
theorem bulk_only {e : Env Nat Loc} {s z : State} {u : Told} {v : Pick} {i : Instr Nat} {r : Rec} {o : AsyncOp} {rest : List (List (Ev Loc))} (hf : fits i = true) (hs : Instr.step e s u v i = some (r, z))
    (ho : r.own = [.issue o] :: rest) (hb : o = .bulkMb ∨ o = .bulkGroup) (hm : i.mask = none) : ∃ dw sw dst src sz mb cm g, i = .cpBulk dw sw dst src sz mb cm g := by
  cases i <;> first | (exact ⟨_, _, _, _, _, _, _, _, rfl⟩) | (simp [fits] at hf; done) | (simp [Instr.mask] at hm; done) | skip
  all_goals
    exfalso
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  all_goals
    try cases_type* And Exists
    first | (subst_vars; simp at ho; done) | (subst_vars; rcases hb with rfl | rfl <;> simp at ho; done) | skip
  case cpAsync =>
    rename_i hs
    split at hs <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs <;> cases_type* And Exists <;> subst_vars <;> rcases hb with rfl | rfl <;> simp at ho
  all_goals
    subst_vars
    have h := congrArg List.head? ho
    simp only [List.head?_cons, Option.some.injEq, List.map_eq_singleton_iff, Ev.issue.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    rcases hb with h | h <;> cases h

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

/-- The addresses of the maps, wherever they are kept. -/
def places (t : Thread k) : Regs := [(2303, work k t.1 0), (7345, work k t.1 3), (6482, work k t.1 1), (6568, work k t.1 1), (6574, work k t.1 1), (6582, work k t.1 1), (6632, work k t.1 2), (6639, work k t.1 2), (6647, work k t.1 2), (6669, work k t.1 1), (6678, work k t.1 1), (6733, work k t.1 2), (6742, work k t.1 2), (6821, work k t.1 2), (6828, work k t.1 2), (6843, work k t.1 2), (6860, work k t.1 1), (6866, work k t.1 1), (6875, work k t.1 1), (6926, work k t.1 2), (6933, work k t.1 2), (6942, work k t.1 2), (6970, work k t.1 1), (6978, work k t.1 1), (7023, work k t.1 2), (7033, work k t.1 2), (7074, work k t.1 1), (7080, work k t.1 1), (7131, work k t.1 2), (7137, work k t.1 2), (7160, work k t.1 1), (7166, work k t.1 1), (7213, work k t.1 2), (7219, work k t.1 2)]

theorem known_places (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Known t n (places t) := by
  have h := known_work hn past
  have b := H.setup.work_bounds t.1.isLt (j := 3) (by decide)
  have b2 := H.setup.below .work
  have e1 : AluOp.apply (.add 64) [work k t.1 0, 128] = work k t.1 1 := by rw [a_add]; unfold work at *; omega
  have e2 : AluOp.apply (.add 64) [work k t.1 0, 256] = work k t.1 2 := by rw [a_add]; unfold work at *; omega
  exact h.pick 2303 rfl rfl (h.pick 7345 rfl rfl ((h.alu hn 5387 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6482 rfl e1 ((h.alu hn 5517 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6568 rfl e1 ((h.alu hn 5524 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6574 rfl e1 ((h.alu hn 5534 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6582 rfl e1 ((h.alu hn 5593 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6632 rfl e2 ((h.alu hn 5601 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6639 rfl e2 ((h.alu hn 5611 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6647 rfl e2 ((h.alu hn 5637 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6669 rfl e1 ((h.alu hn 5648 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6678 rfl e1 ((h.alu hn 5713 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6733 rfl e2 ((h.alu hn 5724 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6742 rfl e2 ((h.alu hn 5822 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6821 rfl e2 ((h.alu hn 5830 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6828 rfl e2 ((h.alu hn 5853 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6843 rfl e2 ((h.alu hn 5874 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6860 rfl e1 ((h.alu hn 5881 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6866 rfl e1 ((h.alu hn 5892 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6875 rfl e1 ((h.alu hn 5954 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6926 rfl e2 ((h.alu hn 5962 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6933 rfl e2 ((h.alu hn 5973 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6942 rfl e2 ((h.alu hn 6010 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6970 rfl e1 ((h.alu hn 6020 rfl (by decide +kernel) rfl (by decide +kernel)).pick 6978 rfl e1 ((h.alu hn 6075 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7023 rfl e2 ((h.alu hn 6087 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7033 rfl e2 ((h.alu hn 6146 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7074 rfl e1 ((h.alu hn 6154 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7080 rfl e1 ((h.alu hn 6215 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7131 rfl e2 ((h.alu hn 6223 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7137 rfl e2 ((h.alu hn 6252 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7160 rfl e1 ((h.alu hn 6260 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7166 rfl e1 ((h.alu hn 6321 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7213 rfl e2 ((h.alu hn 6329 rfl (by decide +kernel) rfl (by decide +kernel)).pick 7219 rfl e2 (.nil))))))))))))))))))))))))))))))))))

end History
end Lachesis.GatedDelta
