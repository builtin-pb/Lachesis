import Kernels.GatedDelta.TruthList
import Kernels.GatedDelta.TruthChecked

/-! # The lanes of a warp read the same counts and slots -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable (H : History k d)

theorem read_info {t t' : Thread k} {i i' : Nat} (hi : i < (H.runs t).length) (hi' : i' < (H.runs t').length) (p : H.Past t (i + 1)) (p' : H.Past t' (i' + 1)) (T : Tog (H.st t) (H.st t') i i') (hp : (H.st t i).pc = (H.st t' i').pc)
    (hl : [541, 542, 2227, 2228, 2243, 3747, 3923, 3924, 4644, 4645, 5395, 5396].contains (H.st t i).pc = true) : ∀ x ∈ Instr.dsts (line (H.st t i).pc).2, (H.st t (i + 1)).regs x = (H.st t' (i' + 1)).regs x := by
  obtain ⟨x, tk, y, o, hm, hs, hd⟩ : ∃ x tk y o, ((H.st t i).pc, x, tk, y, o) ∈ lists ∧ shared tk = true ∧ Instr.dsts (line (H.st t i).pc).2 = [x] := by
    generalize (H.st t i).pc = p at hl
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨463, 458, .cu, 0, by simp [lists], by decide +kernel, rfl⟩, ⟨464, 458, .cu, 1, by simp [lists], by decide +kernel, rfl⟩, ⟨2386, 103, .cu, 0, by simp [lists], by decide +kernel, rfl⟩, ⟨2387, 103, .cu, 1, by simp [lists], by decide +kernel, rfl⟩,
      ⟨2401, 103, .rd, 0, by simp [lists], by decide +kernel, rfl⟩, ⟨4680, 103, .wr, 0, by simp [lists], by decide +kernel, rfl⟩, ⟨4943, 103, .cu, 0, by simp [lists], by decide +kernel, rfl⟩, ⟨4944, 103, .cu, 1, by simp [lists], by decide +kernel, rfl⟩,
      ⟨5715, 103, .cu, 0, by simp [lists], by decide +kernel, rfl⟩, ⟨5716, 103, .cu, 1, by simp [lists], by decide +kernel, rfl⟩, ⟨6486, 103, .cu, 0, by simp [lists], by decide +kernel, rfl⟩, ⟨6487, 103, .cu, 1, by simp [lists], by decide +kernel, rfl⟩]
  rw [hd]
  intro z hz
  rw [List.mem_singleton] at hz; subst hz
  obtain ⟨v, h1, -, h2⟩ := lists_right hi p hm (Nat.lt_succ_self i) (List.getElem?_eq_getElem hi) rfl
  obtain ⟨v', h1', -, h2'⟩ := lists_right hi' p' hm (Nat.lt_succ_self i') (List.getElem?_eq_getElem hi') hp.symm
  have := T.same tk hs
  rw [h1, h1', Option.some.injEq] at this
  rw [h2, h2', this]

/-- The counts of the output warp where its lanes offer them. -/
theorem count_at {t : Thread k} {n : Nat} (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ {i}, i ≤ n → (H.st t i).pc < Site.length → inS [(6484, 6485)] (H.st t i).pc = true →
    ∃ v, (H.st t i).regs 7308 = some v ∧ v < B k * 32 ∧ (inS (spanOf 7359) (H.st t i).pc = true → (H.st t i).regs 7359 = some (start k (v / 32))) ∧ (H.st t i).regs 7360 = some (start k (v / 32 + 1)) := by
  have T := H.st_tape t
  refine fun {i} hi hp hI => ?_
  have A : ∀ {i}, i ≤ n → (H.st t i).pc < Site.length → inS [(6483, 6484)] (H.st t i).pc = true → ∃ v, (H.st t i).regs 7308 = some v ∧ (H.st t i).regs 7359 = some (start k (v / 32)) :=
    T.hold H.setup (I := [(6483, 6484)]) (X := [(6482, 6483)]) (by decide +kernel) [7308, 7359] [] (by decide +kernel) hn (fun f => ∃ v, f 7308 = some v ∧ f 7359 = some (start k (v / 32)))
    (fun h ⟨v, a, b⟩ => ⟨v, (h 7308 (by simp)).trans a, (h 7359 (by simp)).trans b⟩) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨v, h1, h2, h3⟩ := lists_right hn past (pl := 6482) (x := 7359) (tk := 7308) (y := .cu) (o := 0) (by simp [lists]) hi hr hx.1
      exact ⟨v, by rw [(T.went H.setup hr).keep 7308 (by rw [hx.1]; decide +kernel)]; exact h1, h3⟩) (by simp)
  obtain ⟨v, h1, h2, h3⟩ := T.hold H.setup (I := [(6484, 6485)]) (X := [(6483, 6484)]) (by decide +kernel) [7308, 7360] [] (by decide +kernel) hn (fun f => ∃ v, f 7308 = some v ∧ v < B k * 32 ∧ f 7360 = some (start k (v / 32 + 1)))
    (fun h ⟨v, a, b, c⟩ => ⟨v, (h 7308 (by simp)).trans a, b, (h 7360 (by simp)).trans c⟩) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨v, h1, h2, h3⟩ := lists_right hn past (pl := 6483) (x := 7360) (tk := 7308) (y := .cu) (o := 1) (by simp [lists]) hi hr hx.1
      exact ⟨v, by rw [(T.went H.setup hr).keep 7308 (by rw [hx.1]; decide +kernel)]; exact h1, h2, h3⟩) (by simp) hi hp hI
  refine ⟨v, h1, h2, fun hs => ?_, h3⟩
  have h84 : (H.st t i).pc = 6484 := by
    have : inS (spanOf 7359) 6485 = false := by decide +kernel
    simp only [inS, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Nat.ble_eq] at hI
    by_contra hc
    rw [show (H.st t i).pc = 6485 by omega, this] at hs; cases hs
  obtain ⟨v', a, b⟩ := A hi hp (by rw [h84]; rfl)
  rw [h1, Option.some.injEq] at a; subst a; exact b

theorem read_counts {t t' : Thread k} {i i' : Nat} (hi : i < (H.runs t).length) (hi' : i' < (H.runs t').length) (p : H.Past t i) (p' : H.Past t' i') (T : Tog (H.st t) (H.st t') i i') (hp : (H.st t i).pc = (H.st t' i').pc)
    (hl : countLines.contains (H.st t i).pc = true) : ∀ x ∈ agreedRegs (line (H.st t i).pc).2, (H.st t i).regs x = (H.st t' i').regs x := by
  have hq : (H.st t i).pc = 6484 ∨ (H.st t i).pc = 6485 := by simpa [countLines] using hl
  have hI : inS [(6484, 6485)] (H.st t i).pc = true := by rcases hq with h | h <;> rw [h] <;> rfl
  have hlt : (H.st t i).pc < Site.length := by rcases hq with h | h <;> rw [h] <;> decide
  obtain ⟨v, a1, -, a2, a3⟩ := H.count_at hi.le p le_rfl hlt hI
  obtain ⟨v', b1, -, b2, b3⟩ := H.count_at hi'.le p' le_rfl (hp ▸ hlt) (hp ▸ hI)
  have := T.same 7308 (by decide +kernel)
  rw [a1, b1, Option.some.injEq] at this
  subst this
  rw [← hp] at b2
  rcases hq with h | h <;> rw [h] at a2 b2 ⊢
  · intro x hx
    rw [show agreedRegs (line 6484).2 = [7359] from rfl, List.mem_singleton] at hx; subst hx
    rw [a2 (by decide +kernel), b2 (by decide +kernel)]
  · intro x hx
    rw [show agreedRegs (line 6485).2 = [7360] from rfl, List.mem_singleton] at hx; subst hx
    rw [a3, b3]

end History
end Lachesis.GatedDelta
