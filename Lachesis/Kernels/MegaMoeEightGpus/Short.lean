import Kernels.MegaMoeEightGpus.Short3
import Kernels.MegaMoeEightGpus.ShortR
import Kernels.MegaMoeEightGpus.BufAt

/-! # A run ends

Every loop's visits are bounded: the loops over tasks by the rounds there are, the others by their counts, each for one entry; and a run is as long as its visits allow. One number does for all kernels. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The lines before the loops, and the heads of the loops over tasks: each comes again only by a line `K` (`len`: never), and is followed until then by the lines listed. -/
def betweens : List (Nat × Nat × List (Nat × Nat)) := [(297, len, [(298, 1088), (6486, 6492)]), (444, len, [(445, 1088), (6486, 6492)]), (543, len, [(544, 1088), (6486, 6492)]), (820, len, [(821, 829), (1042, 1088), (6486, 6487)]), (888, len, [(889, 1088), (6486, 6487)]), (914, len, [(915, 1088), (6486, 6487)]), (1002, len, [(1003, 1088), (6486, 6487)]), (1016, len, [(1017, 1088), (6486, 6487)]), (5834, len, [(5835, 6483), (6486, 6487)]), (547, 544, [(544, 545), (548, 1088), (6486, 6492)]), (594, 544, [(544, 545), (595, 782), (6487, 6492)]), (1379, 1216, [(1216, 1217), (1380, 1450)]), (1704, 1631, [(1450, 1632), (1705, 1952)]), (2175, 2094, [(1974, 2095), (2176, 2377)]), (2513, 2485, [(2394, 2486), (2514, 2626)]), (6015, 5835, [(5835, 5836), (6016, 6483), (6486, 6487)]), (1131, 1137, [(1132, 1138)]), (1216, 1221, [(1217, 1222)]), (1631, 1636, [(1632, 1637)]), (2094, 2099, [(2095, 2100)]), (2485, 2490, [(2486, 2491)]), (2633, 2639, [(2634, 2640)]), (2784, 2791, [(2785, 2792)]), (3126, 3132, [(3127, 3133)]), (3428, 3436, [(3429, 3437)])]
theorem betweens_ok : (betweens.all fun (F, K, S) => onceOk K [F] S) = true := by decide +kernel
theorem rows_dom : domOk 286 [(287, 1088), (6487, 6492)] = true ∧ domOk 5800 [(5801, 6483)] = true := by decide +kernel

namespace World
theorem len_never (t : Thread k) : ∀ i ≤ (W.runs t).length, cnt (W.st t) len i = 0 := fun i => by
  induction i with
  | zero => intro _; rfl
  | succ i ih => intro h; simp only [cnt, ih (by omega), ite_eq_right ((W.way t).pc_lt (show i < (W.runs t).length by omega)).ne]

/-- The number of rows, where two loops compare with it. -/
theorem rows_told (P : ∀ t i, W.Past t i) (t : Thread k) (i : Nat) (hi : i < (W.runs t).length) : (W.pc t i = 316 ∨ W.pc t i = 484 → W.ρ t i 2388 ≤ 17280) ∧ (W.pc t i = 6481 → W.ρ t i 46500 ≤ 17280) := by
  have hr := W.set.host.rows
  have key : ∀ {K x v : Nat} {l : List (Nat × Nat)}, ParLd K 2 0 4 x → (Instr.dsts (line K).2)[0]? = some x → v = ans K 0 → domOk K l = true → K < 6503 ∧ within l K = false → within l (W.pc t i) = true → W.pc t i < tlen → W.ρ t i v ≤ 17280 := fun {K x v l} h1 h2 h3 h4 h5 h6 h7 => by
    obtain ⟨j, g1, g2, g3⟩ := W.given_at h4 h5 hi.le h6 h7 (n := 0) h2 (by decide)
    have g4 := World.param h1 (i := j) (by omega) (P t i j g1) (P t j) g2
    rw [h3, g3, g4]
    change k.rows / 256 ^ 0 % 256 ^ 4 ≤ 17280
    have := Nat.mod_le (k.rows / 256 ^ 0) (256 ^ 4)
    have e : k.rows / 256 ^ 0 = k.rows := by rw [Nat.pow_zero, Nat.div_one]
    omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine key p286 rfl rfl rows_dom.1 (by decide) ?_ ?_ <;> rcases h with h | h <;> rw [h] <;> decide
  · refine key p5800 rfl rfl rows_dom.2 (by decide) ?_ ?_ <;> rw [h] <;> decide

/-- **A kernel's run ends**: one number bounds the records of every thread, in every world whose threads have what they issued and were told right. -/
theorem short : ∃ n, ∀ {k : Job} {C : Calls} (W : World k C), Sums W → CountsRead W → Opened W → (∀ t i, W.Past t i) → ∀ t, (W.runs t).length ≤ n := by
  obtain ⟨maxRounds, rounds_bound⟩ := rounds_some
  let R := 2 ^ 32 * 2 ^ 32 * 2 ^ 32
  refine ⟨(25 * ((maxRounds + 3) * R) + 1) * 8000 + 2, fun {k C} W S T O P t => ?_⟩
  have on := fun x h => (W.way t).once_le (List.all_eq_true.1 betweens_ok x h) (i := (W.runs t).length) le_rfl
  have lz := len_never (W := W) t _ le_rfl
  simp only [betweens, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, lz] at on
  have cl := count_loops W t (rows_told P t)
  have wb := rounds_bound W S O P t
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at cl wb
  have s1 := scans (W := W) t
  have s2 := pulls P S t
  have s3 := levels P S T t
  have s4 := copies_turn P t
  refine (W.way t).ranked.trans ?_
  simp only [sumC, hds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, R]
  generalize maxRounds = M at *
  omega
end World
end Lachesis.MegaMoeEightGpus
