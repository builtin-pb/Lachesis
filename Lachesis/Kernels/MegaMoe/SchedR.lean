import Kernels.MegaMoe.Owed

/-! # What the scheduler tells: a task's block, its slice, its kind

They are in their ranges if the blocks of all experts are 88 at most. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The scheduler's own: the sum of the blocks, the tasks' numbers as its first lane took them, and what it carries through a poll. -/
def sumB : List (Nat × Iv) := [(9804, ⟨0, 0, 88, 1, 0⟩)]
def tick : List (Nat × Iv) := [(10412, ⟨0, 0, 4294967295, 1, 0⟩), (10580, ⟨0, 0, 4294967295, 1, 0⟩), (20836, ⟨0, 0, 4294967295, 1, 0⟩), (21004, ⟨0, 0, 4294967295, 1, 0⟩)]
def carry : List (Nat × Iv) := [(21519, ⟨0, 0, 2, 1, 0⟩), (21521, ⟨0, 0, 15, 1, 0⟩), (21522, ⟨0, 0, 87, 1, 0⟩)]
def schedG : List (Nat × Iv) := sumB ++ tick ++ carry
def schedT : List (Nat × Iv) := [(120480, ⟨0, 0, 15, 1, 0⟩), (120481, ⟨0, 0, 87, 1, 0⟩), (137120, ⟨0, 0, 15, 1, 0⟩), (137121, ⟨0, 0, 87, 1, 0⟩), (137889, ⟨0, 0, 15, 1, 0⟩), (137890, ⟨0, 0, 87, 1, 0⟩), (138400, ⟨0, 0, 15, 1, 0⟩), (138401, ⟨0, 0, 87, 1, 0⟩), (138404, ⟨0, 0, 2, 1, 0⟩)]
theorem schedT_ok : (schedT.all fun x => rangeOk [] (schedT ++ schedG) x) = true := by decide +kernel
theorem schedG_ok : (schedG.all givenOk) = true := by decide +kernel
theorem tick_ok : (tick.all fun x => match line ((x.1 - 100) / 8) with | (none, .shfl _ d p a _ _ _) => !(Nat.beq d p) && Nat.beq (ans ((x.1 - 100) / 8) 0) x.1 && Nat.blt x.1 100000 && Nat.beq x.2.b 0 | _ => false) = true := by decide +kernel

theorem spin2677 : (Instr.dsts (line 2677).2)[3]? = some 1041 ∧ (Instr.dsts (line 2677).2)[5]? = some 960 ∧ (Instr.dsts (line 2677).2)[6]? = some 961 := by decide +kernel

/-- The terms that a task is made of, by the line that stores them. -/
def taskT : List (Nat × List Term) := [(2689, [.var 138404, .var 138407, .var 138408, .var 138400]), (2691, [.var 138401, .var 138409, .var 138403, .var 138402]), (2711, [.lit 0, .lit 0, .lit 0, .lit 0]), (2713, [.lit 0, .lit 0, .lit 0, .lit 0])]
theorem taskT_ok : (taskT.all fun x => match line x.1 with | (none, .stAsync 4 _ xs _) => decide (xs.map (rd (bankAt x.1)) = x.2.map some) | _ => false) = true := by decide +kernel

namespace World
/-- The scheduler's numbers are in their ranges. -/
theorem sched_given (B : ∀ (t : Thread k) (i : Nat), i ≤ (W.runs t).length → W.Past t i → Given W sumB t i) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → Given W schedG t i := by
  intro i
  induction i with
  | zero => intro _ _ j hj; omega
  | succ i ih =>
    intro hi hp j hj x hx hne
    by_cases hji : j < i
    · exact ih (by omega) (hp.mono (by omega)) j hji x hx hne
    obtain rfl : j = i := by omega
    have hil : j < (W.runs t).length := by omega
    have hpj : W.Past t j := hp.mono (by omega)
    have hd : W.Done t j := hp j (by omega)
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact B t (j + 1) hi hp j (by omega) x hx hne
      · have h := List.all_eq_true.1 tick_ok x hx
        split at h
        swap
        · cases h
        rename_i md dd pp a b c m hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, blt_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        obtain ⟨c1, c2, c3⟩ := ans_change W hil h3 hne
        have hpc : W.pc t j = (x.1 - 100) / 8 := by unfold ans at c1 c2 h2; omega
        rw [← hpc] at hl h2
        obtain ⟨u, i', tm, -, -, -, -, -, g6⟩ := shfl_gives hil hpj hd hl h1
        have : W.ρ t (j + 1) x.1 = tm.eval (W.ρ u i') % 2 ^ 32 := by
          rw [c3, hl, ← h2, Nat.sub_self]
          change ((W.st t (j + 1)).regs dd).getD 0 = _
          rw [g6]; rfl
        rw [this]
        have h5 : x.2 = ⟨0, 0, 4294967295, 1, 0⟩ := (by decide +kernel : ∀ x ∈ tick, x.2 = ⟨0, 0, 4294967295, 1, 0⟩) x hx
        rw [h5]
        exact num_ok W (by omega)
    · have K := (wide (F := []) rfl schedT_ok schedG_ok (by omega) hpj (ih (by omega) hpj)).1
      have hx' : x.1 < 100000 ∧ (x.1 - 100) / 8 = 2677 ∧ 100 ≤ x.1 := (by decide +kernel : ∀ x ∈ carry, x.1 < 100000 ∧ (x.1 - 100) / 8 = 2677 ∧ 100 ≤ x.1) x hx
      obtain ⟨c1, c2, c3⟩ := ans_change W hil hx'.1 hne
      have hpc : W.pc t j = 2677 := by unfold ans at c1 c2; omega
      have R := spin_regs hil hpj (W.clean hpj) hpc
      obtain ⟨s3, s5, s6⟩ := spin2677
      rw [hpc] at c3
      simp only [carry, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [c3, show (21519 : Nat) - ans 2677 0 = 3 from rfl, s3]
        change InIv _ (((W.st t (j + 1)).regs 1041).getD 0) _
        rw [R (1041, 2) (by simp)]; exact num_ok W (by decide)
      · rw [c3, show (21521 : Nat) - ans 2677 0 = 5 from rfl, s5]
        change InIv _ (((W.st t (j + 1)).regs 960).getD 0) _
        rw [R (960, W.ρ t j 137889) (by simp)]
        exact K (137889, ⟨0, 0, 15, 1, 0⟩) (by simp [schedT])
      · rw [c3, show (21522 : Nat) - ans 2677 0 = 6 from rfl, s6]
        change InIv _ (((W.st t (j + 1)).regs 961).getD 0) _
        rw [R (961, W.ρ t j 137890) (by simp)]
        exact K (137890, ⟨0, 0, 87, 1, 0⟩) (by simp [schedT])

/-- **What a lane reads of its task** is a number of the scheduler's, as it was where that stored the task. -/
theorem task_told {t : Thread k} {i p x m a : Nat} (hx : (p, x, m, a) ∈ infos) (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = p) {j dj : Nat} (hj : j < m) (hdj : (Instr.dsts (line p).2)[j]? = some dj) :
    ∃ (u : Thread k) (iu : Nat) (T : List Term) (tm : Term), iu < (W.runs u).length ∧ W.Past u iu ∧ (W.pc u iu, T) ∈ taskT ∧ half (W.pc u iu) = (x + j) / 4 ∧ T[(x + j) % 4]? = some tm ∧ (W.st t (i + 1)).regs dj = some (tm.eval (W.ρ u iu) % 2 ^ 32) := by
  obtain ⟨-, n, -, h⟩ := info hx hi hd hp hpc
  obtain ⟨w, y, dj', hw, h1, h2, h3⟩ := h j hj
  obtain rfl := Option.some.inj (h2.symm.trans hdj)
  obtain ⟨u, iu, i0, y', k1, k2, -, -, -, -, -, k3, k4, -, k5, a', xs, mb', b, k6, k7, v, k8, k9⟩ := hw
  obtain rfl : y = y' := by
    have : W.H.wv w = .num y' := by simp [Exec.wv, k5, Exec.acc?]
    rw [h1] at this; exact Val.num.inj this
  have hT : ∃ T, (W.pc u iu, T) ∈ taskT := by
    simp only [fillS, Bool.or_eq_true, Nat.beq_eq] at k3
    rcases k3 with ((h | h) | h) | h <;> rw [h] <;> simp [taskT]
  obtain ⟨T, hT⟩ := hT
  have hc := List.all_eq_true.1 taskT_ok _ hT
  simp only at hc
  rw [k6] at hc
  have hc : xs.map (rd (bankAt (W.pc u iu))) = T.map some := of_decide_eq_true hc
  have e1 : (T.map some)[(x + j) % 4]? = some (rd (bankAt (W.pc u iu)) b) := by rw [← hc, List.getElem?_map, k7]; rfl
  rw [List.getElem?_map] at e1
  obtain ⟨tm, e2, e3⟩ := Option.map_eq_some_iff.1 e1
  have N := W.nx (List.getElem?_eq_getElem k2)
  have e4 := rd_ok N.win N.lt32 N.on.2 e3.symm
  rw [k8] at e4
  refine ⟨u, iu, T, tm, k2, k1, hT, k4, e2, ?_⟩
  rw [h3, k9, Option.some.inj e4]

/-- **A task's block is below 88, its slice below 16**, whoever reads it. -/
theorem task_block (B : ∀ (t : Thread k) (i : Nat), i ≤ (W.runs t).length → W.Past t i → Given W sumB t i) {t : Thread k} {i p x m a : Nat} (hx : (p, x, m, a) ∈ infos) (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = p) {j dj : Nat} (hj : j < m) (hdj : (Instr.dsts (line p).2)[j]? = some dj) :
    ∃ n, (W.st t (i + 1)).regs dj = some n ∧ (x + j = 4 → n ≤ 87) ∧ (x + j = 3 → n ≤ 15) ∧ (x + j = 0 → n ≤ 2) := by
  obtain ⟨u, iu, T, tm, h1, h2, h3, h4, h5, h6⟩ := task_told hx hi hd hp hpc hj hdj
  have K := (wide (F := []) rfl schedT_ok schedG_ok h1.le h2 (sched_given B iu h1.le h2)).1
  have Q : ∀ v b, (v, (⟨0, 0, b, 1, 0⟩ : Iv)) ∈ schedT → W.ρ u iu v % 2 ^ 32 ≤ b := fun v b h => by
    obtain ⟨y, e, -, g, -⟩ := K (v, ⟨0, 0, b, 1, 0⟩) (List.mem_append_left _ h)
    have e : W.ρ u iu v = 0 + y := e
    exact (Nat.mod_le ..).trans (by rw [e, Nat.zero_add]; exact g)
  refine ⟨_, h6, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h4 h5 <;> simp only [taskT, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h3 <;>
    rcases h3 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] at h4 <;> first | (exfalso; revert h4; decide) | skip
  all_goals obtain rfl := Option.some.inj h5
  · exact Q 138401 87 (by simp [schedT])
  · exact Nat.zero_le _
  · exact Q 138400 15 (by simp [schedT])
  · exact Nat.zero_le _
  · exact Q 138404 2 (by simp [schedT])
  · exact Nat.zero_le _
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.task_block
