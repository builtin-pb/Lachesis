import Kernels.GatedDelta.Setup

/-! # Which block takes each head of each prompt

All counters here are natural numbers. The output allocation bounds both the signed task counter, including its last increment, and the row offsets used to index the two gates.
-/

namespace Lachesis.GatedDelta
open Front

theorem head_lt (k : KLaunch) (c i : Nat) : headNo k c i < 32 :=
  Nat.mod_lt _ (by decide)

theorem chunks_even (k : KLaunch) (c i : Nat) : chunks k c i % 2 = 0 := by
  unfold chunks
  omega

theorem prior_even (k : KLaunch) (c i : Nat) : prior k c i % 2 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prior, Nat.add_mod, ih, chunks_even]

theorem task_eq (k : KLaunch) (c i : Nat) :
    32 * seqNo k c i + headNo k c i = task k c i := Nat.div_add_mod _ _

theorem task_next (k : KLaunch) (c i : Nat) :
    task k c (i+1) = task k c i + k.nctas := by
  rw [task, task, Nat.succ_mul, Nat.add_assoc]

namespace Setup
variable {k : KLaunch} {d : KDecoded} (s : Setup k d)
include s

theorem nthreads : k.nthreads = 384 := by simp [KLaunch.nthreads, s.host.block]
theorem tid (t : Thread k) : t.2.val < 384 := by rw [← s.nthreads]; exact t.2.isLt
theorem wp_lt (t : Thread k) : wp t < 12 := Nat.div_lt_of_lt_mul (s.tid t)
theorem nctas : k.nctas = min (B k * 32) 148 := by simp [KLaunch.nctas, s.host.grid]
theorem cta (t : Thread k) : t.1.val < 148 := by have := t.1.isLt; have := s.nctas; omega
theorem grid_pos : 0 < k.nctas := by have := s.host.batch; rw [s.nctas]; omega

variable {b b' c i c' i' : Nat}

/-- Every sequence that precedes another contributes at least one row. -/
theorem gap (h : b ≤ b') (hb : b' ≤ B k) : start k b + (b' - b) ≤ start k b' := by
  induction b', h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have := ih (by omega)
    have := s.host.rising j hb
    omega

theorem start_mono (h : b ≤ b') (hb : b' ≤ B k) : start k b ≤ start k b' := by
  have := s.gap h hb
  omega

theorem start_le (hb : b ≤ B k) : start k b ≤ T k := s.start_mono hb le_rfl

theorem batch_le : B k ≤ T k := by
  have := s.gap (Nat.zero_le (B k)) le_rfl
  unfold T
  omega

theorem total_le : T k ≤ 35205120 := by
  have := s.host.room
  rw [Arr.size] at this
  omega

theorem rows_pos (hb : b < B k) : 0 < rows k b := Nat.sub_pos_of_lt (s.host.rising b hb)

theorem rows_end (hb : b < B k) : start k b + rows k b = start k (b+1) :=
  Nat.add_sub_of_le (s.host.rising b hb).le

theorem rows_le (hb : b < B k) : rows k b ≤ T k :=
  (Nat.sub_le ..).trans (s.start_le hb)

theorem task_iff (hc : c < k.nctas) : task k c i < B k * 32 ↔ i < tasks k c := by
  unfold task tasks
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le s.grid_pos]
  have := s.nctas
  omega

theorem seq_lt (hc : c < k.nctas) (hi : i < tasks k c) : seqNo k c i < B k :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact (s.task_iff hc).2 hi)

/-- Division by the grid width recovers the assignment uniquely. -/
theorem task_div (hc : c < k.nctas) (i : Nat) :
    task k c i % k.nctas = c ∧ task k c i / k.nctas = i := by
  unfold task
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc, Nat.add_mul_div_right _ _ s.grid_pos,
    Nat.div_eq_of_lt hc, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem task_inj (hc : c < k.nctas) (hc' : c' < k.nctas) (he : task k c i = task k c' i') :
    c = c' ∧ i = i' := by
  have := s.task_div hc i
  rw [he, (s.task_div hc' i').1, (s.task_div hc' i').2] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem cover {h : Nat} (hb : b < B k) (hh : h < 32) :
    ∃ c < k.nctas, ∃ i < tasks k c, seqNo k c i = b ∧ headNo k c i = h := by
  let n := 32 * b + h
  have hc := Nat.mod_lt n s.grid_pos
  have he : task k (n % k.nctas) (n / k.nctas) = n := by
    rw [task, Nat.mul_comm, Nat.mod_add_div]
  refine ⟨_, hc, n / k.nctas, (s.task_iff hc).1 ?_, ?_⟩
  · rw [he]; unfold n; omega
  · rw [seqNo, headNo, he]
    unfold n
    omega

theorem task_next_lt (hc : c < k.nctas) (hi : i < tasks k c) : task k c (i+1) < 2 ^ 31 := by
  rw [task_next]
  have := (s.task_iff hc).2 hi
  have := s.nctas
  have := s.batch_le
  have := s.total_le
  omega

theorem chunks_pos (hc : c < k.nctas) (hi : i < tasks k c) : 0 < chunks k c i := by
  have := s.rows_pos (s.seq_lt hc hi)
  unfold chunks
  omega

theorem prior_gap (hc : c < k.nctas) (h : i ≤ i') (hi : i' ≤ tasks k c) :
    prior k c i + 2 * (i' - i) ≤ prior k c i' := by
  induction i', h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [prior]
    have := ih (by omega)
    have := s.chunks_pos hc hi
    have := chunks_even k c j
    omega

end Setup
end Lachesis.GatedDelta
