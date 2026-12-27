import Kernels.GatedDelta.JournalOfActs
import Kernels.GatedDelta.InverseFair

/-! # Warps 0 to 3 keep to what is due -/

namespace Lachesis.GatedDelta.Inverse
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {p i n : Nat}

theorem powers_all {P : Code → Prop} (run : ∀ ps, P (.run ps [])) (ld : ∀ pc n i r, P (.op pc (.ld 4 (gate n i) [r]))) : ∀ x ∈ powers p n, P x := by
  intro x hx
  rw [powers, List.mem_append] at hx
  rcases hx with hx | hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> first | exact run _ | exact ld _ _ _ _
    · cases hx
  · obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx
    dsimp only at hx
    generalize (if 16 ≤ 1 + a/2 then 16 else 0) = e at hx
    split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl | rfl <;> first | exact run _ | exact ld _ _ _ _
    · subst hx; exact run _

set_option maxRecDepth 100000 in
theorem pair_beats : (pair p i n).flatMap Code.beats = (pair 0 i n).flatMap Code.beats := by
  have e {p} : (powers p n).flatMap Code.beats = [] := List.flatMap_eq_nil_iff.2 (powers_all (fun _ => rfl) fun _ _ _ _ => rfl)
  simp only [pair, part1, part2, List.flatMap_append, e]
  simp only [gates, betas, scaled, diagonal, joined, kept, weighed, List.flatMap_cons, List.flatMap_nil, Code.beats, Op.meets, hold, tell, ite_true, ite_false, Nat.one_ne_zero, List.nil_append]

set_option maxRecDepth 100000 in
theorem pair_inner : Beat.inners (some .inverse) ((pair 0 i n).flatMap Code.beats) := by
  refine .all ?_
  have e {p} : (powers p n).flatMap Code.beats = [] := List.flatMap_eq_nil_iff.2 (powers_all (fun _ => rfl) fun _ _ _ _ => rfl)
  simp only [pair, part1, part2, List.flatMap_append, e]
  simp only [gates, betas, scaled, diagonal, joined, kept, weighed, List.flatMap_cons, List.flatMap_nil, Code.beats, Op.meets, hold, tell, ite_true, ite_false, Nat.one_ne_zero, List.nil_append]
  rfl

theorem gate_high {n i : Nat} : Nat.ble 1024 (gate n i) = true := by rw [Nat.ble_eq, gate]; omega
theorem beta_high {n i : Nat} : Nat.ble 1024 (beta n i) = true := by rw [Nat.ble_eq, beta]; omega

theorem cell_high {m i j : Nat} (h : Nat.ble 1136 m = true) : Nat.ble 1024 (cell m i j) = true := by
  rw [Nat.ble_eq] at h ⊢
  unfold cell
  dsimp only
  generalize ha : m + 2*(64*i + j) = a
  have h1 : a/8 &&& 112 ≤ 112 := Nat.and_le_right
  have h2 := Nat.shiftRight_xor_distrib (a := a) (b := a/8 &&& 112) (i := 7)
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] at h2
  rw [show (a/8 &&& 112)/128 = 0 by omega, Nat.xor_zero] at h2
  omega
theorem inv_high {n u i j : Nat} : Nat.ble 1024 (cell (inv n u) i j) = true := cell_high (by rw [Nat.ble_eq, inv]; omega)
theorem wei_high {u i j : Nat} : Nat.ble 1024 (cell (wei u) i j) = true := cell_high (by rw [Nat.ble_eq, wei]; omega)

theorem powers_clear {l : Nat} : Code.clears l false (powers p n) = true := by
  have go : ∀ {as : List Code}, (∀ x ∈ as, x.clear l false = true ∧ x.met false = false) → Code.clears l false as = true := by
    intro as
    induction as with
    | nil => exact fun _ => rfl
    | cons a as ih =>
      intro h
      obtain ⟨h1, h2⟩ := h a (.head _)
      simp only [Code.clears, h1, h2, Bool.true_and]
      exact ih fun x hx => h x (.tail _ hx)
  exact go (powers_all (fun _ => ⟨rfl, rfl⟩) fun _ _ _ _ => ⟨gate_high, rfl⟩)

set_option maxRecDepth 100000 in
theorem joined_clear : ((List.range 128).all fun p => (List.range 3).all fun n => Code.clears (p%32) false (joined p n)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_clear (hp : p < 128) : Code.clears (p%32) false (pair p i n) = true := by
  have j : Code.clears (p%32) false (joined p n) = true := by
    have v {u} : inv n u = inv (n%3) u := inv_mod (by omega)
    have := List.all_eq_true.1 (List.all_eq_true.1 joined_clear p (List.mem_range.2 hp)) (n%3) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
    rw [show joined p n = joined p (n%3) by simp only [joined, v]]
    exact this
  unfold pair part1 part2
  refine Code.clears_append (Code.clears_append (Code.clears_append (Code.clears_append (Code.clears_append ?_ powers_clear) ?_)
    (Code.clears_append (Code.clears_append ?_ ?_) j)) ?_) ?_
  all_goals
    simp only [gates, betas, scaled, diagonal, kept, weighed, Code.clears, Code.clear, Code.met, hold, tell, gate_high, beta_high, inv_high, wei_high,
      Channel.word, Op.meets, ite_true, Bool.and_true, Bool.true_and]
    try decide +kernel

theorem drain_clear {l : Nat} : Code.clears l false (drain i n) = true := by
  simp only [drain, hold, Code.clears, Code.clear, Bool.and_true, Bool.true_and]
  try decide +kernel

/-- What is due to a warp of these. -/
def due (k : KLaunch) (c : Nat) : List Beat :=
  .regs 365 :: .bar .alloc :: ((setup1 ++ setup2 ++ setup3).flatMap Code.beats ++
    ((List.range (tasks k c)).flatMap fun i => (List.range (chunks k c i / 2)).flatMap fun a => (pair 0 i (prior k c i + 2*a)).flatMap Code.beats) ++
    (drain (tasks k c) (prior k c (tasks k c))).flatMap Code.beats)

/-- The part of the loop, and the waits at its end. -/
theorem due_inner (k : KLaunch) (c : Nat) : ∃ bs, Beat.inners (some .inverse) bs ∧ due k c = .regs 365 :: .bar .alloc :: (bs ++ [.bar .finish]) := by
  refine ⟨((setup1 ++ setup2 ++ setup3).flatMap Code.beats ++
    ((List.range (tasks k c)).flatMap fun i => (List.range (chunks k c i / 2)).flatMap fun a => (pair 0 i (prior k c i + 2*a)).flatMap Code.beats)) ++
    ((drain (tasks k c) (prior k c (tasks k c))).flatMap Code.beats).dropLast, ?_, ?_⟩
  · exact ((Beat.inners.all rfl).append (.loop fun _ _ => .loop fun _ _ => pair_inner)).append (.all rfl)
  · rw [List.append_assoc]; rfl

theorem keeps (h : Setup k d) (hw : wp t < 4) : (tree d t).Keeps t ⟨none, due k t.1, false, false⟩ := by
  have hp : t.2.val < 128 := by unfold wp at hw; omega
  have hw' : wp t < 8 := by omega
  unfold tree setup finish due
  refine .parameter (.regs (by decide +kernel) (.bar (by decide) (by decide +kernel) (.handle (.inl (by omega)) ?_ ?_)))
  · have := due_inner k t.1
    obtain ⟨bs, h1, h2⟩ := this
    unfold due at h2
    rw [(List.cons.inj (List.cons.inj h2).2).2]
    simp only [List.mem_append, not_or]
    exact ⟨fun hy => (nomatch h1 _ hy), by simp⟩
  have stop : Beat.bar .finish ∈ (drain (tasks k t.1) (prior k t.1 (tasks k t.1))).flatMap Code.beats := by simp [drain, Code.beats]
  simp only [List.flatMap_append, List.append_assoc]
  refine .acts h hw' (by rfl) (.inr rfl) fun _ => .parameter (.acts h hw' (by rfl) (.inr rfl) fun _ => .acts h hw' (by rfl) (.inr rfl) fun _ => .parameter ?_)
  refine .loop (fun i hi q bs in1 sub => .bounds (h.seq_lt t.1.isLt hi) ?_) ?_
  · refine .loop (fun a _ q bs in2 sub => ?_) sub
    rw [← pair_beats (p := t.2)]
    exact .acts h hw' (pair_clear hp) (.inl (in2 _ (in1 _ stop))) fun _ => sub
  · rw [← List.append_nil (List.flatMap _ _)]
    exact .acts h hw' drain_clear (.inr rfl) fun _ => .quit rfl

end Lachesis.GatedDelta.Inverse
#print axioms Lachesis.GatedDelta.Inverse.keeps
