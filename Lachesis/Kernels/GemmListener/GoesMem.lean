import Kernels.GemmListener.GoesList

/-! # The entries that a phase needs are on the lists -/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {c w l W V v : Nat} {a : Nat → Nat}

theorem mem_ask (hw : w = 1) (hr : rk k c = 0) :
    (∃ m, ⟨v + 1, 0, 731, m, .wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ ∈ visit k c w l W a v) ∧
    (∃ m, ⟨v + 1, 0, 735, m, .arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster, false⟩ ∈ visit k c w l W a v) ∧
    (∃ m, ⟨v + 1, 0, 740, m, .wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster, false⟩ ∈ visit k c w l W a v) ∧
    (l < 4 → ∃ m, ⟨v + 1, 0, 746, m, .arrive l (ansAt (v % 2)) 16 .release .cta, false⟩ ∈ visit k c w l W a v) ∧
    ∃ m, ⟨v + 1, 0, 757, m, .ask (v % 2), true⟩ ∈ visit k c w l W a v := by
  unfold visit; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hw, hr⟩]; unfold asking; dsimp only
  exact ⟨⟨m0 w + v, by simp⟩, ⟨m0 w + v, by simp⟩, ⟨m0 w + v, by simp⟩, fun h => ⟨m0 w + v, by simp [h]⟩, ⟨m0 w + v + 1, by simp⟩⟩

theorem mem_go (hw : w = 2) (hr : rk k c = 0) :
    (∃ m, ⟨v + 1, 0, 410, m, .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩ ∈ visit k c w l W a v) ∧
    ∃ m, ⟨v + 1, 0, 412, m, .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩ ∈ visit k c w l W a v := by
  unfold visit; rw [ite_eq_left hw]; unfold loading; dsimp only; rw [ite_eq_left hr]
  exact ⟨⟨_, by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.head _))))⟩, ⟨_, by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.tail _ (.head _)))))⟩⟩

/-- Who reads the answers, where it waits, and where it says that it has read. -/
theorem mem_read (hw : w = 2 ∨ w = 1 ∧ rk k c = 0 ∨ w = 0 ∨ 4 ≤ w ∨ w = 3 ∧ rk k c % 2 = 1 ∧ l = W) :
    ∃ (j i i' m : Nat), (⟨v + 1, j, i, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ : Entry) ∈ visit k c w l W a v ∧ ⟨v + 1, j, i', m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ ∈ visit k c w l W a v ∧ i < i' := by
  have key {j m : Nat} {i : Fin 5 → Nat} : (⟨v + 1, j, i 0, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ : Entry) ∈ reading v j m i ∧ ⟨v + 1, j, i 4, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ ∈ reading v j m i := by
    unfold reading; simp
  have fin {F : List Entry} {j m : Nat} {i : Fin 5 → Nat} (hF : ∀ x ∈ reading v j m i, x ∈ F) (hi : i 0 < i 4) : ∃ (j i i' m : Nat), (⟨v + 1, j, i, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ : Entry) ∈ F ∧ ⟨v + 1, j, i', m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ ∈ F ∧ i < i' :=
    ⟨j, i 0, i 4, m, hF _ key.1, hF _ key.2, hi⟩
  unfold visit
  by_cases h2 : w = 2
  · rw [ite_eq_left h2]; unfold loading; dsimp only
    exact fin (fun x hx => List.mem_append_right _ hx) (by decide)
  rw [ite_eq_right h2]
  by_cases h3 : w = 3 ∧ rk k c % 2 = 1 ∧ l = W
  · rw [ite_eq_left h3]; unfold listening; dsimp only
    exact fin (fun x hx => List.mem_append_right _ hx) (by decide)
  rw [ite_eq_right h3]
  by_cases h1 : w = 1 ∧ rk k c = 0
  · rw [ite_eq_left h1]; unfold asking; dsimp only
    exact fin (fun x hx => List.mem_append_right _ hx) (by decide)
  rw [ite_eq_right h1]
  by_cases h0 : w = 0
  · rw [ite_eq_left h0]; unfold multiplying; dsimp only
    split
    · exact fin (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))) (by decide)
    · exact fin (fun x hx => hx) (by decide)
  rw [ite_eq_right h0, ite_eq_left (by omega)]; unfold storing; dsimp only
  exact fin (fun x hx => by simp only [List.mem_append]; iterate 15 left
                            exact hx) (by decide)

theorem base_eq (j : Nat) : (if j < 8 then 437 else 494) = base j := rfl
theorem base_or (j : Nat) : base j = 437 ∨ base j = 494 := by unfold base; split <;> simp

/-- A step of the loading warp. -/
theorem mem_load {j : Nat} (hw : w = 2) (hj : j < steps k) :
    (∃ m, ⟨v + 1, j + 1, base j + 5, m, .wait (emptyAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8)) .relaxed .cluster, false⟩ ∈ visit k c w l W a v) ∧
    (∃ m, ⟨v + 1, j + 1, base j + 24, m, .elect, false⟩ ∈ visit k c w l W a v) ∧
    (l = W → ∃ m, ⟨v + 1, j + 1, base j + 9, m, .arrive (rk k c) (fullAt ((v * steps k + j) % 8)) 24576 .relaxed .cluster, false⟩ ∈ visit k c w l W a v) ∧
    (∃ i m o x y z, Wd.part i = 0 ∧ i < 1904 ∧ (⟨v + 1, j + 1, i, m, .load [rk k c % 2, rk k c % 2 + 2] o (fullAt ((v * steps k + j) % 8)) .tokens x y z, true⟩ : Entry) ∈ visit k c w l W a v) ∧
    ∃ i m o x y z, Wd.part i = 1 ∧ i < 1904 ∧ (⟨v + 1, j + 1, i, m, .load [rk k c] o (fullAt ((v * steps k + j) % 8)) .weight x y z, true⟩ : Entry) ∈ visit k c w l W a v := by
  have key {x : Entry} (hx : x ∈ load1 k c l W a v j (v * steps k + j) (m0 w + v * (steps k + 1) + j) (base j)) : x ∈ visit k c w l W a v := by
    unfold visit; rw [ite_eq_left hw]; unfold loading; dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_loop.2 ⟨j, Nat.zero_le _, by omega, ?_⟩)))
    rwa [base_eq]
  refine ⟨⟨_, key (by unfold load1; exact .head _)⟩, ⟨_, key (by unfold load1; dsimp only; simp only [List.mem_append]; exact .inl (.inr (.tail _ (.head _))))⟩,
    fun h => ⟨_, key (by unfold load1; dsimp only; simp only [List.mem_append]; exact .inl (.inl (.inr (by rw [ite_eq_left h]; exact .head _))))⟩,
    ⟨_, _, _, _, _, _, ?_, ?_, key (by unfold load1; dsimp only; simp only [List.mem_append]; exact .inl (.inr (.tail _ (.tail _ (.head _)))))⟩,
    ⟨_, _, _, _, _, _, ?_, ?_, key (by unfold load1; dsimp only; simp only [List.mem_append]; exact .inl (.inr (.tail _ (.tail _ (.tail _ (.head _))))))⟩⟩
  all_goals rcases base_or j with h | h <;> rw [h] <;> decide

/-- A step of the lane that listens. -/
theorem mem_hear {j : Nat} (hw : w = 3 ∧ rk k c % 2 = 1 ∧ l = W) (hj : j < steps k) :
    (∃ m, ⟨v + 1, j + 1, 1904, m, .wait (fullAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8 + 1)) .acquire .cta, false⟩ ∈ visit k c w l W a v) ∧
    (∃ m, ⟨v + 1, j + 1, 1907, m, .arrive (lead (rk k c)) (fullAt ((v * steps k + j) % 8)) 0 .relaxed .cluster, false⟩ ∈ visit k c w l W a v) ∧
    ∀ r, r % 2 = 1 → r < 4 → ∃ i m, 1907 < i ∧ (⟨v + 1, j + 1, i, m, .arrive r (emptyAt ((v * steps k + j) % 8)) 0 .relaxed .cluster, false⟩ : Entry) ∈ visit k c w l W a v := by
  have key {x : Entry} (hx : x ∈ hear1 k c v j (v * steps k + j) (m0 w)) : x ∈ visit k c w l W a v := by
    unfold visit; rw [ite_eq_right (by omega), ite_eq_left hw]; unfold listening; dsimp only
    exact List.mem_append_left _ (mem_loop.2 ⟨j, Nat.zero_le _, by omega, hx⟩)
  refine ⟨⟨_, key (.head _)⟩, ⟨_, key (.tail _ (.tail _ (.head _)))⟩, fun r h h4 => ?_⟩
  obtain rfl | rfl : r = 1 ∨ r = 3 := by omega
  · exact ⟨1912, _, by decide, key (.tail _ (.tail _ (.tail _ (.head _))))⟩
  · exact ⟨1917, _, by decide, key (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

/-- A square of the multiplying warp. -/
theorem mem_mult (hw : w = 0) (hr : rk k c % 2 = 0) :
    (∃ m, ⟨v + 1, 0, 890, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ ∈ visit k c w l W a v) ∧
    (∃ m, ⟨v + 1, steps k + 1, 1014, m, .elect, false⟩ ∈ visit k c w l W a v) ∧
    (∃ m, ⟨v + 1, steps k + 1, 1021, m, .commit (tfullAt (v % 4)) [rk k c, rk k c + 1], true⟩ ∈ visit k c w l W a v) ∧
    ∀ j < steps k, ((∃ m, ⟨v + 1, j + 1, 901, m, .wait (fullAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8 + 1)) .relaxed .cluster, false⟩ ∈ visit k c w l W a v) ∧
        ∃ m, ⟨v + 1, j + 1, 903, m, .wait (fullAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8 + 1)) .acquire .cta, false⟩ ∈ visit k c w l W a v) ∧
      (∃ m, ⟨v + 1, j + 1, 999, m, .elect, false⟩ ∈ visit k c w l W a v) ∧
      ∃ m, ⟨v + 1, j + 1, 1005, m, .commit (emptyAt ((v * steps k + j) % 8)) [0, 1, 2, 3], true⟩ ∈ visit k c w l W a v := by
  unfold visit; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; unfold multiplying; dsimp only; rw [ite_eq_left hr]
  refine ⟨⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _))))⟩, ⟨_, List.mem_append_right _ (.head _)⟩, ⟨_, List.mem_append_right _ (.tail _ (.head _))⟩, fun j hj => ?_⟩
  have key {x : Entry} (hx : x ∈ mul1 k v j (v * steps k + j) (m0 w + 3 + v * (5 * steps k + 1) + 5 * j)) : x ∈ loop (fun j => mul1 k v j (v * steps k + j) (m0 w + 3 + v * (5 * steps k + 1) + 5 * j)) (steps k) 0 :=
    mem_loop.2 ⟨j, Nat.zero_le _, by omega, hx⟩
  exact ⟨⟨⟨m0 w + 3 + v * (5 * steps k + 1) + 5 * j, List.mem_append_left _ (List.mem_append_right _ (key (by unfold mul1; simp)))⟩, ⟨m0 w + 3 + v * (5 * steps k + 1) + 5 * j, List.mem_append_left _ (List.mem_append_right _ (key (by unfold mul1; simp)))⟩⟩, ⟨m0 w + 3 + v * (5 * steps k + 1) + 5 * j + 4, List.mem_append_left _ (List.mem_append_right _ (key (by unfold mul1; simp)))⟩,
    ⟨m0 w + 3 + v * (5 * steps k + 1) + 5 * j + 5, List.mem_append_left _ (List.mem_append_right _ (key (by unfold mul1; simp)))⟩⟩

theorem mem_store (hw : 4 ≤ w) :
    (∃ m, ⟨v + 1, 0, 1423, m, .wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta, false⟩ ∈ visit k c w l W a v) ∧
    ∃ m, ⟨v + 1, 0, 1762, m, .arrive (lead (rk k c)) (temptyAt (v % 4)) 0 .relaxed .cluster, false⟩ ∈ visit k c w l W a v := by
  unfold visit; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; unfold storing; dsimp only
  simp only [List.mem_append, or_assoc]
  let m := if field k 1304 1 = 1 then m0 w + 1 + v * meets4 k + 1 else m0 w + 1 + v * meets4 k
  refine ⟨⟨m, .inr (.inr (.inr (.inr (.inr (.inl (by unfold scaled; exact .head _))))))⟩, ⟨m + 9 + 2, ?_⟩⟩
  iterate 14 right
  left
  unfold scaled; dsimp only; simp only [List.mem_append]
  exact .inl (.inl (.inr (.tail _ (.tail _ (.head _)))))

/-- The storing warps meet at the same lines. -/
theorem mem_lap (hw : 4 ≤ w) {i : Nat} (hi : i ∈ laps k) : ∃ m, ⟨v + 1, 0, i, m, .barSync 1 128, false⟩ ∈ visit k c w l W a v := by
  unfold visit; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; unfold storing; dsimp only
  have sd {q m i i' i'' : Nat} : (⟨v + 1, 0, i'', if q = 3 then m + 2 else m + 1, .barSync 1 128, false⟩ : Entry) ∈ scaled k c w l a v q m i i' i'' := by
    unfold scaled; dsimp only; exact List.mem_append_right _ (.tail _ (.head _))
  have cp {q m i i' : Nat} : (⟨v + 1, 0, i', m, .barSync 1 128, false⟩ : Entry) ∈ copied k c w a v q m i i' := by
    unfold copied; dsimp only; exact List.mem_append_right _ (.head _)
  simp only [List.mem_append, or_assoc]
  unfold laps at hi
  simp only [List.mem_append, mem_ite, List.mem_cons, List.not_mem_nil, or_false, and_false] at hi
  let m := if field k 1304 1 = 1 then m0 w + 1 + v * meets4 k + 1 else m0 w + 1 + v * meets4 k
  rcases hi with ⟨h, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨m0 w + 1 + v * meets4 k, .inr (.inr (.inl ?_))⟩
    unfold scaleCol; rw [ite_eq_left h]; exact List.mem_append_right _ (.head _)
  · exact ⟨if (0 : Nat) = 3 then m + 2 else m + 1, by
      iterate 5 right
      exact .inl sd⟩
  · exact ⟨m + 2, by
      iterate 6 right
      exact .inl cp⟩
  · exact ⟨if (1 : Nat) = 3 then m + 3 + 2 else m + 3 + 1, by
      iterate 8 right
      exact .inl sd⟩
  · exact ⟨m + 5, by
      iterate 9 right
      exact .inl cp⟩
  · exact ⟨if (2 : Nat) = 3 then m + 6 + 2 else m + 6 + 1, by
      iterate 11 right
      exact .inl sd⟩
  · exact ⟨m + 8, by
      iterate 12 right
      exact .inl cp⟩
  · exact ⟨if (3 : Nat) = 3 then m + 9 + 2 else m + 9 + 1, by
      iterate 14 right
      exact .inl sd⟩
  · exact ⟨m + 12, by
      iterate 15 right
      exact cp⟩

theorem mem_gone (hw : w = 0) : ∃ i m wr, (⟨V + 1, 0, i, m, .arrive (mate (rk k c)) doneAt 0 wr .cluster, false⟩ : Entry) ∈ closing k c w V ∧ i = if rk k c % 2 = 0 then 1086 else 1073 := by
  unfold closing; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; dsimp only
  by_cases hr : rk k c % 2 = 0 <;> simp only [hr, ↓reduceIte]
  · exact ⟨_, _, _, List.mem_append_left _ (List.mem_append_right _ (.head _)), rfl⟩
  · exact ⟨_, _, _, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))), rfl⟩

theorem mem_end (hw : w = 0) : ∃ m m', (⟨V + 1, 0, 1034, m, .relinquish, false⟩ : Entry) ∈ closing k c w V ∧ ⟨V + 1, 0, 1088, m', .dealloc, false⟩ ∈ closing k c w V := by
  unfold closing; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; dsimp only
  exact ⟨_, _, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _)))), List.mem_append_right _ (.head _)⟩
end Lachesis.GemmListener
