import Kernels.GemmListener.TmemLists

/-! # No action but the allocation and the loads of the address touches the bytes from 384 to 512 -/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V : Nat} {x : Entry}

/-- The action's bytes lie before 384 or from 512 on. -/
def Act.clear : Act → Prop
  | .init o _ | .wait o _ _ _ | .query o _ _ | .arrive _ o _ _ _ | .commit o _ => o + 8 ≤ 384
  | .ask s | .answer s _ => s < 2
  | .load _ o o' _ _ _ _ => 33792 ≤ o ∧ o' + 8 ≤ 384
  | .put o _ _ _ => 512 ≤ o
  | _ => True

attribute [local irreducible] field

theorem far_opening (hx : x ∈ opening k c w l W) : x.act.clear := by
  have key {i m : Nat} {xs : List (Nat × Nat × Nat)} (hs : ∀ p ∈ xs, p.2.1 + 8 ≤ 384) (h : x ∈ setUp i m xs) : x.act.clear := by
    simp only [setUp, op, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨p, hp, rfl⟩
    · exact True.intro
    · exact hs p hp
  have f0 : ∀ p ∈ inits0 k c, p.2.1 + 8 ≤ 384 := fun p hp => by
    unfold inits0 at hp
    obtain ⟨s, -, hs, h⟩ := mem_loop.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [fullAt, emptyAt] <;> omega
  unfold opening at hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (split at h; · first | exact key f0 h | exact key (by decide) h
       · cases h)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl | rfl | rfl | rfl <;> exact True.intro)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl | rfl | rfl <;> exact True.intro)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl | rfl <;> exact True.intro)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl <;> exact True.intro)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       obtain ⟨-, rfl⟩ := h; show doneAt + 8 ≤ 384; decide)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h; subst h; exact True.intro)

/-- Shows it of the entry at hand. -/
local macro "far" : tactic => `(tactic| (
  simp only [Act.clear, fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt, rowsAt, colsAt, bufAt] <;> omega))

theorem far_reading {v j m : Nat} {i : Fin 5 → Nat} (hx : x ∈ reading v j m i) : x.act.clear := by
  simp only [reading, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | far

theorem far_at (hx : x ∈ acts k c w l W a V) : x.act.clear := by
  unfold acts at hx
  simp only [List.mem_append, mem_loop] at hx
  rcases hx with ((h | h) | ⟨v, -, hv, h⟩) | h
  · exact far_opening h
  · unfold before at h
    repeat' split at h
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl | rfl | rfl <;> exact True.intro
    · rcases h with rfl | rfl <;> exact True.intro
  · unfold visit at h
    split at h
    · unfold loading at h
      simp only [List.mem_append, mem_loop] at h
      rcases h with (((h | h) | ⟨j, -, -, h⟩) | h) | h
      · split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> far
        · cases h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; far
      · unfold load1 at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
        rcases h with (((rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩ <;> first | exact True.intro | far
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact True.intro
      · exact far_reading h
    split at h
    · unfold listening at h
      simp only [List.mem_append, mem_loop] at h
      rcases h with ⟨j, -, -, h⟩ | h
      · unfold hear1 at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | far
      · exact far_reading h
    split at h
    · unfold asking at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
      rcases h with ((((rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl) | h) <;> first | exact far_reading h | exact True.intro | far
    split at h
    · unfold multiplying at h
      dsimp only at h
      split at h
      · simp only [List.mem_append, mem_loop, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((h | rfl | rfl) | ⟨j, -, hj, h⟩) | rfl | rfl
        · exact far_reading h
        · far
        · far
        · unfold mul1 at h
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ((rfl | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | far
        · exact True.intro
        · far
      · exact far_reading h
    split at h
    · have sc {q m i i' i'' : Nat} (h : x ∈ scaled k c w l a v q m i i' i'') : x.act.clear := by
        unfold scaled at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right, List.mem_map] at h
        rcases h with (((⟨-, rfl | rfl⟩ | rfl) | ⟨-, rfl | rfl | rfl⟩) | ⟨j, -, rfl⟩) | rfl | rfl <;> first | exact True.intro | far
      have ss {q m i : Nat} (h : x ∈ scales k v q m i) : x.act.clear := by
        unfold scales at h
        split at h
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; exact True.intro
        · cases h
      have cp {q m i i' : Nat} (h : x ∈ copied k c w a v q m i i') : x.act.clear := by
        unfold copied at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
        rcases h with ⟨-, rfl | rfl | rfl⟩ | rfl <;> exact True.intro
      unfold storing at h
      dsimp only at h
      simp only [List.mem_append] at h
      rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;> first | exact ss h | exact cp h | exact far_reading h | exact sc h | (obtain rfl := List.mem_singleton.1 h; far) | skip
      · unfold scaleRow at h
        repeat' split at h
        all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        all_goals subst h; exact True.intro
      · unfold scaleCol at h
        repeat' split at h
        all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        · rcases h with (rfl | rfl) | rfl <;> exact True.intro
        · rcases h with rfl | rfl <;> exact True.intro
        · subst h; exact True.intro
    · cases h
  · unfold closing at h
    dsimp only at h
    split at h
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; far
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> far
    split at h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
      rcases h with (((rfl | h) | rfl | rfl | rfl) | ⟨hc, rfl⟩) | rfl <;> first | exact True.intro | far | skip
      split at h
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; far
      · obtain rfl := List.mem_singleton.1 h; far
    · cases h

end Lachesis.GemmListener
