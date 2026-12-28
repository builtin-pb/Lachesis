import Kernels.GemmListener.AnswersList
import Kernels.GemmListener.Laws

/-! # Where the lists fill the stages and read them -/

namespace Lachesis.GemmListener.Stg
open Front Ans

variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V : Nat} {x : Entry}

/-- Step `j` of square `v`: of the warp that loads, of the one that multiplies, and of the one that listens. -/
def fill1 (k : KLaunch) (c l W : Nat) (a : Nat → Nat) (v j : Nat) : List Entry := load1 k c l W a v j (v * steps k + j) (m0 2 + v * (steps k + 1) + j) (if j < 8 then 437 else 494)
def use1 (k : KLaunch) (v j : Nat) : List Entry := mul1 k v j (v * steps k + j) (m0 0 + 3 + v * (5 * steps k + 1) + 5 * j)

def tell1 (k : KLaunch) (c v j : Nat) : List Entry := hear1 k c v j (v * steps k + j) (m0 3)

/-- The step's two waits for the stage, and their fences. -/
theorem waits_mem {v j : Nat} (h : x ∈ (mul1 k v j (v * steps k + j) (m0 0 + 3 + v * (5 * steps k + 1) + 5 * j)).take 5) : x ∈ use1 k v j := List.mem_of_mem_take h

theorem fill_mem {v j : Nat} (hv : v < V) (hj : j < steps k) (h : x ∈ fill1 k c l W a v j) : x ∈ acts k c 2 l W a V := by
  refine of_visit hv ?_
  unfold visit loading
  simp only [↓reduceIte, List.mem_append, mem_loop]
  exact .inl (.inl (.inr ⟨j, by omega, by omega, h⟩))
theorem tell_mem {v j : Nat} (hr : rk k c % 2 = 1) (hl : l = W) (hv : v < V) (hj : j < steps k) (h : x ∈ tell1 k c v j) : x ∈ acts k c 3 l W a V := on_hear hv ⟨rfl, hr, hl⟩ hj h
theorem use_mem {v j : Nat} (hr : rk k c % 2 = 0) (hv : v < V) (hj : j < steps k) (h : x ∈ use1 k v j) : x ∈ acts k c 0 l W a V := by
  refine of_visit hv ?_
  unfold visit multiplying
  simp only [hr, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and, List.mem_append, mem_loop]
  exact .inl (.inr ⟨j, by omega, by omega, h⟩)

/-- The copies and the products are of these steps; the listener's arrivals are seen in the whole cluster; whatever else writes to shared memory by its number stays below the stages. -/
def At (k : KLaunch) (c w l W : Nat) (a : Nat → Nat) (V : Nat) (x : Entry) : Prop := match x.act with
  | .load .. => w = 2 ∧ ∃ v < V, ∃ j < steps k, x ∈ fill1 k c l W a v j
  | .mma .. => w = 0 ∧ rk k c % 2 = 0 ∧ ∃ v < V, ∃ j < steps k, x ∈ use1 k v j
  | .arrive _ _ _ _ s => w = 3 → s = .cluster
  | .put o _ _ _ => o + 16 ≤ 33280
  | .stage i _ => i < 128
  | .cols i => i < 32
  | .store q _ _ _ => q < 4
  | _ => True

local macro "each" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, List.forall_mem_map, List.mem_range, all_loop, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, $ls,*]
  try (repeat' apply And.intro)
  all_goals try (intros; omega)))

theorem at_visit {v : Nat} (hw : w < 8) (hl : l < 32) (hv : v < V) : ∀ x ∈ visit k c w l W a v, At k c w l W a V x := by
  unfold visit
  split
  · subst w
    intro x hx
    unfold loading at hx
    simp only [List.mem_append, mem_loop] at hx
    rcases hx with (((hx | hx) | ⟨j, -, hj, hx⟩) | hx) | hx
    · revert x; each [all_ite, At]
    · revert x; each [At]
    · have h : x ∈ fill1 k c l W a v j := hx
      unfold At
      split <;> try first | trivial | exact fun h => absurd h (by decide)
      · exact ⟨rfl, v, hv, j, by omega, h⟩
      all_goals (exfalso; rename_i e; revert e; revert x; unfold load1; each [all_ite, reduceCtorEq])
    · revert x; each [At]
    · revert x; unfold reading; each [At]
  split
  · unfold listening hear1 reading; simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, all_loop, List.not_mem_nil, false_imp_iff, implies_true, and_true, At, all_ite]
  split
  · unfold asking reading; each [all_ite, At]
  split
  · subst w
    unfold multiplying; dsimp only
    split
    · rename_i hr
      intro x hx
      simp only [List.mem_append, mem_loop] at hx
      rcases hx with ((hx | hx) | ⟨j, -, hj, hx⟩) | hx
      · revert x; unfold reading; each [At]
      · revert x; each [At]
      · have h : x ∈ use1 k v j := hx
        unfold At
        split <;> try first | trivial | exact fun h => absurd h (by decide)
        · exfalso; rename_i e; revert e; revert x; unfold mul1; each [all_ite, reduceCtorEq]
        · exact ⟨rfl, hr, v, hv, j, by omega, h⟩
        all_goals (exfalso; rename_i e; revert e; revert x; unfold mul1; each [all_ite, reduceCtorEq])
      · revert x; each [At]
    · unfold reading; each [At]
  split
  · have hx (n : Nat) (hn : n < 4) (j : Nat) (hj : j < 4) : n ^^^ j < 4 := Nat.xor_lt_two_pow (n := 2) hn hj
    unfold storing scales scaled copied reading
    dsimp only
    each [all_ite, At]
    · unfold scaleRow; split <;> [split; skip] <;> each [At]
    · unfold scaleCol; split <;> [split; skip] <;> each [At]
    all_goals (intro j hj; have := hx _ (Nat.mod_lt ((32 * (w - 4) + l) / 2) (by decide : 0 < 4)) j hj; unfold bufAt; omega)
  · each []

theorem at_opening : ∀ x ∈ opening k c w l W, At k c w l W a V x := by
  unfold opening setUp initFence op; each [all_ite, At]
theorem at_before : ∀ x ∈ before w, At k c w l W a V x := by
  unfold before op; split <;> [skip; split] <;> each [At]
theorem at_closing : ∀ x ∈ closing k c w V, At k c w l W a V x := by
  unfold closing; dsimp only
  split <;> [skip; split <;> [skip; split <;> [split; skip]]] <;> each [At]

theorem at_acts (hw : w < 8) (hl : l < 32) (h : x ∈ acts k c w l W a V) : At k c w l W a V x := by
  rcases parts h with h | h | ⟨v, hv, h⟩ | h
  exacts [at_opening _ h, at_before _ h, at_visit hw hl hv _ h, at_closing _ h]

/-- What a filling of the stage `s` copies, in the block of rank `r`: the parts 0, half of its rows, and 1, its columns, to whom (`ds`) and where to (`o`). -/
def Piece (r s q : Nat) (ds : List Nat) (o : Nat) : Prop := q = 0 ∧ ds = [r % 2, r % 2 + 2] ∧ o = rowsAt s + 8192 * (r / 2) ∨ q = 1 ∧ ds = [r] ∧ o = colsAt s

theorem load_at {v j : Nat} {ds : List Nat} {o o' : Nat} {b : Arr} {X Y Z : Nat} (h : x ∈ fill1 k c l W a v j) (hx : x.act = .load ds o o' b X Y Z) :
    x.v = v + 1 ∧ x.j = j + 1 ∧ (if j < 8 then 437 else 494) + 6 < x.i ∧ x.lead = true ∧ o' = fullAt ((v * steps k + j) % 8) ∧ Piece (rk k c) ((v * steps k + j) % 8) (Wd.part x.i) ds o := by
  have hp : ∀ n, (n = 437 ∨ n = 494) → Wd.part (n + 34 + (if n = 437 then 0 else 1)) = 0 ∧ Wd.part (n + 40 + (if n = 437 then 0 else 1)) = 1 := by rintro n (rfl | rfl) <;> decide
  obtain ⟨p0, p1⟩ := hp (if j < 8 then 437 else 494) (by split <;> simp)
  unfold fill1 load1 at h
  generalize (if j < 8 then 437 else 494) = n at *
  dsimp only at h
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩ <;> cases hx
  · exact ⟨rfl, rfl, by dsimp only; omega, rfl, rfl, .inl ⟨p0, rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, by dsimp only; omega, rfl, rfl, .inr ⟨p1, rfl, rfl⟩⟩

theorem mma_at {v j s t q : Nat} {b : Bool} (h : x ∈ use1 k v j) (hx : x.act = .mma s t b q) : x.v = v + 1 ∧ x.j = j + 1 ∧ 905 < x.i ∧ x.i < 999 ∧ x.lead = true ∧ s = (v * steps k + j) % 8 := by
  unfold use1 mul1 at h
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hx <;> exact ⟨rfl, rfl, by simp, by simp, rfl, rfl⟩

end Lachesis.GemmListener.Stg
