import Proofs.Snapshot.Sampling.Row

/-!
# The shapes of the kernel's reductions

Every register of a reduction stands for the items of an interval, and each step joins two adjacent intervals. `Tree H A`
says that much: `H a b v` is that `v` stands for the items `a` up to `b`, `A v w z` that a step gives `z` from `v` and `w`.
The three shapes need no more: the halving over a warp (`Tree.halve`), one item after another (`Tree.fold`), and the
warp's exclusive scan (`Tree.scan`). A register is a function of the thread; thread `t` is lane `t % 32` of warp `t / 32`,
and a shuffle's word is reduced modulo `2 ^ 32`, as its line says.
-/

namespace Lachesis.Samp

/-- `H a b v`: `v` stands for the items `a` up to `b`; `A v w z`: joining `v` and `w`, in either order, gives `z`. Two intervals
join within a warp, or where warps meet. -/
structure Tree (H : Nat → Nat → Nat → Prop) (A : Nat → Nat → Nat → Prop) : Prop where
  lt {a b v} : H a b v → v < 2 ^ 32
  comm {v w z} : A v w z → A w v z
  join {a b c v w z} : a ≤ b → b ≤ c → c ≤ 32 * (a / 32) + 32 ∨ 32 ∣ b → H a b v → H b c w → A v w z → H a c z

namespace Tree
variable {H : Nat → Nat → Nat → Prop} {A : Nat → Nat → Nat → Prop} (T : Tree H A) {a b c w : Nat}
include T

/-- The warps' words are again a tree's items. -/
theorem warps : Tree (fun a b => H (32 * a) (32 * b)) A := ⟨T.lt, T.comm, fun h h' _ => T.join (by omega) (by omega) (.inr (by omega))⟩

theorem shuffled {v x z : Nat} (ab : a ≤ b) (bc : b ≤ c) (one : c ≤ 32 * (a / 32) + 32) (h : H a b v) (h' : H b c x) (s : A v (x % 2 ^ 32) z) :
    H a c z :=
  T.join ab bc (.inl one) h h' (Nat.mod_eq_of_lt (T.lt h') ▸ s)

/-- **Halving**: a lane that takes in the one `k` further, for `k = 1, 2, 4, 8, 16`, stands for the `2 k` threads from it,
where the warp has as many; so lane 0 for its warp. What the other lanes hold is no matter. -/
theorem halve {v₀ v₁ v₂ v₃ v₄ v₅ : Nat → Nat} (h : ∀ t, t / 32 = w → H t (t + 1) (v₀ t))
    (s₁ : ∀ t, t / 32 = w → t % 32 + 1 < 32 → A (v₀ t) (v₀ (t + 1) % 2 ^ 32) (v₁ t))
    (s₂ : ∀ t, t / 32 = w → t % 32 + 2 < 32 → A (v₁ t) (v₁ (t + 2) % 2 ^ 32) (v₂ t))
    (s₃ : ∀ t, t / 32 = w → t % 32 + 4 < 32 → A (v₂ t) (v₂ (t + 4) % 2 ^ 32) (v₃ t))
    (s₄ : ∀ t, t / 32 = w → t % 32 + 8 < 32 → A (v₃ t) (v₃ (t + 8) % 2 ^ 32) (v₄ t))
    (s₅ : ∀ t, t / 32 = w → t % 32 + 16 < 32 → A (v₄ t) (v₄ (t + 16) % 2 ^ 32) (v₅ t)) :
    H (32 * w) (32 * (w + 1)) (v₅ (32 * w)) := by
  have next : ∀ (k : Nat) (v v' : Nat → Nat), (∀ t, t / 32 = w → t % 32 + k ≤ 32 → H t (t + k) (v t)) →
      (∀ t, t / 32 = w → t % 32 + k < 32 → A (v t) (v (t + k) % 2 ^ 32) (v' t)) →
      ∀ t, t / 32 = w → t % 32 + 2 * k ≤ 32 → H t (t + 2 * k) (v' t) := fun k v v' h s t ht lt => by
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · exact T.shuffled le_rfl le_rfl (by omega) (h t ht (by omega)) (h t ht (by omega)) (s t ht (by omega))
    · have := h (t + k) (by omega) (by omega)
      rw [show t + k + k = t + 2 * k by omega] at this
      exact T.shuffled (by omega) (by omega) (by omega) (h t ht (by omega)) this (s t ht (by omega))
  exact next 16 v₄ v₅ (next 8 v₃ v₄ (next 4 v₂ v₃ (next 2 v₁ v₂ (next 1 v₀ v₁ (fun t ht _ => h t ht) s₁) s₂) s₃) s₄) s₅ _
    (by omega) (by omega)

/-- **One after another**, as a fold, the first item taken over the start. -/
theorem fold {f : Nat → Nat} {g : Nat → Nat → Nat} {z : Nat} (n : Nat) (one : a + (n + 1) ≤ 32 * (a / 32) + 32)
    (h : ∀ k ≤ n, H (a + k) (a + k + 1) (f k))
    (first : g z (f 0) = f 0) (step : ∀ v w, A v w (g v w)) :
    H a (a + (n + 1)) ((List.range (n + 1)).foldl (fun s k => g s (f k)) z) := by
  induction n with
  | zero => simpa [first] using h 0 le_rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    exact T.join (by omega) (by omega) (.inl (by omega)) (ih (by omega) fun k hk => h k (by omega)) (h (n + 1) le_rfl) (step ..)

end Tree

/-! ## The exclusive scan -/

/-- The scan's way up with stride `m`: the last lane of each `2 m` takes in the one `m` before, the others keep. -/
def Up (A : Nat → Nat → Nat → Prop) (w m : Nat) (v v' : Nat → Nat) : Prop := ∀ t, t / 32 = w →
  if (t + 1) % (2 * m) = 0 then A (v t) (v (t - m) % 2 ^ 32) (v' t) else v' t = v t

/-- Its way down: of each `2 m` lanes the last takes in the middle one, which takes the last one's; the others keep. -/
def Down (A : Nat → Nat → Nat → Prop) (w m : Nat) (v v' : Nat → Nat) : Prop := ∀ t, t / 32 = w →
  if (t + 1) % (2 * m) = 0 then A (v t) (v (t - m) % 2 ^ 32) (v' t)
  else if (t + 1) % (2 * m) = m then v' t = v (t + m) % 2 ^ 32 else v' t = v t

section
variable {A : Nat → Nat → Nat → Prop} {w m : Nat} {v v' x a : Nat → Nat}

/-- The way up from its lines: the shuffle's word, the sum and the choice. -/
theorem Up.of (hm : m ∈ [1, 2, 4, 8, 16]) (shfl : ∀ t, t / 32 = w → m ≤ t % 32 → x t = v (t - m) % 2 ^ 32)
    (add : ∀ t, t / 32 = w → A (v t) (x t) (a t))
    (selp : ∀ t, t / 32 = w → v' t = if (t + 1) % (2 * m) = 0 then a t else v t) : Up A w m v v' := by
  intro t ht
  rw [selp t ht]
  split
  · next h =>
    rw [← shfl t ht (by fin_cases hm <;> omega)]
    exact add t ht
  · rfl

private theorem flip : ∀ l < 32, ∀ m ∈ [1, 2, 4, 8, 16], ((l + 1) % (2 * m) = 0 → l ^^^ m = l - m ∧ m ≤ l) ∧
    ((l + 1) % (2 * m) = m → l ^^^ m = l + m) := by decide

/-- The way down from its lines: the shuffle's word, the sum and the two choices. -/
theorem Down.of (hm : m ∈ [1, 2, 4, 8, 16]) (shfl : ∀ t, t / 32 = w → x t = v (32 * w + (t % 32 ^^^ m)) % 2 ^ 32)
    (add : ∀ t, t / 32 = w → A (v t) (x t) (a t))
    (selp : ∀ t, t / 32 = w → v' t = if (t + 1) % (2 * m) = m then x t else if (t + 1) % (2 * m) = 0 then a t else v t) :
    Down A w m v v' := by
  intro t ht
  have far := flip (t % 32) (by omega) m hm
  have same : (t % 32 + 1) % (2 * m) = (t + 1) % (2 * m) ∧ m ≠ 0 := by
    fin_cases hm <;> omega
  rw [same.1] at far
  rw [selp t ht]
  split
  · next h =>
    obtain ⟨h1, h2⟩ := far.1 h
    rw [ite_eq_right (by omega), show t - m = 32 * w + (t % 32 - m) by omega, ← h1, ← shfl t ht]
    exact add t ht
  split
  · next h => rw [shfl t ht, far.2 h, show 32 * w + (t % 32 + m) = t + m by omega]
  · rfl

end

namespace Tree
variable {H : Nat → Nat → Nat → Prop} {A : Nat → Nat → Nat → Prop} (T : Tree H A) {w m : Nat} {u v v' d d' : Nat → Nat}
include T

/-- Up to stride `m` thread `t` stands for the `k` threads up to it, `k` the greatest power of two up to `m` that divides
`t + 1`. -/
private theorem up (hm : m ∈ [1, 2, 4, 8, 16]) (s : Up A w m v v')
    (h : ∀ k ∈ [1, 2, 4, 8, 16, 32], k ≤ m → ∀ t, t / 32 = w → (t + 1) % k = 0 → (k = m ∨ (t + 1) % (2 * k) ≠ 0) →
      H (t + 1 - k) (t + 1) (v t)) :
    ∀ k ∈ [1, 2, 4, 8, 16, 32], k ≤ 2 * m → ∀ t, t / 32 = w → (t + 1) % k = 0 → (k = 2 * m ∨ (t + 1) % (2 * k) ≠ 0) →
      H (t + 1 - k) (t + 1) (v' t) := by
  intro k hk le t ht dvd top
  have step := s t ht
  split at step
  · next zero =>
    have : k = 2 * m := by
      fin_cases hm <;> fin_cases hk <;> omega
    subst this
    have m' : m ∈ [1, 2, 4, 8, 16, 32] := by revert hm; simp; omega
    have half : (t + 1) % m = 0 ∧ (t - m) / 32 = w ∧ (t - m + 1) % m = 0 ∧ t + 1 - 2 * m = t - m + 1 - m ∧
        t + 1 - m = t - m + 1 ∧ 2 * m ≤ t + 1 ∧ 0 < m ∧ t + 1 ≤ 32 * ((t - m + 1 - m) / 32) + 32 := by
      fin_cases hm <;> omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := half
    have right := h m m' le_rfl t ht h1 (.inl rfl)
    have left := h m m' le_rfl (t - m) h2 h3 (.inl rfl)
    rw [h5] at right
    rw [h4]
    exact T.join (by omega) (by omega) (.inl h8) left right (T.comm (Nat.mod_eq_of_lt (T.lt left) ▸ step))
  · next nz =>
    rw [step]
    have : k ≤ m ∧ (k = m ∨ (t + 1) % (2 * k) ≠ 0) := by
      fin_cases hm <;> fin_cases hk <;> omega
    exact h k hk this.1 t ht dvd this.2

/-- From stride `2 m` to `m` on the way down: the last lane of each `m` stands for the threads before those `m`; the others
still hold what the way up left them, `u`. -/
private theorem down (hm : m ∈ [1, 2, 4, 8, 16]) (s : Down A w m d d')
    (up : ∀ t, t / 32 = w → (t + 1) % (2 * m) = m → H (t + 1 - m) (t + 1) (u t))
    (h : ∀ t, t / 32 = w → if (t + 1) % (2 * m) = 0 then H (32 * w) (t + 1 - 2 * m) (d t) else d t = u t) :
    ∀ t, t / 32 = w → if (t + 1) % m = 0 then H (32 * w) (t + 1 - m) (d' t) else d' t = u t := by
  intro t ht
  have step := s t ht
  have here := h t ht
  have facts : (t + 1) % (2 * m) = 0 ∧ (t + 1) % m = 0 ∧ (t - m) / 32 = w ∧ (t - m + 1) % (2 * m) = m ∧
        t + 1 - 2 * m = t - m + 1 - m ∧ t + 1 - m = t - m + 1 ∧ 32 * w ≤ t - m + 1 - m ∧ m ≠ 0 ∨
      (t + 1) % (2 * m) = m ∧ (t + 1) % m = 0 ∧ (t + m) / 32 = w ∧ (t + m + 1) % (2 * m) = 0 ∧ t + m + 1 - 2 * m = t + 1 - m ∧ m ≠ 0 ∨
      (t + 1) % (2 * m) ≠ m ∧ (t + 1) % (2 * m) ≠ 0 ∧ (t + 1) % m ≠ 0 := by
    fin_cases hm <;> omega
  rcases facts with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
  · rw [ite_eq_left h1] at step here
    have mid := h (t - m) h3
    rw [h4, ite_eq_right h8] at mid
    rw [ite_eq_left h2, h6]
    rw [h5] at here
    exact T.shuffled h7 (by omega) (by omega) here (up _ h3 h4) (mid ▸ step)
  · rw [h1, ite_eq_right h6, ite_eq_left rfl] at step
    have last := h (t + m) h3
    rw [ite_eq_left h4, h5] at last
    rw [ite_eq_left h2, step, Nat.mod_eq_of_lt (T.lt last)]
    exact last
  · rw [ite_eq_right h2, ite_eq_right h1] at step
    rw [ite_eq_right h2] at here
    rw [ite_eq_right h3, step, here]

/-- **The exclusive scan of a warp**: up by strides 1 to 16, the last lane's total set to nothing, down by 16 to 1. Lane 31
then stood for the whole warp; at the end each thread stands for the threads of its warp before it. -/
theorem scan {v₀ v₁ v₂ v₃ v₄ v₅ d₅ d₄ d₃ d₂ d₁ d₀ : Nat → Nat} {z : Nat} (none : H (32 * w) (32 * w) z)
    (h : ∀ t, t / 32 = w → H t (t + 1) (v₀ t))
    (u₁ : Up A w 1 v₀ v₁) (u₂ : Up A w 2 v₁ v₂) (u₃ : Up A w 4 v₂ v₃) (u₄ : Up A w 8 v₃ v₄) (u₅ : Up A w 16 v₄ v₅)
    (top : ∀ t, t / 32 = w → d₅ t = if t % 32 = 31 then z else v₅ t)
    (s₅ : Down A w 16 d₅ d₄) (s₄ : Down A w 8 d₄ d₃) (s₃ : Down A w 4 d₃ d₂) (s₂ : Down A w 2 d₂ d₁) (s₁ : Down A w 1 d₁ d₀) :
    H (32 * w) (32 * (w + 1)) (v₅ (32 * w + 31)) ∧ ∀ t, t / 32 = w → H (32 * w) t (d₀ t) := by
  have all := T.up (by simp) u₅ (T.up (by simp) u₄ (T.up (by simp) u₃ (T.up (by simp) u₂ (T.up (by simp) u₁ (by
    intro k hk le t ht _ _
    have : k = 1 := by simp at hk; omega
    subst this; exact h t ht)))))
  have mid : ∀ m ∈ [1, 2, 4, 8, 16], ∀ t, t / 32 = w → (t + 1) % (2 * m) = m → H (t + 1 - m) (t + 1) (v₅ t) := by
    intro m hm t ht top
    fin_cases hm <;> exact all _ (by simp) (by omega) t ht (by omega) (.inr (by omega))
  constructor
  · have := all 32 (by simp) (by omega) (32 * w + 31) (by omega) (by omega) (.inl rfl)
    rw [show 32 * w + 31 + 1 - 32 = 32 * w by omega] at this
    exact this
  have low := T.down (by simp) s₁ (mid 1 (by simp)) (T.down (by simp) s₂ (mid 2 (by simp)) (T.down (by simp) s₃ (mid 4 (by simp))
    (T.down (by simp) s₄ (mid 8 (by simp)) (T.down (by simp) s₅ (mid 16 (by simp)) (fun t ht => by
      have := top t ht
      split
      · rw [ite_eq_left (by omega)] at this
        rw [this, show t + 1 - 2 * 16 = 32 * w by omega]; exact none
      · rwa [ite_eq_right (by omega)] at this)))))
  intro t ht
  have := low t ht
  rwa [ite_eq_left (by omega)] at this

end Tree
end Lachesis.Samp
