import Proofs.Snapshot.Sampling.Trees.Fixed

/-!
# The scan's sums are functions of the threshold

The scan too adds in one order, whatever the target. The weight of the chunks read is `chunkSum`; the running sum at a token of the next is
`running`: that weight, the threads before the token's own, by an exclusive scan of its warp and one of the warps (`exclusive`), and the
thread's own tokens one by one (`runs`). So the token drawn for a target is one token (`Passed`), and each sum is near the exact one.
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

variable (R : Nat → Nat) (x i : Nat)

/-- What thread `t` adds of chunk `i`: its four tokens, in pairs. -/
noncomputable def own (t : Nat) : Nat :=
  fadd (fadd (adds R x (4096 * i + 4 * t)) (adds R x (4096 * i + 4 * t + 1))) (fadd (adds R x (4096 * i + 4 * t + 2)) (adds R x (4096 * i + 4 * t + 3)))

/-- **The weight of the first `i` chunks**, as the scan adds it. -/
noncomputable def chunkSum : Nat → Nat
  | 0 => 0
  | i + 1 => fadd (chunkSum i) (whole (own R x i))

/-- Thread `t`'s sum of its first `k + 1` tokens of chunk `i`. -/
noncomputable def runs (t : Nat) : Nat → Nat
  | 0 => adds R x (4096 * i + 4 * t)
  | k + 1 => fadd (runs t k) (adds R x (4096 * i + 4 * t + (k + 1)))

/-- A step of a warp's scan up (`Up`), and down (`Down`). -/
noncomputable def up (m : Nat) (v : Nat → Nat) (t : Nat) : Nat := if (t + 1) % (2 * m) = 0 then fadd (v t) (v (t - m)) else v t
noncomputable def down (m : Nat) (v : Nat → Nat) (t : Nat) : Nat :=
  if (t + 1) % (2 * m) = 0 then fadd (v t) (v (t - m)) else if (t + 1) % (2 * m) = m then v (t + m) else v t

/-- After the way up, the last lane of a warp holds its sum. -/
noncomputable def upward (v : Nat → Nat) : Nat → Nat := up 16 (up 8 (up 4 (up 2 (up 1 v))))

/-- After the way down, each lane holds the sum of those before it. -/
noncomputable def exclusive (v : Nat → Nat) : Nat → Nat :=
  down 1 (down 2 (down 4 (down 8 (down 16 fun t => if t % 32 = 31 then 0 else upward v t))))

/-- Thread `t`'s four, and warp `w`'s sum of them, as its scan leaves it. -/
noncomputable def four (t : Nat) : Nat := runs R x i t 3
noncomputable def warpSum (w : Nat) : Nat := upward (four R x i) (32 * w + 31)

/-- The sum of chunk `i` before thread `t`: its warp's threads before it, and the warps before. -/
noncomputable def chunkBefore (t : Nat) : Nat := fadd (exclusive (four R x i) t) (exclusive (warpSum R x i) (t / 32))

/-- **The running sum at token `j`** of chunk `i`, itself included. -/
noncomputable def running (j : Nat) : Nat := fadd (chunkSum R x i) (fadd (chunkBefore R x i (j / 4 % 1024)) (runs R x i (j / 4 % 1024) (j % 4)))

variable {R x i} {f v v' : Nat → Nat} {t w m : Nat}

/-! ## They are positive floats -/

theorem up_pos (h : ∀ t, Pos (v t)) (m t : Nat) : Pos (up m v t) := by unfold up; split <;> [exact fadd_pos ..; exact h t]
theorem down_pos (h : ∀ t, Pos (v t)) (m t : Nat) : Pos (down m v t) := by
  unfold down; split_ifs <;> [exact fadd_pos ..; exact h _; exact h t]
theorem upward_pos (h : ∀ t, Pos (v t)) : ∀ t, Pos (upward v t) := up_pos (up_pos (up_pos (up_pos (up_pos h _) _) _) _) _
theorem top_pos (h : ∀ t, Pos (v t)) (t : Nat) : Pos (if t % 32 = 31 then 0 else upward v t) := by
  split <;> [exact .zero; exact upward_pos h t]
theorem exclusive_pos (h : ∀ t, Pos (v t)) : ∀ t, Pos (exclusive v t) :=
  down_pos (down_pos (down_pos (down_pos (down_pos (top_pos h) _) _) _) _) _
theorem whole_pos : Pos (whole f) := fadd_pos ..
theorem chunkSum_pos : ∀ i, Pos (chunkSum R x i)
  | 0 => .zero
  | _ + 1 => fadd_pos ..

/-! ## The registers hold them -/

theorem Up.eq (hm : m ∈ [1, 2, 4, 8, 16]) (h : Up Plus w m v v') (e : ∀ t, t / 32 = w → v t = f t) (pos : ∀ t, Pos (f t)) :
    ∀ t, t / 32 = w → v' t = up m f t := fun t ht => by
  have := h t ht
  unfold up
  split at this
  · next z =>
    have there : (t - m) / 32 = w := by fin_cases hm <;> omega
    rw [e t ht, e _ there, Nat.mod_eq_of_lt (pos _).lt] at this
    rw [ite_eq_left z]; exact this.eq (pos _) (pos _)
  · next z => rw [ite_eq_right z, this, e t ht]

theorem Down.eq (hm : m ∈ [1, 2, 4, 8, 16]) (h : Down Plus w m v v') (e : ∀ t, t / 32 = w → v t = f t) (pos : ∀ t, Pos (f t)) :
    ∀ t, t / 32 = w → v' t = down m f t := fun t ht => by
  have := h t ht
  unfold down
  split at this
  · next z =>
    have there : (t - m) / 32 = w := by fin_cases hm <;> omega
    rw [e t ht, e _ there, Nat.mod_eq_of_lt (pos _).lt] at this
    rw [ite_eq_left z]; exact this.eq (pos _) (pos _)
  · next z =>
    split at this
    · next y =>
      have there : (t + m) / 32 = w := by fin_cases hm <;> omega
      rw [ite_eq_right z, ite_eq_left y, this, e _ there, Nat.mod_eq_of_lt (pos _).lt]
    · next y => rw [ite_eq_right z, ite_eq_right y, this, e t ht]

/-- **A warp's scan** of `f`: `Tree.scan`'s steps leave `upward f` and `exclusive f`. -/
theorem swept {v₀ v₁ v₂ v₃ v₄ v₅ d₅ d₄ d₃ d₂ d₁ d₀ : Nat → Nat} (pos : ∀ t, Pos (f t)) (h : ∀ t, t / 32 = w → v₀ t = f t)
    (u₁ : Up Plus w 1 v₀ v₁) (u₂ : Up Plus w 2 v₁ v₂) (u₃ : Up Plus w 4 v₂ v₃) (u₄ : Up Plus w 8 v₃ v₄) (u₅ : Up Plus w 16 v₄ v₅)
    (top : ∀ t, t / 32 = w → d₅ t = if t % 32 = 31 then 0 else v₅ t)
    (s₅ : Down Plus w 16 d₅ d₄) (s₄ : Down Plus w 8 d₄ d₃) (s₃ : Down Plus w 4 d₃ d₂) (s₂ : Down Plus w 2 d₂ d₁) (s₁ : Down Plus w 1 d₁ d₀) :
    v₅ (32 * w + 31) = upward f (32 * w + 31) ∧ ∀ t, t / 32 = w → d₀ t = exclusive f t := by
  have p1 := up_pos pos 1
  have p2 := up_pos p1 2
  have p3 := up_pos p2 4
  have p4 := up_pos p3 8
  have e := u₅.eq (by simp) (u₄.eq (by simp) (u₃.eq (by simp) (u₂.eq (by simp) (u₁.eq (by simp) h pos) p1) p2) p3) p4
  have q5 := top_pos pos
  have q4 := down_pos q5 16
  have q3 := down_pos q4 8
  have q2 := down_pos q3 4
  have q1 := down_pos q2 2
  refine ⟨e _ (by omega), s₁.eq (by simp) (s₂.eq (by simp) (s₃.eq (by simp) (s₄.eq (by simp) (s₅.eq (by simp) (fun t ht => ?_) q5) q4) q3) q2) q1⟩
  rw [top t ht]; split <;> [rfl; exact e t ht]

/-- The scan is a warp's own: what it gives stands for the lanes before, if what it is given stands for each. -/
theorem scan_tree {H : Nat → Nat → Nat → Prop} (T : Tree H Plus) (pos : ∀ t, Pos (f t)) (none : H (32 * w) (32 * w) 0)
    (h : ∀ t, t / 32 = w → H t (t + 1) (f t)) :
    H (32 * w) (32 * (w + 1)) (upward f (32 * w + 31)) ∧ ∀ t, t / 32 = w → H (32 * w) t (exclusive f t) := by
  have u : ∀ {v : Nat → Nat} (m : Nat), (∀ t, Pos (v t)) → Up Plus w m v (up m v) := fun m p t _ => by
    unfold up; split <;> [(rw [Nat.mod_eq_of_lt (p _).lt]; exact Plus.fadd (p _) (p _)); rfl]
  have d : ∀ {v : Nat → Nat} (m : Nat), (∀ t, Pos (v t)) → Down Plus w m v (down m v) := fun m p t _ => by
    unfold down; split_ifs <;> [(rw [Nat.mod_eq_of_lt (p _).lt]; exact Plus.fadd (p _) (p _)); exact (Nat.mod_eq_of_lt (p _).lt).symm; rfl]
  have p1 := up_pos pos 1
  have p2 := up_pos p1 2
  have p3 := up_pos p2 4
  have p4 := up_pos p3 8
  have q5 := top_pos pos
  have q4 := down_pos q5 16
  have q3 := down_pos q4 8
  have q2 := down_pos q3 4
  exact T.scan none h (u 1 pos) (u 2 p1) (u 4 p2) (u 8 p3) (u 16 p4) (fun _ _ => rfl) (d 16 q5) (d 8 q4) (d 4 q3) (d 2 q2) (d 1 (down_pos q2 2))

section
variable (floats : ∀ j, R j < 2 ^ 32) (hx : Pos x)
include floats hx

theorem runs_pos (i t : Nat) : ∀ k, Pos (runs R x i t k)
  | 0 => adds_pos floats hx _
  | _ + 1 => fadd_pos ..

theorem four_pos (i t : Nat) : Pos (four R x i t) := runs_pos floats hx i t 3
theorem warpSum_pos (i w : Nat) : Pos (warpSum R x i w) := upward_pos (four_pos floats hx i) _

/-- **A thread's running sums** from its registers, the first from a literal zero. -/
theorem runs_eq {r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ : Nat} (h₀ : r₀ = adds R x (4096 * i + 4 * t)) (h₁ : r₁ = adds R x (4096 * i + 4 * t + 1))
    (h₂ : r₂ = adds R x (4096 * i + 4 * t + 2)) (h₃ : r₃ = adds R x (4096 * i + 4 * t + 3)) (a₀ : Plus r₀ 0 s₀) (a₁ : Plus s₀ r₁ s₁)
    (a₂ : Plus s₁ r₂ s₂) (a₃ : Plus s₂ r₃ s₃) :
    s₀ = runs R x i t 0 ∧ s₁ = runs R x i t 1 ∧ s₂ = runs R x i t 2 ∧ s₃ = runs R x i t 3 := by
  have a := adds_pos floats hx
  have p := runs_pos floats hx i t
  subst h₀ h₁ h₂ h₃
  have e₀ := (a₀.eq (a _) .zero).trans (fadd_zero (a _))
  have e₁ := (e₀ ▸ a₁).eq (a _) (a _)
  have e₂ := (e₁ ▸ a₂).eq (p 1) (a _)
  exact ⟨e₀, e₁, e₂, (e₂ ▸ a₃).eq (p 2) (a _)⟩

theorem own_eq {i r₀ r₁ r₂ r₃ s s' z : Nat} (h₀ : r₀ = adds R x (4096 * i + 4 * t)) (h₁ : r₁ = adds R x (4096 * i + 4 * t + 1))
    (h₂ : r₂ = adds R x (4096 * i + 4 * t + 2)) (h₃ : r₃ = adds R x (4096 * i + 4 * t + 3)) (a : Plus r₀ r₁ s) (a' : Plus r₂ r₃ s')
    (a'' : Plus s s' z) : z = own R x i t := by
  have p := adds_pos floats hx
  subst h₀ h₁ h₂ h₃
  exact ((a.eq (p _) (p _)) ▸ (a'.eq (p _) (p _)) ▸ a'').eq (fadd_pos ..) (fadd_pos ..)

/-- **A running sum** from its registers: the lanes before, the warps before, the thread's own, and the chunks before. -/
theorem running_eq {i k c v w m r y z : Nat} (ht : t < 1024) (hk : k < 4) (hc : c = chunkSum R x i) (hv : v = exclusive (four R x i) t)
    (hw : w = exclusive (warpSum R x i) (t / 32)) (hr : r = runs R x i t k)
    (s₁ : Plus v w m) (s₂ : Plus m r y) (s₃ : Plus c y z) : z = running R x i (4096 * i + 4 * t + k) := by
  subst hc hv hw hr
  have e₁ := s₁.eq (exclusive_pos (four_pos floats hx i) _) (exclusive_pos (warpSum_pos floats hx i) _)
  have e₂ := (e₁ ▸ s₂).eq (fadd_pos ..) (runs_pos floats hx ..)
  rw [running, show (4096 * i + 4 * t + k) / 4 % 1024 = t by omega, show (4096 * i + 4 * t + k) % 4 = k by omega]
  exact (e₂ ▸ s₃).eq (chunkSum_pos i) (fadd_pos ..)

/-! ## They are near the exact sums -/

theorem one_part (j : Nat) : Part R x j (j + 1) (adds R x j) := Part.one hx (floats j)

theorem own_pos (i t : Nat) : Pos (own R x i t) := fadd_pos ..

theorem own_part (i t : Nat) : Part R x (4096 * i + 4 * t) (4096 * i + 4 * t + 4) (own R x i t) := by
  have a := adds_pos floats hx
  have one := one_part floats hx
  exact Part.four (by omega) (one _) (one _) (one _) (one _) (Plus.fadd (a _) (a _)) (Plus.fadd (a _) (a _)) (Plus.fadd (fadd_pos ..) (fadd_pos ..))

theorem runs_part (i t : Nat) {k : Nat} (hk : k < 4) : Part R x (4096 * i + 4 * t) (4096 * i + 4 * t + (k + 1)) (runs R x i t k) := by
  induction k with
  | zero => exact one_part floats hx _
  | succ k ih =>
    exact (ih (by omega)).plus (one_part floats hx _) (Plus.fadd (runs_pos floats hx ..) (adds_pos floats hx _)) (by omega) (by omega) (by omega)

/-- **The weight of the first chunks.** -/
theorem chunkSum_part : ∀ i, Part R x 0 (4096 * i) (chunkSum R x i)
  | 0 => .none
  | i + 1 => by
    refine carried (chunkSum_part i) ?_ (Plus.fadd (chunkSum_pos i) whole_pos)
    rw [share_all]
    exact whole_weigh (own_pos floats hx i) fun t ht => by rw [share_one ht]; exact own_part floats hx i t

/-- What lies in a chunk before a thread. -/
theorem before_weigh (i : Nat) (ht : t < 1024) : Weigh R x (share (chunk i) (32 * (t / 32)) t) (exclusive (four R x i) t) ∧
    Weigh R x (share (chunk i) (32 * 0) (32 * (t / 32))) (exclusive (warpSum R x i) (t / 32)) := by
  have T := (weighs (P := R) (x := x) (k := 0)).tree (chunk i)
  have none_ : ∀ a, Weigh R x (share (chunk i) a a) 0 := fun a => by
    rw [show share (chunk i) a a = ∅ from Finset.filter_eq_empty_iff.mpr fun j _ => by omega]; exact Weigh.empty
  have lanes := fun w (hw : w < 32) => scan_tree (w := w) T (four_pos floats hx i) (none_ _) fun t ht => by
    rw [share_one (by omega)]; exact runs_part floats hx i t (by omega)
  exact ⟨(lanes (t / 32) (by omega)).2 t rfl,
    (scan_tree (w := 0) T.warps (warpSum_pos floats hx i) (none_ _) fun w hw => (lanes w (by omega)).1).2 (t / 32) (by omega)⟩

/-- What lies in chunk `i` up to token `j`, before the chunks before are added. -/
theorem chunk_run {j : Nat} (hj : j ∈ chunk i) :
    WeighBy R x 1 (Finset.Ico (4096 * i) (j + 1)) (fadd (chunkBefore R x i (j / 4 % 1024)) (runs R x i (j / 4 % 1024) (j % 4))) := by
  have hj := Finset.mem_Ico.mp hj
  obtain ⟨lanes, warps⟩ := before_weigh floats hx i (show j / 4 % 1024 < 1024 by omega)
  have mine := runs_part floats hx i (j / 4 % 1024) (show j % 4 < 4 by omega)
  rw [show 4096 * i + 4 * (j / 4 % 1024) + (j % 4 + 1) = j + 1 by omega] at mine
  rw [share_chunk (by omega)] at lanes warps
  have b : Part R x (4096 * i + 4 * (32 * 0)) (4096 * i + 4 * (j / 4 % 1024)) (chunkBefore R x i (j / 4 % 1024)) :=
    Part.plus warps lanes ((weighs (P := R) (x := x) (k := 0)).comm (Plus.fadd (exclusive_pos (four_pos floats hx i) _) (exclusive_pos (warpSum_pos floats hx i) _)))
      (by omega) (by omega) (.inr (.inr (.inl (by omega))))
  have := WeighBy.add_any b mine (Finset.Ico_disjoint_Ico_consecutive ..) ((fadd_iff (fadd_pos ..) (runs_pos floats hx ..) true).mpr rfl)
  rwa [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)] at this

/-- **The running sum at a token.** -/
theorem running_run {j : Nat} (hj : j ∈ chunk i) : Run R x (j + 1) (running R x i j) := by
  have h := Finset.mem_Ico.mp hj
  have := (weighs (P := R) (x := x) (k := 1) (by omega)).union (split_at (.inl (by omega))) ((chunkSum_part floats hx i).more (by omega)) (chunk_run floats hx hj)
    (Plus.fadd (chunkSum_pos i) (fadd_pos ..))
  rwa [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)] at this

end

/-! ## The token drawn -/

/-- **The scan's outcome**: chunk `j` is the first after which the weight passes `u`, or the row's last; `a` is its first candidate at which
the running sum passes, or `n`; `b` the last candidate read; `s` is `a`, or if there is none `b`; and none of an empty row. -/
def Passed (P : Nat → Nat) (n low u : Nat) (s : Option Nat) : Prop := n = 0 ∧ s = none ∨ ∃ j a b, 4096 * j < n ∧
  (∀ i < j, Less u (chunkSum (row P n) low (i + 1)) = false) ∧ (Less u (chunkSum (row P n) low (j + 1)) = true ∨ n ≤ 4096 * (j + 1)) ∧
  (Less u (chunkSum (row P n) low (j + 1)) = false ∧ a = n ∨ Less u (chunkSum (row P n) low (j + 1)) = true ∧
    First (fun i => Less u (running (row P n) low j i) && Less low (row P n i)) j n a) ∧
  (a = n → Last (row P n) low (Finset.range (4096 * (j + 1))) b) ∧ s = said n a b

/-- It in terms of near sums. -/
theorem Passed.sums {P : Nat → Nat} {n u : Nat} {s : Option Nat} (f : ∀ j, row P n j < 2 ^ 32) (hx : Pos x) (h : Passed P n x u s) :
    n = 0 ∧ s = none ∨ ∃ j z a b, 4096 * j < n ∧ (∀ i < j, ∃ v, Part (row P n) x 0 (4096 * (i + 1)) v ∧ Less u v = false) ∧
      Part (row P n) x 0 (4096 * (j + 1)) z ∧ (Less u z = true ∨ n ≤ 4096 * (j + 1)) ∧
      (Less u z = false ∧ a = n ∨ Less u z = true ∧ ∃ up : Nat → Nat, (∀ i ∈ chunk j, Run (row P n) x (i + 1) (up i)) ∧
        First (fun i => Less u (up i) && Less x (row P n i)) j n a) ∧
      (a = n → Last (row P n) x (Finset.range (4096 * (j + 1))) b) ∧ s = said n a b :=
  h.imp_right fun ⟨j, a, b, hj, past, stop, ha, hb, hs⟩ => ⟨j, _, a, b, hj, fun k hk => ⟨_, chunkSum_part f hx _, past k hk⟩, chunkSum_part f hx _, stop,
    ha.imp id fun ⟨h, g⟩ => ⟨h, _, fun k hk => running_run f hx hk, g⟩, hb, hs⟩

/-- It is what the target asks of a draw (`Scanned`), and the token is a candidate. -/
theorem Passed.scanned {P : Nat → Nat} {n u : Nat} {s : Option Nat} (floats : ∀ j, P j < 2 ^ 32) (hx : Pos x) (hn : n < 2 ^ 31)
    (h : Passed P n x u s) : Scanned P n x u s ∧ ∀ y, s = some y → y < n ∧ Less x (P y) = true := by
  rcases h.sums (row_lt fun j _ => floats j) hx with ⟨rfl, rfl⟩ | ⟨j, z, a, b, hj, past, now, stop, ha, hb, rfl⟩
  · exact ⟨scanned_nothing, nofun⟩
  obtain ⟨h1, h2⟩ := said_of hx hj past now stop (ha.imp id fun ⟨h, up, ups, f⟩ => ⟨h, up, ups, fun _ => f, f.imp (·.1) (·.1)⟩) hb
  exact ⟨h1 hn, h2⟩

end Lachesis.Samp
