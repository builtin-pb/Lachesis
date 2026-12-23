import Proofs.Snapshot.Sampling.Trees.Share

/-!
# The token a chunk's scan picks

A token is *flagged* if its running sum passes the target and it is a candidate; the ids that reach the shared minimum are those where
the flag differs from the token before, the first of which is the first flagged one (`first`). Where none is, the last candidate read is
taken (`Last`). Together they are the target's draw (`scanned`).
-/

namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

variable {P : Nat → Nat} {x n u i t : Nat}

/-! ## Running sums -/

/-- One token, its probability or zero. -/
theorem Part.one {j : Nat} (hx : Pos x) (hj : P j < 2 ^ 32) : Part P x j (j + 1) (if Less x (P j) then P j else 0) := by
  simpa [Part] using Weigh.one hx hj

theorem Part.plus {a b c v w z : Nat} (h : Part P x a b v) (h' : Part P x b c w) (s : Plus v w z) (ab : a ≤ b) (bc : b ≤ c)
    (at_ : 4096 ∣ b ∨ c ≤ 4 * (a / 4) + 4 ∨ 128 ∣ b ∧ c ≤ 4096 * (a / 4096) + 4096 ∨ 4 ∣ b ∧ c ≤ 128 * (a / 128) + 128) :
    Part P x a c z := by
  have := (weighs (k := 0)).union (split_at at_) h h' s
  rwa [Finset.Ico_union_Ico_eq_Ico ab bc] at this

/-- **A thread's four tokens**, added in pairs. -/
theorem Part.four {b r₀ r₁ r₂ r₃ s s' z : Nat} (hb : b % 4 = 0) (h₀ : Part P x b (b + 1) r₀) (h₁ : Part P x (b + 1) (b + 2) r₁)
    (h₂ : Part P x (b + 2) (b + 3) r₂) (h₃ : Part P x (b + 3) (b + 4) r₃) (a : Plus r₀ r₁ s) (a' : Plus r₂ r₃ s')
    (a'' : Plus s s' z) : Part P x b (b + 4) z :=
  (h₀.plus h₁ a (by omega) (by omega) (by omega)).plus (h₂.plus h₃ a' (by omega) (by omega) (by omega)) a'' (by omega) (by omega) (by omega)

/-- A thread's four tokens are its share of the chunk. -/
theorem share_one (ht : t < 1024) : share (chunk i) t (t + 1) = Finset.Ico (4096 * i + 4 * t) (4096 * i + 4 * t + 4) := by
  rw [share_chunk (by omega)]; rfl

/-- **The sum of the rows up to a chunk**, the carry and the chunk's. -/
theorem carried {c v z : Nat} (carry : Part P x 0 (4096 * i) c) (h : Weigh P x (share (chunk i) 0 1024) v) (s : Plus c v z) :
    Part P x 0 (4096 * (i + 1)) z := by
  rw [share_all] at h; exact carry.plus h s (by omega) (by omega) (.inl (by omega))

/-! ## Flags -/

theorem and_flag {a b : Bool} {p q r : Nat} (hp : p = if a then 1 else 0) (hq : q = if b then 1 else 0) (h : r = (p &&& q) % 2) :
    r = if a && b then 1 else 0 := by subst hp hq h; cases a <;> cases b <;> rfl

theorem xor_flag {a b : Bool} {p q r : Nat} (hp : p = if a then 1 else 0) (hq : q = if b then 1 else 0) (h : r = (p ^^^ q) % 2) :
    r = if a ^^ b then 1 else 0 := by subst hp hq h; cases a <;> cases b <;> rfl

theorem less_zero (hx : Pos x) : Less x 0 = false := by
  rw [← Bool.not_eq_true, less_iff hx .zero]; omega

/-- A token above a threshold is in the row. -/
theorem lt_of_less {j : Nat} (hx : Pos x) (h : Less x (row P n j) = true) : j < n := by
  by_contra hj; rw [row, ite_eq_right hj, less_zero hx] at h; cases h

/-- Whether a token is a candidate, as the kernel decides it: above the threshold and in the row. -/
theorem candidate {j q p l r : Nat} (hx : Pos x) (hq : q = row P n j) (hp : p = if Less x q then 1 else 0)
    (hl : l = if j < n then 1 else 0) (h : r = (p &&& l) % 2) : r = if Less x (row P n j) then 1 else 0 := by
  have := and_flag (b := decide (j < n)) (hq ▸ hp) (by simpa using hl) h
  rw [this]
  cases hj : Less x (row P n j)
  · rfl
  · simp [lt_of_less hx hj]

/-- Whether the flag of token `j` of chunk `i` differs from the token's before it, none before the chunk's first. -/
def Turns (f : Nat → Bool) (i j : Nat) : Bool := f j ^^ (decide (4096 * i < j) && f (j - 1))

theorem turns_next {f : Nat → Bool} {j : Nat} (h : 4096 * i ≤ j) : Turns f i (j + 1) = (f (j + 1) ^^ f j) := by
  simp [Turns, show 4096 * i < j + 1 by omega]

theorem turns_first {f : Nat → Bool} : Turns f i (4096 * i) = f (4096 * i) := by simp [Turns]

/-- `v` is the first token of chunk `i` flagged by `f`, or `n` if there is none. -/
def First (f : Nat → Bool) (i n v : Nat) : Prop := v = n ∧ (∀ j ∈ chunk i, f j = false) ∨
  (v ∈ chunk i ∧ f v = true) ∧ ∀ j ∈ chunk i, j < v → f j = false

/-- **The least of `n` and the ids where the flag turns** is the first flagged token, or `n`, where 32-bit signed numbers
hold every id. In any case it is `n` or a flagged token. -/
theorem first {f : Nat → Bool} {v : Nat} (hn : n < 2 ^ 32) (hi : 4096 * i < n) (inside : ∀ j, f j = true → j < n)
    (below : toInt 32 v ≤ toInt 32 n) (least : ∀ j ∈ chunk i, Turns f i j = true → toInt 32 v ≤ toInt 32 j)
    (one : v = n ∨ v ∈ chunk i ∧ Turns f i v = true) :
    (n < 2 ^ 31 → First f i n v) ∧ (v = n ∨ v ∈ chunk i ∧ f v = true) := by
  -- after none flagged, the flag turns where it is on
  have turns : ∀ j ∈ chunk i, (∀ k ∈ chunk i, k < j → f k = false) → Turns f i j = f j := fun j hj before => by
    simp only [Finset.mem_Ico] at hj before
    by_cases h : 4096 * i < j
    · simp [Turns, before (j - 1) (by omega) (by omega)]
    · simp [Turns, h]
  by_cases any : ∃ j, j ∈ chunk i ∧ f j = true
  · classical
    obtain ⟨hj, fj⟩ := Nat.find_spec any
    have before : ∀ k ∈ chunk i, k < Nat.find any → f k = false := fun k hk lt => by
      simpa [hk] using Nat.find_min any lt
    generalize Nat.find any = j at hj fj before
    have after : ∀ k ∈ chunk i, Turns f i k = true → j ≤ k := fun k hk h => by
      by_contra lt
      rw [turns k hk fun l hl _ => before l hl (by omega), before k hk (by omega)] at h; cases h
    have le := least j hj (by rw [turns j hj before, fj])
    have lt := inside j fj
    have : v = j ∨ v = n ∧ 2 ^ 31 ≤ n := by
      rcases one with rfl | ⟨hv, h⟩
      · unfold toInt at le; omega
      · have := after v hv h
        simp only [Finset.mem_Ico] at hv hj
        unfold toInt at le below; omega
    rcases this with rfl | ⟨rfl, h⟩
    · exact ⟨fun _ => .inr ⟨⟨hj, fj⟩, before⟩, .inr ⟨hj, fj⟩⟩
    · exact ⟨by omega, .inl rfl⟩
  · have no : ∀ j ∈ chunk i, f j = false := fun j hj => by simpa using fun h => any ⟨j, hj, h⟩
    have : v = n := one.resolve_right fun ⟨hv, h⟩ => by
      rw [turns v hv fun k hk _ => no k hk, no v hv] at h; cases h
    exact ⟨fun _ => .inl ⟨this, no⟩, .inl this⟩

/-! ## The last candidate -/

/-- **A thread's last candidate** after its four tokens of chunk `i`, `p₀` to `p₃` saying which are candidates. -/
theorem Last.four {v₀ v₁ v₂ v₃ v₄ p₀ p₁ p₂ p₃ : Nat} (ht : t < 1024) (hi : 4096 * (i + 1) ≤ 2 ^ 32)
    (h : Last P x (share (Finset.range (4096 * i)) t (t + 1)) v₀)
    (h₀ : p₀ = if Less x (P (4096 * i + 4 * t)) then 1 else 0) (h₁ : p₁ = if Less x (P (4096 * i + 4 * t + 1)) then 1 else 0)
    (h₂ : p₂ = if Less x (P (4096 * i + 4 * t + 2)) then 1 else 0) (h₃ : p₃ = if Less x (P (4096 * i + 4 * t + 3)) then 1 else 0)
    (s₀ : v₁ = if p₀ = 0 then v₀ else 4096 * i + 4 * t) (s₁ : v₂ = if p₁ = 0 then v₁ else 4096 * i + 4 * t + 1)
    (s₂ : v₃ = if p₂ = 0 then v₂ else 4096 * i + 4 * t + 2) (s₃ : v₄ = if p₃ = 0 then v₃ else 4096 * i + 4 * t + 3) :
    Last P x (share (Finset.range (4096 * (i + 1))) t (t + 1)) v₄ := by
  have pick : ∀ {j p v v' : Nat}, p = (if Less x (P j) then 1 else 0) → v' = (if p = 0 then v else j) →
      v' = if Less x (P j) then j else v := by
    intro j p v v' hp hv; subst hp hv; cases Less x (P j) <;> rfl
  rw [share_next ht, pick h₃ s₃, pick h₂ s₂, pick h₁ s₁, pick h₀ s₀]
  refine (((h.next ?_ ?_).next ?_ ?_).next ?_ ?_).next ?_ ?_ <;>
    first | omega | (simp only [share, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega)

/-- **The warp's last candidate**, by the reduction's signed maximum over its lanes from the least signed number. -/
theorem Last.redux {D : Finset Nat} {w v : Nat} {f : Nat → Nat} (h : ∀ k < 32, Last P x (share D (32 * w + k) (32 * w + k + 1)) (f k))
    (hv : v = (List.range 32).foldl (fun s k => if toInt 32 s < toInt 32 (f k % 2 ^ 32) then f k % 2 ^ 32 else s % 2 ^ 32) (2 ^ 31)) :
    Last P x (share D (32 * w) (32 * (w + 1))) v := by
  subst hv
  refine (lasts.tree D).fold (g := fun s y => if toInt 32 s < toInt 32 (y % 2 ^ 32) then y % 2 ^ 32 else s % 2 ^ 32) 31
    (by omega) (fun k hk => h k (by omega)) ?_ fun v w => ?_
  · have := (h 0 (by omega)).1
    unfold toInt; split_ifs <;> omega
  · unfold Smax; congr 1; simp [toInt]

/-! ## The draw -/

private theorem sum_exists : ∀ xs : List Nat, ∃ v, FloatSum xs v
  | [] => ⟨0, .none⟩
  | x :: xs => by
    obtain ⟨v, h⟩ := sum_exists xs
    obtain ⟨z, hz⟩ := AluOp.exists_gives_f32 .add .rn true false [x, v]
    exact ⟨z, .add (.one x) h ⟨true, hz⟩ (.refl _)⟩

/-- The candidates before `e` are the row's. -/
theorem above_row (hx : Pos x) (e : Nat) : above P x (min n e) = above (row P n) x e := by
  unfold above
  have inside : ∀ m ≤ n, (List.range m).filter (fun j => Less x (P j)) = (List.range m).filter fun j => Less x (row P n j) := fun m hm =>
    List.filter_congr fun j hj => by rw [row, ite_eq_left (by have := List.mem_range.mp hj; omega)]
  rcases Nat.le_total e n with h | h
  · rw [Nat.min_eq_right h, inside e h]
  · rw [Nat.min_eq_left h, inside n le_rfl]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.range_add, List.filter_append, List.self_eq_append_right, List.filter_eq_nil_iff]
    intro j hj h
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hj
    have := lt_of_less hx h; omega

/-- A sum of the row's candidates is one of the probabilities themselves. -/
theorem sum_row {e v k : Nat} (hx : Pos x) (h : WeighBy (row P n) x k (Finset.range e) v) : FloatSum ((above P x (min n e)).map P) v := by
  have : FloatSum _ v := h.above
  rw [above_row hx]
  rwa [List.map_congr_left fun j hj => ?_] at this
  have := lt_of_less hx (List.mem_filter.mp hj).2
  simp [row, this]

/-- **The weight above `x`** of the whole row, whose last chunk may reach past it. -/
theorem weight_row {e v : Nat} (hx : Pos x) (he : n ≤ e) (h : Weigh (row P n) x (Finset.range e) v) : Weight P n x v := by
  have := sum_row hx h
  rwa [Nat.min_eq_left he] at this

/-- **The number above `x`** in the whole row. -/
theorem count_row {e v : Nat} (hx : Pos x) (he : n ≤ e) (hn : n < 2 ^ 32) (h : Tally (row P n) x (Finset.range e) v) :
    v = (above P x n).length := by
  have same : (over (row P n) x (Finset.range e)).card = (above P x n).length := by
    rw [← above_card, ← above_row hx, Nat.min_eq_left he]
  have le : (above P x n).length ≤ n := (List.length_filter_le ..).trans_eq List.length_range
  rw [h, same, Nat.mod_eq_of_lt (by omega)]

private theorem Last.getLast {e v : Nat} (small : ∀ j ∈ over P x (Finset.range e), j < 2 ^ 31) (h : Last P x (Finset.range e) v) :
    (above P x e).getLast? = if v = 2 ^ 32 - 1 then none else some v := by
  have mem : ∀ j, j ∈ above P x e ↔ j ∈ over P x (Finset.range e) := fun j => by simp [above, over]
  have sorted : (above P x e).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have big := h.2.2 small
  cases hl : (above P x e).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl
    have := h.2.1.resolve_right fun h => by simpa [hl] using (mem v).mpr h
    simp [this]
  | some b =>
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hl
    have hb := big b ((mem b).mp (by simp [hl]))
    have hv := (mem v).mpr (h.2.1.resolve_left (by omega))
    rw [hl] at hv sorted
    have : v ≤ b := by
      rcases List.mem_append.mp hv with hv | hv
      · exact ((List.pairwise_append.mp sorted).2.2 v hv b (by simp)).le
      · exact (List.mem_singleton.mp hv).le
    rw [ite_eq_right (by omega), show b = v by omega]

/-- An empty row has no token to draw. -/
theorem scanned_nothing : Scanned P 0 x u none :=
  ⟨fun _ => 0, fun j => (sum_exists ((above P x (j + 1)).map P)).choose, 0, by simpa [above] using FloatSum.none,
    fun j => (sum_exists _).choose_spec, .inl rfl, by simp, .inr (by omega), by simp [above]⟩

/-- **The token drawn.** The chunks before `c` left the running sum at most `u`; `z` is the sum after chunk `c`, which
passes `u` or ends the row. If it passes, `a` is the first token of chunk `c` that is a candidate and at which the running
sum `up` passes, or `n`; else `a = n`. If `a = n`, `b` is the last candidate read, or `2 ^ 32 - 1`. -/
theorem scanned {c z a b : Nat} (hx : Pos x) (hn : n < 2 ^ 31) (hc : c = 0 ∨ 4096 * c < n)
    (past : ∀ i < c, ∃ v, Part (row P n) x 0 (4096 * (i + 1)) v ∧ Less u v = false)
    (now : Part (row P n) x 0 (4096 * (c + 1)) z) (stop : Less u z = true ∨ n ≤ 4096 * (c + 1))
    (ha : Less u z = false ∧ a = n ∨ Less u z = true ∧ ∃ up : Nat → Nat, (∀ j ∈ chunk c, Run (row P n) x (j + 1) (up j)) ∧
      First (fun j => Less u (up j) && Less x (row P n j)) c n a)
    (hb : a = n → Last (row P n) x (Finset.range (4096 * (c + 1))) b) :
    Scanned P n x u (if a = n then if b = 2 ^ 32 - 1 then none else some b else some a) := by
  have totals : ∀ i, ∃ v, FloatSum ((above P x (min n (4096 * (i + 1)))).map P) v ∧ (i < c → ¬Less u v = true) ∧ (i = c → v = z) := by
    intro i
    rcases lt_trichotomy i c with h | rfl | h
    · obtain ⟨v, hv, le⟩ := past i h
      exact ⟨v, sum_row hx (by rwa [Finset.range_eq_Ico]), fun _ => by simp [le], by omega⟩
    · exact ⟨z, sum_row hx (by rwa [Finset.range_eq_Ico]), by omega, fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := sum_exists ((above P x (min n (4096 * (i + 1)))).map P)
      exact ⟨v, hv, by omega, by omega⟩
  choose total sums low same using totals
  have same := same c rfl
  have last : a = n → (above P x (min n (4096 * (c + 1)))).getLast? = if b = 2 ^ 32 - 1 then none else some b := fun h => by
    rw [above_row hx]
    exact (hb h).getLast fun j hj => (lt_of_less hx (Finset.mem_filter.mp hj).2).trans hn
  have find : ∀ upTo : Nat → Nat, (above P x (min n (4096 * (c + 1)))).find? (fun j => Less u (total c) && decide (4096 * c ≤ j) && Less u (upTo j)) =
      (List.range (4096 * (c + 1))).find? fun j => Less x (row P n j) && (Less u z && decide (4096 * c ≤ j) && Less u (upTo j)) := fun upTo => by
    rw [above_row hx]; simp only [above, List.find?_filter, same, Bool.decide_and, Bool.decide_eq_true]
  rcases ha with ⟨no, rfl⟩ | ⟨yes, up, ups, ha⟩
  · choose upTo runs using fun j => sum_exists ((above P x (j + 1)).map P)
    refine ⟨total, upTo, c, sums, runs, hc, low, same ▸ stop, ?_⟩
    dsimp only
    rw [find, last rfl, List.find?_eq_none.mpr (by simp [no])]
    simp
  · have runs : ∀ j, ∃ v, FloatSum ((above P x (j + 1)).map P) v ∧ (j ∈ chunk c → j < n → v = up j) := fun j => by
      by_cases h : j ∈ chunk c ∧ j < n
      · have := sum_row (e := j + 1) (v := up j) hx (by rw [Finset.range_eq_Ico]; exact ups j h.1)
        rw [Nat.min_eq_right (by omega)] at this
        exact ⟨_, this, fun _ _ => rfl⟩
      · obtain ⟨v, hv⟩ := sum_exists ((above P x (j + 1)).map P)
        exact ⟨v, hv, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose upTo runs same' using runs
    refine ⟨total, upTo, c, sums, runs, hc, low, .inl (same ▸ yes), ?_⟩
    dsimp only
    rw [find]
    have flag : ∀ j < 4096 * (c + 1), (Less x (row P n j) && (Less u z && decide (4096 * c ≤ j) && Less u (upTo j))) =
        (decide (4096 * c ≤ j) && (Less u (up j) && Less x (row P n j))) := fun j hj => by
      by_cases h : 4096 * c ≤ j
      · cases h' : Less x (row P n j)
        · simp
        · simp [yes, h, same' j (Finset.mem_Ico.mpr ⟨h, hj⟩) (lt_of_less hx h')]
      · simp [h]
    have off : ∀ j < 4096 * (c + 1), (j ∈ chunk c → (Less u (up j) && Less x (row P n j)) = false) →
        (Less x (row P n j) && (Less u z && decide (4096 * c ≤ j) && Less u (upTo j))) = false := fun j hj no => by
      rw [flag j hj]
      by_cases h : 4096 * c ≤ j
      · rw [no (Finset.mem_Ico.mpr ⟨h, hj⟩)]; simp
      · simp [h]
    rcases ha with ⟨rfl, no⟩ | ⟨⟨hv, fv⟩, before⟩
    · rw [List.find?_eq_none.mpr fun j hj => by rw [off j (List.mem_range.mp hj) (no j)]; simp, last rfl]; simp
    · have lt : a < n := lt_of_less hx (Bool.and_eq_true_iff.mp fv).2
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hv
      rw [ite_eq_right (by omega), List.find?_range_eq_some.mpr ⟨by rw [flag a h2, decide_eq_true h1]; exact fv, List.mem_range.mpr h2, fun j hj => by
        rw [off j (by omega) fun mem => before j mem hj]; rfl⟩]
      rfl

/-- The token two words say was drawn: `a` unless it is the vocabulary's size, then `b` unless it is -1. -/
def said (n a b : Nat) : Option Nat := if a = n then if b = 2 ^ 32 - 1 then none else some b else some a

/-- **The two words say the token drawn**, a token of the row above the threshold, or none. Chunk `j` was the last read, the running
sum `z` after it past the target or the row at its end; `a` is the chunk's first token to pass, or `n`, and `b` the last candidate. -/
theorem said_of {P : Nat → Nat} {n x q j z a b : Nat} (hx : Pos x) (hj : 4096 * j < n)
    (past : ∀ k < j, ∃ v, Part (row P n) x 0 (4096 * (k + 1)) v ∧ Less q v = false)
    (now : Part (row P n) x 0 (4096 * (j + 1)) z) (stop : Less q z = true ∨ n ≤ 4096 * (j + 1))
    (ha : Less q z = false ∧ a = n ∨ Less q z = true ∧ ∃ up : Nat → Nat, (∀ k ∈ chunk j, Run (row P n) x (k + 1) (up k)) ∧
      let f k := Less q (up k) && Less x (row P n k)
      (n < 2 ^ 31 → First f j n a) ∧ (a = n ∨ a ∈ chunk j ∧ f a = true))
    (hb : a = n → Last (row P n) x (Finset.range (4096 * (j + 1))) b) :
    (n < 2 ^ 31 → Scanned P n x q (said n a b)) ∧ ∀ y, said n a b = some y → y < n ∧ Less x (P y) = true := by
  refine ⟨fun hn => scanned hx hn (.inr hj) past now stop (ha.imp id fun ⟨h, up, ups, f⟩ => ⟨h, up, ups, f.1 hn⟩) hb, fun y hy => ?_⟩
  suffices Less x (row P n y) = true by
    have lt := lt_of_less hx this
    rw [row, ite_eq_left lt] at this
    exact ⟨lt, this⟩
  unfold said at hy
  split_ifs at hy with h1 h2
  · cases hy
    exact (Finset.mem_filter.mp ((hb h1).2.1.resolve_left h2)).2
  · cases hy
    rcases ha with ⟨-, h⟩ | ⟨-, up, -, -, h | ⟨-, h⟩⟩
    · exact absurd h h1
    · exact absurd h h1
    · exact (Bool.and_eq_true_iff.mp h).2

end Lachesis.Samp
