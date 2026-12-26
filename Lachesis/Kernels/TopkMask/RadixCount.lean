import Kernels.TopkMask.Range
import Kernels.TopkMask.Radix

/-! # From a lane's increments to a bin of the row

Block-local offsets partition the row. Counting by block preserves
every occurrence, regardless of which lane performs the increment. -/

namespace Lachesis.TopkMask.Radix
open Front

private theorem count_partition {n k : Nat} (len : Nat → Nat) (index : Nat → Nat → Nat)
    (bound : ∀ a < k, ∀ i < len a, index a i < n)
    (cover : ∀ x < n, ∃ a < k, ∃ i < len a, index a i = x)
    (inj : ∀ a < k, ∀ b < k, ∀ i < len a, ∀ j < len b, index a i = index b j → a = b ∧ i = j)
    (q : Nat → Bool) :
    ((List.range k).map fun a => ((List.range (len a)).filter fun i => q (index a i)).length).sum =
      ((List.range n).filter q).length := by
  have all : ((List.range k).flatMap fun a => (List.range (len a)).map (index a)).Perm
      (List.range n) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun i => ?_
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro a ha
        apply List.pairwise_map.mpr
        refine List.Pairwise.imp_of_mem (fun {i j} hi hj ne eq => ?_) (List.nodup_range (n := len a))
        have ha' := List.mem_range.mp ha
        exact ne (inj a ha' a ha' i (List.mem_range.mp hi) j (List.mem_range.mp hj) eq).2
      · refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne x hx y hy eq => ?_)
          (List.nodup_range (n := k))
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        exact ne (inj a (List.mem_range.mp ha) b (List.mem_range.mp hb)
          i (List.mem_range.mp hi) j (List.mem_range.mp hj) eq).1
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨a, ha, j, hj, rfl⟩
        exact bound a ha j hj
      · exact cover i
  rw [← (all.filter q).length_eq, List.filter_flatMap, List.length_flatMap]
  simp only [List.filter_map, List.length_map, Function.comp_def]

variable {g : Launched} {state j c : Nat}

theorem count_blocks (h : Call state j g) (q : Nat → Bool) :
    ((List.range 3).map fun c =>
      ((List.range (span g.ℓ c)).filter fun i => q (c * chunk g.ℓ + i)).length).sum =
      ((List.range (vocab g.ℓ)).filter q).length := by
  refine count_partition (span g.ℓ) (fun a i => a * chunk g.ℓ + i)
    (fun _ _ _ hi => Call.column_lt hi) ?_ (fun _ _ _ _ _ hi _ hj => Call.column_inj hi hj) q
  intro x hx
  obtain ⟨ha, hi, eq⟩ := h.column_cover hx
  exact ⟨_, ha, _, hi, eq⟩

variable {x : Nat → Nat} {n d p t m : Nat}

private theorem Prefix.not_lt {size q m' : Nat} (h : Prefix size x n d p m)
    (k : Prefix size x n d q m') : ¬p < q := by
  intro lt
  have sep := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub k.aligned h.aligned)
  have hc : atLeast size x q ≤ atLeast size x (p + 2 ^ (32 - 8 * d)) := by
    unfold atLeast
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    simp only [decide_eq_true_eq]
    intro i _ hi
    omega
  have := h.rank
  have := h.pos
  have := k.enough
  omega

/-- Two blocks reaching the same depth with valid prefixes agree on
both words at K464, even if their local scans happened independently. -/
theorem Prefix.unique {size q m' : Nat} (h : Prefix size x n d p m)
    (k : Prefix size x n d q m') : p = q ∧ m = m' := by
  have eq := Nat.le_antisymm (Nat.le_of_not_gt (k.not_lt h)) (Nat.le_of_not_gt (h.not_lt k))
  subst q
  exact ⟨rfl, Nat.add_left_cancel (h.rank.trans k.rank.symm)⟩

/-- One unit contribution at K496, K514 or K524. -/
def hits (x : Nat → Nat) (d p t i : Nat) : Bool :=
  decide (key (x i) - key (x i) % 2 ^ (32 - 8*d) = p ∧ bits (key (x i)) (24 - 8*d) 8 = t)

private theorem signed_eq {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    toInt 32 a = toInt 32 b ↔ a = b := by
  unfold toInt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split_ifs <;> omega

/-- K488–496 and the two copies in the paired loop. The same predicate
and byte offset determine the unit increment in all three cases. -/
theorem Prefix.contributes {size i : Nat} (h : Prefix size x n d p m) :
    (AluOp.apply (.setp .ne 32 true)
      [AluOp.apply (.and 32) [key (x i), if d = 0 then 0 else
        AluOp.apply (.shl 32) [2^32 - 1, 32 - 8*d]], p] = 0 ∧
      AluOp.apply (.and 32) [AluOp.apply (.shl 32)
        [AluOp.apply (.shr 32 false) [key (x i), 24 - 8*d], 2], 1020] = 4 * t) ↔
      hits x d p t i := by
  rw [masked (key_lt _), bin_offset (key_lt _)]
  have hk := key_lt (x i)
  have hp : p < 2^32 := by
    have := h.limit
    have := Nat.two_pow_pos (32 - 8*d)
    omega
  have bound := (Nat.sub_le _ (key (x i) % 2 ^ (32 - 8*d))).trans_lt hk
  simp [AluOp.apply, Cmp.on, Cmp.test, hits, signed_eq bound hp]

/-- The word read by thread t in its block's histogram at K536. -/
def blockCount (ℓ : KLaunch) (x : Nat → Nat) (d p t c : Nat) : Nat :=
  ((List.range (span ℓ c)).filter fun i => hits x d p t (c * chunk ℓ + i)).length

theorem blockCount_le (h : Call state j g) (hc : c < 3) :
    blockCount g.ℓ x d p t c ≤ 57588 :=
  (List.length_filter_le _ _).trans (List.length_range.le.trans (h.span_bounds hc).2.1)

/-- K537 takes the branch over K539 exactly at a zero bin. -/
theorem blockCount_publishes (h : Call state j g) (hc : c < 3) :
    AluOp.apply (.setp .eq 32 true) [blockCount g.ℓ x d p t c, 0] = 0 ↔
      blockCount g.ℓ x d p t c ≠ 0 := by
  have bound : blockCount g.ℓ x d p t c ≤ 57588 := blockCount_le h hc
  have h' : blockCount g.ℓ x d p t c < 2^32 := bound.trans_lt (by decide)
  simp [AluOp.apply, Cmp.on, Cmp.test, signed_eq h' (by decide : 0 < 2^32)]

theorem Prefix.row_sum (h : Prefix (vocab g.ℓ) x n d p m) (hc : Call state j g)
    (hd : d < 4) (ht : t < 256) :
    ((List.range 3).map (blockCount g.ℓ x d p t)).sum = window (vocab g.ℓ) x d p t 1 := by
  rw [h.histogram hd ht]
  exact count_blocks hc (hits x d p t)

/-- At K537–539 only blocks with a nonzero count contribute. -/
theorem Prefix.positive_sum (h : Prefix (vocab g.ℓ) x n d p m) (hc : Call state j g)
    (hd : d < 4) (ht : t < 256) :
    (((List.range 3).filter fun c => blockCount g.ℓ x d p t c != 0).map
        (blockCount g.ℓ x d p t)).sum = window (vocab g.ℓ) x d p t 1 := by
  rw [← h.row_sum hc hd ht]
  induction List.range 3 with
  | nil => rfl
  | cons c l ih =>
    by_cases hz : blockCount g.ℓ x d p t c = 0 <;> simp [hz, ih]

/-- All eight additions of K584–687 on the shared array s. The first
index counts completed additions, the second is the bin. -/
def Scan (s : Nat → Nat → Nat) : Prop :=
  ∀ a < 8, ∀ t < 256, s (a+1) t =
    if t + 2^a < 256 then AluOp.apply (.add 32) [s a (t + 2^a), s a t] else s a t

/-- Each unrolled stage of K584–687 computes a window twice as wide.
No addition wraps, even in the last stage. -/
theorem scan {size : Nat} (hs : size < 2^32) (s : Nat → Nat → Nat)
    (start : ∀ t < 256, s 0 t = window size x d p t 1)
    (step : Scan s) :
    ∀ a ≤ 8, ∀ t < 256, s a t = window size x d p t (2^a) := by
  intro a ha
  induction a with
  | zero => exact start
  | succ a ih =>
    intro t ht
    rw [step a ha t ht, ih (by omega) t ht, Nat.pow_succ', window_double]
    have lim : window size x d p t (2 * 2^a) < 2^32 := window_le.trans_lt hs
    rw [window_double] at lim
    by_cases h : t + 2^a < 256
    · simp only [ite_eq_left h, ih (by omega) _ h]
      rw [ite_eq_left h] at lim
      exact Nat.mod_eq_of_lt lim
    · simp only [ite_eq_right h, Nat.zero_add]

/-- K700–703. The two failure predicates both have to be clear. -/
def fired (m u v : Nat) : Prop :=
  AluOp.apply (.or 1) [AluOp.apply (.setp .lt 32 false) [u,m],
    AluOp.apply (.setp .le 32 false) [m,v]] = 0

theorem fired_iff {u v : Nat} (hu : u < 2^32) (hv : v < 2^32) (hm : m < 2^32) :
    fired m u v ↔ v < m ∧ m ≤ u := by
  simp only [fired, AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hm, decide_eq_true_eq,
    Int.ofNat_lt, Int.ofNat_le]
  split_ifs <;> norm_num <;> omega

theorem Prefix.m_le {size : Nat} (h : Prefix size x n d p m) : m ≤ size := by
  have h1 : atLeast size x p ≤ size := (List.length_filter_le _ _).trans List.length_range.le
  have h2 := h.rank
  have h3 := h.enough
  omega

/-- K700–703. Exactly the thread selected by Wins reaches the store. -/
theorem Prefix.offer {size : Nat} (h : Prefix size x n d p m) (hs : size < 2^32) (ht : t < 256) :
    fired m (suffix size x d p t) (suffix size x d p (t+1)) ↔ Wins size x d p m t := by
  have lim (u : Nat) : suffix size x d p u < 2^32 := window_le.trans_lt hs
  rw [fired_iff (lim _) (lim _) (h.m_le.trans_lt hs), Wins, and_iff_right ht]

/-- K704. The residual subtraction is exact in the winning thread. -/
theorem Prefix.residual {size : Nat} (h : Prefix size x n d p m) (hs : size < 2^32)
    (win : Wins size x d p m t) :
    AluOp.apply (.sub 32) [m, suffix size x d p (t+1)] = m - suffix size x d p (t+1) := by
  change ofInt 32 ((m : Int) - suffix size x d p (t+1)) = _
  have upper := h.m_le
  have lower := win.2.1
  unfold ofInt
  omega

/-- K696–698 supply zero to the final thread. -/
def right (s : Nat → Nat → Nat) (t : Nat) := if t = 255 then 0 else s 8 (t+1)

/-- The condition under which K705 executes. -/
def store (s : Nat → Nat → Nat) (m t : Nat) : Prop := t < 256 ∧ fired m (s 8 t) (right s t)

/-- What passes from one iteration to the next through the shared pair
at K712. The scan starts from the sum of the blocks' positive increments.
At each step a thread reads its neighbor only when in range. -/
theorem Prefix.pass (h : Prefix (vocab g.ℓ) x n d p m) (hc : Call state j g)
    (hd : d < 4) (s : Nat → Nat → Nat)
    (start : ∀ t < 256, s 0 t = window (vocab g.ℓ) x d p t 1)
    (step : Scan s) :
    (∃! t, store s m t) ∧ ∀ t, store s m t → Prefix (vocab g.ℓ) x n (d+1)
      (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [t, 24-8*d], p])
      (AluOp.apply (.sub 32) [m, right s t]) := by
  have hs : vocab g.ℓ < 2^32 := hc.width.2.2.trans_lt (by decide)
  have last (t : Nat) (ht : t < 256) : s 8 t = suffix (vocab g.ℓ) x d p t :=
    scan hs s start step 8 le_rfl t ht
  have neighbor (t : Nat) (ht : t < 256) : right s t = suffix (vocab g.ℓ) x d p (t+1) := by
    dsimp only [right]
    split
    · exact (suffix_zero (by omega)).symm
    · exact last _ (by omega)
  have test (t : Nat) : store s m t ↔ Wins (vocab g.ℓ) x d p m t := by
    dsimp only [store]
    by_cases ht : t < 256
    · rw [and_iff_right ht, last _ ht, neighbor _ ht, h.offer hs ht]
    · simp [ht, Wins]
  constructor
  · obtain ⟨t, win⟩ := h.winner hd
    exact ⟨t, (test t).mpr win, fun u hu => ((test u).mp hu).unique win⟩
  · intro t ht
    have win := (test t).mp ht
    rw [h.append hd win.1, neighbor _ win.1, h.residual hs win]
    exact h.step hd win

end Lachesis.TopkMask.Radix
