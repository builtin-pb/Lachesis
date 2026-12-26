import Kernels.FA4Causal.Num

/-! # What warps 0 to 7 tell of a tile

For a lane, that is a row of a tile: the words of its notes (`blockNotes`, `endNotes`) and how they come about (`Later`, `Told0`), in the terms of `Reckon`.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

/-- The softmax scale's word. -/
def sc (k : KLaunch) : Nat := (k.arg 9).field 0 4
/-- The row of the tile that a lane of warps 0 to 7 works on. -/
def rw_ (w l : Nat) : Nat := 128 * (w / 4) + rowOf w l

/-! ## The mask in the text's numbers -/

section
variable {k : KLaunch} {d : KDecoded} {q : Call} {L r : Nat}
theorem reachOf_eq (h : Setup k d q) (hL : L < q.nblocks) (hr : r < 256) : reachOf q (q.row0 L + r) = q.reach L := by
  have := tileX_lt h hL
  have e : (q.row0 L + r) / 256 + 1 = q.blocks - q.tileX L := by unfold Call.row0; omega
  unfold reachOf Call.reach; rw [e]
theorem visits_eq (h : Setup k d q) (hL : L < q.nblocks) (hr : r < 256) : visits q (q.row0 L + r) = q.visits_ L := by
  have := tileX_lt h hL
  have e : (q.row0 L + r) / 256 + 1 = q.blocks - q.tileX L := by unfold Call.row0; omega
  unfold visits Call.visits_ Call.reach; rw [e]; omega

theorem reach_le : q.reach L ≤ ((q.keys : Int) + 127) / 128 := min_le_left _ _
theorem max_wd0 {a : Int} {x o : Nat} (hr : x = wd a) (ha : Fits32 a) (e : o = AluOp.apply (.max 32 true) [x, 0]) : o = wd (max a 0) := by rw [e, hr]; exact wd_max ha (b := 0) (by decide)
theorem shl_wd {a : Int} {x o p : Nat} (hr : x = wd a) (hp : p < 32) (e : o = AluOp.apply (.shl 32) [x, p]) : o = wd (a * 2 ^ p) := by rw [e, hr]; exact wd_shl a hp

/-- What the text counts of a block's keys, `z`, is where the mask begins. -/
theorem masked_ (h : Setup k d q) (hL : L < q.nblocks) (hr : r < 256) {j m x : Nat} {z : Int} (hm : m < 128) (hj : j = 0 ∨ (j : Int) ≤ q.reach L - 1)
    (hz : z = min ((q.row0 L + r : Nat) + 1 - q.queries + q.keys - 128 * max (q.reach L - 1 - j) 0) (q.keys - 128 * max (q.reach L - 1 - j) 0) ∨ j ≠ 0 ∧ z = (q.row0 L + r : Nat) + 1 - q.queries + q.keys - 128 * max (q.reach L - 1 - j) 0) :
    masked q (q.row0 L + r) j m x = if (m : Int) < z then x else negInf := by
  have h1 := row0_lt (L := L) h
  have h2 := tileX_lt h hL
  have h3 : q.row0 L + 256 = 256 * (q.blocks - q.tileX L) := by unfold Call.row0; omega
  unfold masked keyOf
  rw [reachOf_eq h hL hr]
  have h0 := h.host.sizes.2.2.2.1
  have h6 : q.reach L = ((q.keys : Int) + 127) / 128 ∨ q.reach L = ((q.keys : Int) - q.queries + 256 * (q.blocks - q.tileX L : Nat) + 127) / 128 := min_choice _ _
  have h4 : q.reach L ≤ ((q.keys : Int) + 127) / 128 := min_le_left _ _
  have h5 : q.reach L ≤ ((q.keys : Int) - q.queries + 256 * (q.blocks - q.tileX L : Nat) + 127) / 128 := min_le_right _ _
  have e : (0 ≤ 128 * (q.reach L - 1 - j) + (m : Int) ∧ 128 * (q.reach L - 1 - j) + (m : Int) < kept q (q.row0 L + r)) ↔ (m : Int) < z := by
    unfold kept
    rcases hz with rfl | ⟨h7, rfl⟩
    · rw [lt_min_iff]; constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
  simp only [e]
/-- In a block that no mask cuts nothing is hidden. -/
theorem masked_none (h : Setup k d q) (hL : L < q.nblocks) (hr : r < 256) {j m x : Nat} (hm : m < 128) (hj : ((j : Int) ≤ q.reach L - 1)) (hw : q.reach L - 1 - j < q.whole_ L) : masked q (q.row0 L + r) j m x = x := by
  have h1 := row0_lt (L := L) h
  have h2 := tileX_lt h hL
  have h3 : q.row0 L + 256 = 256 * (q.blocks - q.tileX L) := by unfold Call.row0; omega
  unfold masked keyOf
  rw [reachOf_eq h hL hr]
  refine ite_eq_left ?_
  unfold Call.whole_ Call.span_ at hw
  unfold kept
  omega
/-- The row's number, as the text puts it together. -/
theorem row_no (h : Setup k d q) {x r0 a b c : Nat} (hx : x < 256) (h0 : r0 = q.row0 L) (e1 : a = AluOp.apply (.and 32) [x, 127]) (e2 : b = AluOp.apply (.or 32) [a, AluOp.apply .selp [128, 0, ind (3 < x / 32)]]) (e3 : c = AluOp.apply (.or 32) [b, r0]) :
    c = q.row0 L + rw_ (x / 32) (x % 32) := by
  have hb : b = rw_ (x / 32) (x % 32) := by
    rw [e2, e1]; clear e1 e2 e3; revert x; unfold rw_ rowOf; decide +kernel
  have hr : rw_ (x / 32) (x % 32) < 256 := by unfold rw_ rowOf; omega
  have h1 := row0_lt (L := L) h
  have h2 := h.host.words.1
  rw [e3, hb, h0]
  change (rw_ (x / 32) (x % 32) ||| q.row0 L) % 2 ^ 32 = _
  have : q.row0 L = 2 ^ 8 * (q.blocks - 1 - q.tileX L) := rfl
  rw [Nat.or_comm, this, ← Nat.two_pow_add_eq_or_of_lt (by omega), ← this]; omega
theorem rw_lt {w l : Nat} (hw : w < 8) (hl : l < 32) : rw_ w l < 256 := by unfold rw_ rowOf; omega
end

/-! ## The words loaded -/

/-- The scores of a block, from the four loads. -/
def pick4 (f1 f2 f3 f4 : Nat → Nat) (X : List Nat) (m : Nat) : Nat := (if m < 32 then f1 (X.getD m 0) else if m < 64 then f2 (X.getD m 0) else if m < 96 then f3 (X.getD m 0) else f4 (X.getD m 0)) % 2 ^ 32
theorem pick4_ {f f1 f2 f3 f4 : Nat → Nat} {X X1 X2 X3 X4 : List Nat} (hX : X = X1 ++ X2 ++ X3 ++ X4) (hl : X1.length = 32 ∧ X2.length = 32 ∧ X3.length = 32 ∧ X4.length = 32)
    (h1 : ∀ r ∈ X1, f r = f1 r) (h2 : ∀ r ∈ X2, f r = f2 r) (h3 : ∀ r ∈ X3, f r = f3 r) (h4 : ∀ r ∈ X4, f r = f4 r) : ∀ m < 128, f (X.getD m 0) % 2 ^ 32 = pick4 f1 f2 f3 f4 X m := fun m hm => by
  obtain ⟨l1, l2, l3, l4⟩ := hl
  have g : ∀ {Y : List Nat} {i : Nat}, i < Y.length → Y.getD i 0 ∈ Y := fun {Y i} hi => by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have e : ∀ {A B : List Nat} {i : Nat}, A.length ≤ i → (A ++ B).getD i 0 = B.getD (i - A.length) 0 := fun {A B i} hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]
  have e' : ∀ {A B : List Nat} {i : Nat}, i < A.length → (A ++ B).getD i 0 = A.getD i 0 := fun {A B i} hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  unfold pick4; congr 1; subst hX
  split
  · exact h1 _ (by rw [e' (by simp; omega), e' (by simp; omega), e' (by omega)]; exact g (by omega))
  split
  · exact h2 _ (by rw [e' (by simp; omega), e' (by simp; omega), e (by omega)]; exact g (by omega))
  split
  · exact h3 _ (by rw [e' (by simp; omega), e (by simp; omega)]; exact g (by simp; omega))
  · exact h4 _ (by rw [e (by simp; omega)]; exact g (by simp; omega))

/-! ## From the lines' expressions to the relations of `Reckon` -/

section
variable {f g : Nat → Nat}
theorem sc_lt (k : KLaunch) : sc k < 2 ^ 32 := Nat.mod_lt _ (by decide)
theorem twice_ {u v : Nat} (h : (AluOp.pack 32).gives [v, v] u = true) (hv : v < 2 ^ 32) : Twice u v := by
  obtain ⟨h1, h2⟩ := pack_parts h; rw [Nat.mod_eq_of_lt hv] at h1 h2; exact ⟨h1, h2⟩
/-- Registers that a later stretch finds as an earlier one left them. -/
theorem carry_ {ks Y : List Nat} {N : Nat} (h : ∀ r ∈ ks, g r = f r) (hY : (List.range N).all (fun m => ks.contains (Y.getD m 0)) = true) : ∀ m < N, g (Y.getD m 0) = f (Y.getD m 0) := fun m hm =>
  h _ (List.contains_iff_mem.1 (List.all_eq_true.1 hY m (List.mem_range.2 hm)))
theorem hidden_ {X Y W x : Nat → Nat} {z : Int} (hM : ∀ m < 128, Has f (maskE (X m) (W (m / 32)) (m % 32)) (f (Y m))) (hW : ∀ w < 4, f (W w) < 2 ^ 32 ∧ ∀ b < 32, (f (W w)).testBit b = decide (((32 * w + b : Nat) : Int) < z))
    (hx : ∀ m < 128, f (X m) % 2 ^ 32 = x m) : ∀ m < 128, f (Y m) % 2 ^ 32 = if (m : Int) < z then x m else negInf := fun m hm => by
  obtain ⟨h1, h2⟩ := hW (m / 32) (by omega)
  rw [mask_ (Nat.mod_lt _ (by decide)) h1 (hM m hm), h2 _ (Nat.mod_lt _ (by decide)), show 32 * (m / 32) + m % 32 = m by omega]
  by_cases h : (m : Int) < z
  · simp only [h, decide_true, ↓reduceIte]; exact hx m hm
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]; rfl
theorem weighs_ {Y P Q y : Nat → Nat} {rs rc s c : Nat} (hs : Twice (f rs) s) (hc : Twice (f rc) c) (hy : ∀ m < 128, f (Y m) % 2 ^ 32 = y m) (h1 : ∀ m < 128, Has f (weighE (pairE (Y (2 * (m / 2))) (Y (2 * (m / 2) + 1))) rs rc (m % 2)) (f (P m)))
    (h2 : ∀ i < 32, Has f (quadE (P (4 * i)) (P (4 * i + 1)) (P (4 * i + 2)) (P (4 * i + 3))) (f (Q i))) : ∀ m < 128, Weighs s c (y m) (f (P m)) (halfOf (cellOf fun i => f (Q i)) m) := fun m hm => by
  obtain ⟨e, h3, h4⟩ := weigh_ (x := y m) (Nat.mod_lt _ (by decide)) hs hc (fun u hu => by
    rw [pair_ hu (Nat.mod_lt _ (by decide)), ← hy m hm]; congr 2
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;> rw [e] <;> simp only [↓reduceIte, Nat.one_ne_zero] <;> congr 1 <;> omega) (h1 m hm)
  exact ⟨e, h3, h4, cells_ h2 m hm⟩
theorem weighsK_ {K P Q y : Nat → Nat} {rs rc s c : Nat} (hs : Twice (f rs) s) (hc : Twice (f rc) c) (hy : ∀ m < 128, bits (f (K (m / 2))) (32 * (m % 2)) 32 = y m) (h1 : ∀ m < 128, Has f (weighE (.var (K (m / 2))) rs rc (m % 2)) (f (P m)))
    (h2 : ∀ i < 32, Has f (quadE (P (4 * i)) (P (4 * i + 1)) (P (4 * i + 2)) (P (4 * i + 3))) (f (Q i))) : ∀ m < 128, Weighs s c (y m) (f (P m)) (halfOf (cellOf fun i => f (Q i)) m) := fun m hm => by
  obtain ⟨e, h3, h4⟩ := weigh_ (x := y m) (Nat.mod_lt _ (by decide)) hs hc (fun u hu => by cases hu; exact hy m hm) (h1 m hm)
  exact ⟨e, h3, h4, cells_ h2 m hm⟩
theorem Weighs.lt {s c x p h : Nat} (hw : Weighs s c x p h) : p < 2 ^ 32 := let ⟨_, _, h, _⟩ := hw; h.1
theorem Adds.congr {a b : Nat} {xs ys : List Nat} (h : Adds a xs b) (e : xs = ys) : Adds a ys b := e ▸ h
theorem Summed.congr {z : Option Nat} {p p' : Nat → Nat} {w : Nat} (h : Summed z p w) (e : ∀ m < 128, p m = p' m) : Summed z p' w := by
  obtain ⟨L, u1, u2, u3, u4, v0, v1, h1, h2⟩ := h
  refine ⟨L, u1, u2, u3, u4, v0, v1, fun i hi => ?_, h2⟩
  have h3 := h1 i hi
  have a : ∀ a, a < 8 → ((List.range 16).map fun k => p (8 * k + a)) = (List.range 16).map fun k => p' (8 * k + a) := fun a ha => List.map_congr_left fun k hk => e _ (by have := List.mem_range.1 hk; omega)
  have b : ∀ a, a < 8 → ((List.range 15).map fun k => p (8 * (k + 1) + a)) = (List.range 15).map fun k => p' (8 * (k + 1) + a) := fun a ha => List.map_congr_left fun k hk => e _ (by have := List.mem_range.1 hk; omega)
  cases z with
  | none =>
    have h4 : Adds (p i) ((List.range 15).map fun k => p (8 * (k + 1) + i)) (L i) := h3
    rw [e i (by omega), b i hi] at h4; exact h4
  | some z =>
    match i with
    | 0 => exact Adds.congr h3 (a 0 (by decide))
    | 1 => exact Adds.congr h3 (a 1 (by decide))
    | i + 2 =>
      have h4 : Adds (p (i + 2)) ((List.range 15).map fun k => p (8 * (k + 1) + (i + 2))) (L (i + 2)) := h3
      rw [e _ (by omega), b _ hi] at h4; exact h4
/-- The sum from its two halves. -/
theorem sum2_ {P : Nat → Nat} {r r0 a b v n : Nat} (hP : ∀ m < 128, f (P m) < 2 ^ 32) (hv : f r = v) (hv' : v < 2 ^ 32) (h0 : f r0 = 0) (h1 : Has f (.part 32 0 (treeE P (some (.a2 (.pack 32) (.var r) (.var r0))))) a) (h2 : Has f (.part 32 1 (treeE P (some (.a2 (.pack 32) (.var r) (.var r0))))) b) (h : G .add [a, b] n) :
    Summed (some v) (fun m => f (P m)) n :=
  sum_ (z := some (.a2 (.pack 32) (.var r) (.var r0))) (zv := some v) hP (fun u hu => by
    obtain ⟨_, _, rfl, rfl, h⟩ := hu
    obtain ⟨h3, h4⟩ := pack_parts h
    rw [h3, h4, hv, h0, Nat.mod_eq_of_lt hv']; exact ⟨rfl, rfl⟩) ⟨a, b, h1, h2, h⟩
end

/-! ## The third kind of block, whose scores come in pairs -/

section
variable {f : Nat → Nat}
theorem Facts.sub {b : Regs} {pc len pc' len' : Nat} (h : Facts b f pc len) (h1 : pc ≤ pc') (h2 : pc' + len' ≤ pc + len) : Facts b f pc' len' := fun p hp => h p (by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hp ⊢; omega)
/-- The pairs' registers, as four stretches left them. -/
def pickK (g1 g2 g3 g4 : Nat → Nat) (K : List Nat) (i : Nat) : Nat := if i < 16 then g1 (K.getD i 0) else if i < 32 then g2 (K.getD i 0) else if i < 48 then g3 (K.getD i 0) else g4 (K.getD i 0)
theorem pickK_ {f1 f2 f3 f4 : Nat → Nat} {K K1 K2 K3 K4 : List Nat} (hK : (List.range 16).all (fun i => K1.contains (K.getD i 0) && K2.contains (K.getD (16 + i) 0) && K3.contains (K.getD (32 + i) 0) && K4.contains (K.getD (48 + i) 0)) = true)
    (h1 : ∀ r ∈ K1, f r = f1 r) (h2 : ∀ r ∈ K2, f r = f2 r) (h3 : ∀ r ∈ K3, f r = f3 r) (h4 : ∀ r ∈ K4, f r = f4 r) : ∀ i < 64, f (K.getD i 0) = pickK f1 f2 f3 f4 K i := fun i hi => by
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, List.contains_iff_mem] at hK
  unfold pickK
  split
  · exact h1 _ (hK i ‹_›).1.1.1
  split
  · have := (hK (i - 16) (by omega)).1.1.2; rw [show 16 + (i - 16) = i by omega] at this; exact h2 _ this
  split
  · have := (hK (i - 32) (by omega)).1.2; rw [show 32 + (i - 32) = i by omega] at this; exact h3 _ this
  · have := (hK (i - 48) (by omega)).2; rw [show 48 + (i - 48) = i by omega] at this; exact h4 _ this
/-- What one stretch packs. -/
theorem packs_ {g : Nat → Nat} {X K X1 : List Nat} {w : Nat} (h : ∀ i < 16, Has f (pairE (X.getD (32 * w + 2 * i) 0) (X.getD (32 * w + 2 * i + 1) 0)) (f (K.getD (16 * w + i) 0))) (hg : ∀ r ∈ X1, f r = g r)
    (hX : (List.range 32).all (fun i => X1.contains (X.getD (32 * w + i) 0)) = true) : ∀ i < 32, bits (f (K.getD (16 * w + i / 2) 0)) (32 * (i % 2)) 32 = g (X.getD (32 * w + i) 0) % 2 ^ 32 := fun i hi => by
  simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem] at hX
  rw [pair_ (h (i / 2) (by omega)) (Nat.mod_lt _ (by decide)), ← hg _ (hX i hi)]
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e] <;> simp only [↓reduceIte, Nat.one_ne_zero] <;> congr 3 <;> omega
theorem pickK_bits {g1 g2 g3 g4 f1 f2 f3 f4 : Nat → Nat} {X K : List Nat} (h1 : ∀ i < 32, bits (g1 (K.getD (16 * 0 + i / 2) 0)) (32 * (i % 2)) 32 = f1 (X.getD (32 * 0 + i) 0) % 2 ^ 32) (h2 : ∀ i < 32, bits (g2 (K.getD (16 * 1 + i / 2) 0)) (32 * (i % 2)) 32 = f2 (X.getD (32 * 1 + i) 0) % 2 ^ 32)
    (h3 : ∀ i < 32, bits (g3 (K.getD (16 * 2 + i / 2) 0)) (32 * (i % 2)) 32 = f3 (X.getD (32 * 2 + i) 0) % 2 ^ 32) (h4 : ∀ i < 32, bits (g4 (K.getD (16 * 3 + i / 2) 0)) (32 * (i % 2)) 32 = f4 (X.getD (32 * 3 + i) 0) % 2 ^ 32) :
    ∀ m < 128, bits (pickK g1 g2 g3 g4 K (m / 2)) (32 * (m % 2)) 32 = pick4 f1 f2 f3 f4 X m := fun m hm => by
  unfold pickK pick4
  by_cases a : m < 32
  · have := h1 m a; rw [show 16 * 0 + m / 2 = m / 2 by omega, show 32 * 0 + m = m by omega] at this
    simpa only [a, show m / 2 < 16 by omega, ↓reduceIte] using this
  by_cases a' : m < 64
  · have := h2 (m - 32) (by omega); rw [show 16 * 1 + (m - 32) / 2 = m / 2 by omega, show 32 * 1 + (m - 32) = m by omega, show (m - 32) % 2 = m % 2 by omega] at this
    simpa only [a, a', show ¬m / 2 < 16 by omega, show m / 2 < 32 by omega, ↓reduceIte] using this
  by_cases a'' : m < 96
  · have := h3 (m - 64) (by omega); rw [show 16 * 2 + (m - 64) / 2 = m / 2 by omega, show 32 * 2 + (m - 64) = m by omega, show (m - 64) % 2 = m % 2 by omega] at this
    simpa only [a, a', a'', show ¬m / 2 < 16 by omega, show ¬m / 2 < 32 by omega, show m / 2 < 48 by omega, ↓reduceIte] using this
  · have := h4 (m - 96) (by omega); rw [show 16 * 3 + (m - 96) / 2 = m / 2 by omega, show 32 * 3 + (m - 96) = m by omega, show (m - 96) % 2 = m % 2 by omega] at this
    simpa only [a, a', a'', show ¬m / 2 < 16 by omega, show ¬m / 2 < 32 by omega, show ¬m / 2 < 48 by omega, ↓reduceIte] using this

theorem Greatest.drop {S : Set Nat} {w : Nat} (h : Greatest (S ∪ {negInf}) w) (h0 : S.Nonempty) : Greatest S w := fun hm => by
  obtain ⟨h1, h2⟩ := h (by rintro x (hx | rfl); exacts [hm x hx, ⟨by decide, .inr rfl⟩])
  refine ⟨?_, fun x hx => h2 x (.inl hx)⟩
  rcases h1 with h1 | h1
  · exact h1
  obtain ⟨s, hs⟩ := h0
  obtain rfl : w = negInf := h1
  rcases (hm s hs).2 with hf | e
  · have := (h2 s (.inl hs) hf).1; cases this
  · have : s = negInf := e
    exact this ▸ hs
/-- The maximum of four loads: 32 numbers each. -/
def quarter (x : Nat → Nat) (w : Nat) : Set Nat := {y | ∃ i < 32, y = x (32 * w + i)}
theorem quarter_ {g : Nat → Nat} {x : Nat → Nat} {X1 : List Nat} {w t : Nat} (h : G (.pick true false 32) (X1.map f) t) (hg : ∀ r ∈ X1, f r = g r) (hl : X1.length = 32) (hx : ∀ i < 32, g (X1.getD i 0) % 2 ^ 32 = x (32 * w + i)) : Greatest (quarter x w) t := by
  have h1 := pick_greatest (G_mod h) (by intro e; have := congrArg List.length e; simp [hl] at this)
  have e : quarter x w = {y | y ∈ (X1.map f).map (· % 2 ^ 32)} := by
    ext y; simp only [quarter, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : X1.getD i 0 ∈ X1 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact ⟨_, ⟨_, this, rfl⟩, by rw [hg _ this, hx i hi]⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
      refine ⟨i, by omega, ?_⟩
      rw [← hx i (by omega), List.getD_eq_getElem _ _ hi, hg _ hr]
  rw [e]; exact h1
theorem four_max {x : Nat → Nat} {t0 t1 t2 t3 u0 u1 u2 u3 M N : Nat} (h0 : Greatest (quarter x 0) t0) (h1 : Greatest (quarter x 1) t1) (h2 : Greatest (quarter x 2) t2) (h3 : Greatest (quarter x 3) t3)
    (e0 : G (.pick true false 2) [t0, negInf] u0) (e1 : G (.pick true false 2) [u0, t1] u1) (e2 : G (.pick true false 2) [u1, t2] u2) (e3 : G (.pick true false 2) [u2, t3] u3) (e4 : G (.pick true false 2) [u3, M] N) : Greatest (insert M (words x)) N := by
  have one : ∀ v, Greatest {v} v := fun v _ => ⟨rfl, by rintro _ rfl; exact .refl _⟩
  have h := Greatest.pair (Greatest.pair (Greatest.pair (Greatest.pair (Greatest.drop (Greatest.pair h0 (one negInf) e0) ⟨_, 0, by decide, rfl⟩) h1 e1) h2 e2) h3 e3) (one M) e4
  have e : insert M (words x) = quarter x 0 ∪ quarter x 1 ∪ quarter x 2 ∪ quarter x 3 ∪ {M} := by
    ext y; simp only [quarter, words, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact .inr rfl
      · left
        rcases (show m / 32 = 0 ∨ m / 32 = 1 ∨ m / 32 = 2 ∨ m / 32 = 3 by omega) with e | e | e | e
        · exact .inl (.inl (.inl ⟨m % 32, by omega, by congr 1; omega⟩))
        · exact .inl (.inl (.inr ⟨m % 32, by omega, by congr 1; omega⟩))
        · exact .inl (.inr ⟨m % 32, by omega, by congr 1; omega⟩)
        · exact .inr ⟨m % 32, by omega, by congr 1; omega⟩
    · rintro ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl)
      · exact .inr ⟨_, by omega, rfl⟩
      · exact .inr ⟨_, by omega, rfl⟩
      · exact .inr ⟨_, by omega, rfl⟩
      · exact .inr ⟨_, by omega, rfl⟩
      · exact .inl rfl
  rw [e]; exact h
theorem twice_sc (k : KLaunch) : Twice (AluOp.apply (.pack 32) [sc k, sc k]) (sc k) :=
  twice_ (gives_apply (o := .pack 32) (ns := [sc k, sc k]) rfl |>.2 rfl) (sc_lt k)
end

/-! ## Notes -/

/-- The notes of a block of keys `j`: the scores loaded, the scale handed on (not of the first block), the cells stored. -/
def blockNotes (t j : Nat) (x : Nat → Nat) (a : Nat) (D : Nat → Nat) : List Note :=
  (List.range 4).map (fun i => ⟨t, j, 3 + i, (List.range 32).map fun e => x (32 * i + e)⟩) ++ (if j = 0 then [] else [⟨t, j, 7, [a]⟩]) ++
    [⟨t, j, 9, (List.range 16).map fun e => D e⟩, ⟨t, j, 10, (List.range 16).map fun e => D (16 + e)⟩, ⟨t, j, 11, (List.range 16).map fun e => D (32 + e)⟩, ⟨t, j, 15, (List.range 16).map fun e => D (48 + e)⟩]
/-- At a tile's end: the sum, and the maximum. -/
def endNotes (t n S M : Nat) : List Note := [⟨t, n, 0, [S]⟩, ⟨t, n, 1, [M]⟩]

/-- **The blocks of keys from the `j`-th on**, behind a maximum `M` and a sum `S`: `mask j m` hides a key; `n` blocks in all. -/
inductive Later (t s n : Nat) (mask : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → List Note → Prop
  | done {M S} : Later t s n mask n M S (endNotes t n S M)
  | block {j M S M' S' a c : Nat} {x p D : Nat → Nat} {ns} (hj : j < n) (h : Moves s (fun m => mask j m (x m)) M M' a c) (hw : ∀ m < 128, Weighs s c (mask j m (x m)) (p m) (halfOf D m))
      (hs : ∃ v, G .mul [S, a] v ∧ Summed (some v) p S') (later : Later t s n mask (j + 1) M' S' ns) : Later t s n mask j M S (blockNotes t j x a D ++ ns)
/-- **A tile**. -/
inductive Told0 (t s n : Nat) (mask : Nat → Nat → Nat → Nat) : List Note → Prop
  | mk {M S c : Nat} {x p D : Nat → Nat} {ns} (hn : 0 < n) (h : Opens s (fun m => mask 0 m (x m)) M c) (hw : ∀ m < 128, Weighs s c (mask 0 m (x m)) (p m) (halfOf D m)) (hs : Summed none p S)
      (later : Later t s n mask 1 M S ns) : Told0 t s n mask (blockNotes t 0 x 0 D ++ ns)
/-- **All tiles of a lane of warps 0 to 7**, from the block's `i`-th on. -/
inductive Tiles0 (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) : Nat → List Note → Prop
  | done : Tiles0 k q c W w l W.T []
  | tile {i ns ns'} (hi : i < W.T) (h : Told0 (i + 1) (sc k) (W.n k q c i) (fun j m x => masked q (q.row0 (W.block k c i) + rw_ w l) j m x) ns) (later : Tiles0 k q c W w l (i + 1) ns') : Tiles0 k q c W w l i (ns ++ ns')

/-- What is asked of the notes may be weakened. -/
theorem Go.post {po R : Post} {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m : Nat} {b : Regs} {F : List Entry} (h : ∀ ns, R ns → po ns) (hg : Go R k d q t n pc m b F) : Go po k d q t n pc m b F := fun s hs => by
  have key : ∀ (n : Nat) (s : State) (F : List Entry) (R po : Post), (∀ ns, R ns → po ns) → Sim k d q t n s (F, R) → Sim k d q t n s (F, po) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ h => h.elim
    | succ n ih =>
      intro s F R po h hs
      rcases hs with ⟨⟨h1, h2, h3⟩, h4⟩ | ⟨_, h1, -⟩ | ⟨h1, h2⟩
      · exact .inl ⟨⟨h1, h2, h _ h3⟩, h4⟩
      · exact h1.elim
      · refine .inr (.inr ⟨h1, fun r z hv ho => ?_⟩)
        rcases h2 r z hv ho with ⟨tg, Q', hd, hs⟩ | ⟨tg, hs⟩
        · left
          cases tg with
          | none =>
            obtain ⟨a, b, c, rfl⟩ := hd
            exact ⟨none, (F, po), ⟨a, b, c, rfl⟩, ih _ _ _ _ h hs⟩
          | some x =>
            obtain ⟨x, ws⟩ := x
            obtain ⟨F', p'⟩ := Q'
            obtain ⟨hd, ht⟩ := hd
            unfold Then at ht
            by_cases hw : worded x.act = true
            · rw [ite_eq_left hw] at ht
              obtain ⟨hf, rfl⟩ := ht
              exact ⟨some (x, ws), (F', fun ns => po (⟨x.t, x.j, x.s, ws⟩ :: ns)), ⟨hd, by unfold Then; rw [ite_eq_left hw]; exact ⟨hf, rfl⟩⟩, ih _ _ _ _ (fun ns hn => h _ hn) hs⟩
            · rw [ite_eq_right hw] at ht
              obtain rfl : p' = R := ht
              exact ⟨some (x, ws), (F', po), ⟨hd, by unfold Then; rw [ite_eq_right hw]⟩, ih _ _ _ _ h hs⟩
        · exact .inr ⟨tg, hs⟩
  exact key n s F R po h (hg s hs)
end Lachesis.FA4Causal.V
