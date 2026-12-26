import Kernels.FA4Causal.Lanes

/-! # The expressions of the text, and what they say in the terms of `Reckon`

Each expression of a stretch that matters (`maskE`, `weighE`, `cellE`, `sumE`) with what a value of it is.
-/

namespace Lachesis.FA4Causal.V
open Front Flow
open Lachesis.Float (bf16 f32 Arith)

abbrev add1 : AluOp := .flt .add f32 1 .rn false false
abbrev add2 : AluOp := .flt .add f32 2 .rn false false
abbrev fma2 : AluOp := .flt .fma f32 2 .rn false false
abbrev mul2 : AluOp := .flt .mul f32 2 .rn false false
abbrev cvt2 : AluOp := .fcvt (.flt f32) bf16 2 1 .rn false false false

theorem gives_eq {o : AluOp} {xs : List Nat} {w : Nat} (h : o.gives xs w = true) (hu : o.unspec xs = none) : w = o.apply xs := (gives_apply hu).1 h

section
variable {f : Nat → Nat} {n : Nat}

/-! ## The mask -/

/-- A score behind bit `b` of the mask word in register `w`: minus infinity where the bit is not set. -/
def maskE (x w b : Nat) : Ex :=
  if b = 0 then .a3 .selp (.var x) (.imm negInf) (.a2 (.setp .ne 32 false) (.a2 (.and 32) (.var w) (.imm 1)) (.imm 0))
  else if b = 31 then .a3 .selp (.imm negInf) (.var x) (.a2 (.setp .gt 32 true) (.var w) (.imm 4294967295))
  else .a3 .selp (.imm negInf) (.var x) (.a2 (.setp .eq 32 false) (.a2 (.and 32) (.var w) (.imm (2 ^ b))) (.imm 0))
theorem mask_ {x w b : Nat} (hb : b < 32) (hw : f w < 2 ^ 32) (h : Has f (maskE x w b) n) : n = if (f w).testBit b then f x else negInf := by
  have bit : AluOp.apply (.and 32) [f w, 2 ^ b] = (if (f w).testBit b then 1 else 0) * 2 ^ b := by
    rw [a_bit rfl hb, Nat.testBit_eq_decide_div_mod_eq]
    have : f w / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases e : f w / 2 ^ b % 2 = 1
    · simp [e]
    · simp [show f w / 2 ^ b % 2 = 0 by omega]
  have h2 : 0 < 2 ^ b ∧ 2 ^ b < 2 ^ 32 := ⟨Nat.two_pow_pos _, Nat.pow_lt_pow_right (by decide) hb⟩
  unfold maskE at h
  split at h
  · rename_i e; subst e
    obtain ⟨_, _, _, rfl, rfl, ⟨_, _, ⟨_, _, rfl, rfl, h1⟩, rfl, h3⟩, h4⟩ := h
    rw [gives_eq h4 rfl, gives_eq h3 rfl, gives_eq h1 rfl, show (1 : Nat) = 2 ^ 0 from rfl, bit, a_ne, a_sel]
    split <;> simp [ind]
  split at h
  · rename_i e; subst e
    obtain ⟨_, _, _, rfl, rfl, ⟨_, _, rfl, rfl, h3⟩, h4⟩ := h
    rw [gives_eq h4 rfl, gives_eq h3 rfl, a_gts, a_sel, Nat.testBit_eq_decide_div_mod_eq]
    have e1 : toInt 32 4294967295 = -1 := rfl
    rw [e1]
    unfold toInt ind
    rw [Nat.mod_eq_of_lt hw]
    by_cases hc : f w < 2 ^ 31
    · have : ¬f w / 2 ^ 31 % 2 = 1 := by omega
      simp only [this, decide_false]
      simp only [show f w < 2 ^ (32 - 1) from hc, ↓reduceIte]
      split <;> simp_all <;> omega
    · have : f w / 2 ^ 31 % 2 = 1 := by omega
      simp only [this, decide_true]
      simp only [show ¬f w < 2 ^ (32 - 1) from hc, ↓reduceIte]
      split <;> simp_all <;> omega
  · obtain ⟨_, _, _, rfl, rfl, ⟨_, _, ⟨_, _, rfl, rfl, h1⟩, rfl, h3⟩, h4⟩ := h
    rw [gives_eq h4 rfl, gives_eq h3 rfl, gives_eq h1 rfl, bit, a_eq, a_sel]
    have h5 : 2 ^ b % 4294967296 = 2 ^ b := Nat.mod_eq_of_lt h2.2
    split <;> simp [ind, h5]

/-- A word of ones, shifted so that the bits below `z` are left, of the word whose first bit is `lo`. -/
theorem ones_ {z : Int} {lo c w : Nat} (hz : Fits32 z) (hlo : lo ≤ 96) (hc : c = wd (32 + lo - z)) {m y : Nat} (e1 : m = AluOp.apply (.max 32 true) [c, 0]) (e2 : y = AluOp.apply .mov [4294967295]) (e3 : w = AluOp.apply (.shr 32 false) [y, m])
    (hf : Fits32 (32 + lo - z)) : w < 2 ^ 32 ∧ ∀ b < 32, w.testBit b = decide (((lo + b : Nat) : Int) < z) := by
  have em : m = (max (32 + lo - z) 0).toNat := by
    rw [e1, hc, show (0 : Nat) = wd 0 from rfl, wd_max hf (by decide)]
    rw [show max (32 + (lo : Int) - z) 0 = (((max (32 + (lo : Int) - z) 0).toNat : Nat) : Int) by omega, wd_nat (by unfold Fits32 at *; omega)]
    simp
  have hm : m < 2 ^ 32 := by unfold Fits32 at *; omega
  rw [a_mov] at e2
  have e : w = 4294967295 >>> min m 32 := by
    rw [e3, e2, a_shr, Nat.mod_eq_of_lt hm]; rfl
  constructor
  · rw [e, Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  · intro b hb
    rw [e, Nat.testBit_shiftRight, show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases h : ((lo + b : Nat) : Int) < z <;> simp only [h, decide_true, decide_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

/-! ## The maximum -/

abbrev pickO (j : Nat) : AluOp := .flt (.pick true false j) f32 1 .rn false false
/-- The registers of a tree of maxima; `none` for a minus infinity among them. -/
def tops : Ex → Option (List (Option Nat))
  | .var r => some [some r]
  | .imm n => if n = negInf then some [none] else none
  | .a2 o x y => if o = pickO 2 then do pure ((← tops x) ++ (← tops y)) else none
  | .a3 o x y z => if o = pickO 3 then do pure ((← tops x) ++ (← tops y) ++ (← tops z)) else none
  | .many o rs => if o = pickO rs.length ∧ rs ≠ [] then some (rs.map some) else none
  | _ => none
def wordOf (f : Nat → Nat) : Option Nat → Nat | some r => f r % 2 ^ 32 | none => negInf
def topSet (f : Nat → Nat) (L : List (Option Nat)) : Set Nat := {w | ∃ a ∈ L, w = wordOf f a}

theorem Greatest.pair {S T : Set Nat} {u v w : Nat} (h1 : Greatest S u) (h2 : Greatest T v) (h : G (.pick true false 2) [u, v] w) : Greatest (S ∪ T) w := fun hm => by
  obtain ⟨a1, a2⟩ := h1 fun x hx => hm x (.inl hx)
  obtain ⟨b1, b2⟩ := h2 fun x hx => hm x (.inr hx)
  obtain ⟨c1, c2⟩ := pick_greatest h (by simp) (by rintro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hm _ (.inl a1), hm _ (.inr b1)])
  refine ⟨?_, fun x hx => ?_⟩
  · simp at c1; rcases c1 with rfl | rfl; exacts [.inl a1, .inr b1]
  · rcases hx with hx | hx; exacts [(a2 x hx).trans (c2 _ (by simp)), (b2 x hx).trans (c2 _ (by simp))]
theorem Greatest.trio {S T U : Set Nat} {u v x w : Nat} (h1 : Greatest S u) (h2 : Greatest T v) (h3 : Greatest U x) (h : G (.pick true false 3) [u, v, x] w) : Greatest (S ∪ T ∪ U) w := fun hm => by
  obtain ⟨a1, a2⟩ := h1 fun x hx => hm x (.inl (.inl hx))
  obtain ⟨b1, b2⟩ := h2 fun x hx => hm x (.inl (.inr hx))
  obtain ⟨d1, d2⟩ := h3 fun x hx => hm x (.inr hx)
  obtain ⟨c1, c2⟩ := pick_greatest h (by simp) (by rintro x hx; simp at hx; rcases hx with rfl | rfl | rfl; exacts [hm _ (.inl (.inl a1)), hm _ (.inl (.inr b1)), hm _ (.inr d1)])
  refine ⟨?_, fun x hx => ?_⟩
  · simp at c1; rcases c1 with rfl | rfl | rfl; exacts [.inl (.inl a1), .inl (.inr b1), .inr d1]
  · rcases hx with (hx | hx) | hx; exacts [(a2 x hx).trans (c2 _ (by simp)), (b2 x hx).trans (c2 _ (by simp)), (d2 x hx).trans (c2 _ (by simp))]

theorem topSet_app {L L' : List (Option Nat)} : topSet f (L ++ L') = topSet f L ∪ topSet f L' := by
  ext w; simp only [topSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨a, h | h, e⟩; exacts [.inl ⟨a, h, e⟩, .inr ⟨a, h, e⟩]
  · rintro (⟨a, h, e⟩ | ⟨a, h, e⟩); exacts [⟨a, .inl h, e⟩, ⟨a, .inr h, e⟩]
theorem tops_a2 {o : AluOp} {x y : Ex} : tops (.a2 o x y) = if o = pickO 2 then (tops x).bind fun a => (tops y).bind fun b => some (a ++ b) else none := rfl
theorem tops_a3 {o : AluOp} {x y z : Ex} : tops (.a3 o x y z) = if o = pickO 3 then (tops x).bind fun a => (tops y).bind fun b => (tops z).bind fun c => some (a ++ b ++ c) else none := rfl
theorem tops_ {e : Ex} : ∀ {L : List (Option Nat)} {n : Nat}, tops e = some L → Has f e n → Greatest (topSet f L) (n % 2 ^ 32) := by
  induction e with
  | var r =>
    intro L n h hn; cases h; obtain rfl : n = f r := hn
    exact fun _ => ⟨⟨_, .head _, rfl⟩, by rintro x ⟨a, ha, rfl⟩; cases List.mem_singleton.1 ha; exact .refl _⟩
  | imm k =>
    intro L n h hn
    by_cases e : k = negInf
    · subst e; obtain rfl : n = negInf := hn
      obtain rfl : [none] = L := Option.some.inj ((ite_eq_left rfl).symm.trans h)
      exact fun _ => ⟨⟨_, .head _, rfl⟩, by rintro x ⟨a, ha, rfl⟩; cases List.mem_singleton.1 ha; exact .refl _⟩
    · exact nomatch (ite_eq_right e).symm.trans h
  | a2 o x y ihx ihy =>
    intro L n h hn
    rw [tops_a2] at h
    by_cases e : o = pickO 2
    swap
    · rw [ite_eq_right e] at h; cases h
    rw [ite_eq_left e] at h; subst e
    obtain ⟨L1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨L2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    obtain ⟨u, v, hu, hv, h3⟩ := hn
    have h4 : G (.pick true false 2) [u % 2 ^ 32, v % 2 ^ 32] n := G_mod (o := .pick true false 2) (xs := [u, v]) h3
    have h5 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (G_lt h4)
    rw [topSet_app, h5]
    exact Greatest.pair (ihx h1 hu) (ihy h2 hv) h4
  | a3 o x y z ihx ihy ihz =>
    intro L n h hn
    rw [tops_a3] at h
    by_cases e : o = pickO 3
    swap
    · rw [ite_eq_right e] at h; cases h
    rw [ite_eq_left e] at h; subst e
    obtain ⟨L1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨L2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨L3, h4, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    obtain ⟨u, v, w, hu, hv, hw, h3⟩ := hn
    have h5 : G (.pick true false 3) [u % 2 ^ 32, v % 2 ^ 32, w % 2 ^ 32] n := G_mod (o := .pick true false 3) (xs := [u, v, w]) h3
    have h6 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (G_lt h5)
    rw [topSet_app, topSet_app, h6]
    exact Greatest.trio (ihx h1 hu) (ihy h2 hv) (ihz h4 hw) h5
  | many o rs =>
    intro L n h hn
    by_cases e : o = pickO rs.length ∧ rs ≠ []
    swap
    · exact nomatch (ite_eq_right e).symm.trans h
    obtain rfl : rs.map some = L := Option.some.inj ((ite_eq_left e).symm.trans h)
    obtain ⟨rfl, h0⟩ := e
    have hn : G (.pick true false rs.length) (rs.map f) n := hn
    have h5 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (G_lt hn)
    rw [h5]
    have := pick_greatest (G_mod hn) (by simpa using h0)
    have e : topSet f (rs.map some) = {x | x ∈ (rs.map f).map (· % 2 ^ 32)} := by
      ext w; simp only [topSet, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rw [e]; exact this
  | a1 => intro _ _ h; cases h
  | apx => intro _ _ h; cases h
  | part => intro _ _ h; cases h

/-- The greatest of the registers `Y` and of others, `M` among them or not. -/
theorem tops_of {L : List (Option Nat)} {Y : Nat → Nat} {y : Nat → Nat} (hy : ∀ m < 128, f (Y m) % 2 ^ 32 = y m) (hc : ((List.range 128).all (fun m => L.contains (some (Y m))) && L.all (fun a => a.any fun r => (List.range 128).any (Y · == r))) = true) : topSet f L = words y := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.contains_iff_mem, Option.any_eq_true, List.any_eq_true, beq_iff_eq] at hc
  ext w; constructor
  · rintro ⟨a, ha, rfl⟩; obtain ⟨r, rfl, m, hm, rfl⟩ := hc.2 a ha; exact ⟨m, hm, hy m hm⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨_, hc.1 m hm, (hy m hm).symm⟩
/-- With the maximum so far, `M`, in register `R`; a minus infinity may stand among them. -/
theorem tops_in {L : List (Option Nat)} {Y : Nat → Nat} {y : Nat → Nat} {R M w : Nat} (hR : f R % 2 ^ 32 = M) (hy : ∀ m < 128, f (Y m) % 2 ^ 32 = y m)
    (hc : (L.contains (some R) && (List.range 128).all (fun m => L.contains (some (Y m))) && L.all (fun a => a.all fun r => r == R || (List.range 128).any (Y · == r))) = true) (h : Greatest (topSet f L) w) : Greatest (insert M (words y)) w := fun hm => by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.contains_iff_mem, Option.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
  have key : ∀ a ∈ L, a = none ∨ wordOf f a ∈ insert M (words y) := fun a ha => by
    cases a with
    | none => exact .inl rfl
    | some r =>
      right; rcases hc.2 _ ha r rfl with rfl | ⟨m, hm, rfl⟩
      · exact .inl hR
      · exact .inr ⟨m, hm, hy m hm⟩
  have sub : ∀ x ∈ insert M (words y), x ∈ topSet f L := by
    rintro x (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨_, hc.1.1, hR.symm⟩
    · exact ⟨_, hc.1.2 m hm, (hy m hm).symm⟩
  have inf : Float.MaxInput negInf := ⟨by decide, .inr rfl⟩
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := h (by
    rintro x ⟨a, ha, rfl⟩
    rcases key a ha with rfl | h; exacts [inf, hm _ h])
  refine ⟨?_, fun x hx => h2 x (sub x hx)⟩
  rcases key a ha with rfl | h3
  · -- all are minus infinity
    have hw : w = negInf := h1
    have hM := h2 M (sub M (.inl rfl))
    have : M = negInf := by
      rcases (hm M (.inl rfl)).2 with hf | e
      · have := (hM hf).1; rw [hw] at this; cases this
      · exact e
    rw [hw, ← this]; exact .inl rfl
  · rw [h1]; exact h3

/-! ## The threshold -/

theorem fset_ {r : Float.Rel} {x y : Nat} (h : (AluOp.fsetp r f32 false 1).gives [x, y] n = true) : n = if r.holds ((f32.ex false x).cmp (f32.ex false y)) then 1 else 0 := gives_eq h rfl
theorem sel_ {x y c : Nat} (h : AluOp.selp.gives [x, y, c] n = true) : n = if c = 0 then y else x := (gives_eq h rfl).trans (a_sel _ _ _)
theorem centre_ {N u v b : Nat} {un : Bool} (h1 : (AluOp.fsetp ⟨true, false, true, un⟩ f32 false 1).gives [N, negInf] u = true) (h2 : AluOp.selp.gives [N, v, u] b = true) (hv : v = 0) : Centre N b := fun hm => by
  rw [sel_ h2, fset_ h1, hv]
  by_cases e : N = negInf
  · subst e; rfl
  · have hf := hm.2.resolve_right e
    have : (f32.ex false N).cmp (f32.ex false negInf) = some .gt := by
      cases h : f32.ex false N with
      | num => rfl
      | _ => rw [h] at hf; cases hf
    rw [this]; simp [Float.Rel.holds, e]

/-- `Moves`, before the shift: `base` is the maximum that the block is reckoned against. -/
def Bases (s : Nat) (x : Nat → Nat) (t top a base : Nat) : Prop :=
  ∃ n b y z p ftz, Greatest (insert t (words x)) n ∧ Centre n b ∧ G .sub [t, b] y ∧ G .mul [s, y] z ∧ Float.Holds .ex2 ftz [z] p ∧
    (top, a) = (if near z then (t, oneW) else (n, p)) ∧ base = if near z then t else b
theorem Bases.moves {s : Nat} {x : Nat → Nat} {t top a base c : Nat} (h : Bases s x t top a base) (hc : Shifted s base c) : Moves s x t top a c := by
  obtain ⟨n, b, y, z, p, ftz, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  exact ⟨n, b, y, z, p, ftz, h1, h2, h3, h4, h5, h6, hc⟩
theorem bases_ {s N v b y z p u e t top a base : Nat} {x : Nat → Nat} {un ftz : Bool} (hN : Greatest (insert t (words x)) N) (h1 : (AluOp.fsetp ⟨true, false, true, un⟩ f32 false 1).gives [N, negInf] u = true) (h2 : AluOp.selp.gives [N, v, u] b = true) (hv : v = 0)
    (h3 : G .sub [t, b] y) (h4 : G .mul [s, y] z) (h5 : Float.Holds .ex2 ftz [z] p) (h6 : (AluOp.fsetp ⟨false, true, true, false⟩ f32 false 1).gives [z, 3238002688] e = true)
    (h7 : AluOp.selp.gives [t, N, e] top = true) (h8 : AluOp.selp.gives [t, b, e] base = true) (h9 : AluOp.selp.gives [oneW, p, e] a = true) : Bases s x t top a base := by
  refine ⟨N, b, y, z, p, ftz, hN, centre_ h1 h2 hv, h3, h4, h5, ?_, ?_⟩ <;> first | rw [sel_ h7, sel_ h9, fset_ h6] | rw [sel_ h8, fset_ h6]
  all_goals unfold near; split <;> simp_all [oneW]
theorem shift_ {s b y v c : Nat} (h1 : G .mul [s, b] y) (hv : v = 0) (h2 : G .sub [v, y] c) : Shifted s b c := ⟨y, h1, hv ▸ h2⟩

/-! ## Weights -/

/-- The key's weight: the score `y0` or `y1` of a pair, times the scale, and shifted; as a power of two. -/
def weighE (pair : Ex) (s c i : Nat) : Ex := .apx .ex2 true (.part 32 i (.a3 fma2 pair (.var s) (.var c)))
def pairE (a b : Nat) : Ex := .a2 (.pack 32) (.var a) (.var b)
/-- Both halves of a register hold `v`. -/
def Twice (u v : Nat) : Prop := bits u 0 32 = v ∧ bits u 32 32 = v
theorem Twice.at {u v i : Nat} (h : Twice u v) (hi : i < 2) : bits u (32 * i) 32 = v := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl; exacts [h.1, h.2]
theorem pair_ {a b : Nat} (h : Has f (pairE a b) n) {i : Nat} (hi : i < 2) : bits n (32 * i) 32 = f (if i = 0 then a else b) % 2 ^ 32 := by
  obtain ⟨_, _, rfl, rfl, h⟩ := h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl; exacts [(pack_parts h).1, (pack_parts h).2]
theorem weigh_ {pair : Ex} {rs rc i s c x : Nat} (hi : i < 2) (hs : Twice (f rs) s) (hc : Twice (f rc) c) (hx : ∀ u, Has f pair u → bits u (32 * i) 32 = x) (h : Has f (weighE pair rs rc i) n) :
    ∃ e, G .fma [x, s, c] e ∧ Float.Holds .ex2 true [e] n := by
  obtain ⟨_, ⟨v, ⟨u, _, _, hu, rfl, rfl, h1⟩, rfl⟩, h2⟩ := h
  have := two h1 hi
  simp only [List.map_cons, List.map_nil, hs.at hi, hc.at hi, hx u hu] at this
  exact ⟨_, this, h2⟩

/-- Four weights in bf16, side by side; and a cell's two. -/
def quadE (a b c d : Nat) : Ex := .a2 (.pack 32) (.a2 cvt2 (.var b) (.var a)) (.a2 cvt2 (.var d) (.var c))
def cellOf (Q : Nat → Nat) (c : Nat) : Nat := bits (Q (c / 2)) (32 * (c % 2)) 32
def halfOf (D : Nat → Nat) (m : Nat) : Nat := bits (D (m / 2)) (16 * (m % 2)) 16
theorem quad_ {a b c d : Nat} (h : Has f (quadE a b c d) n) : Half (f a) (bits (bits n 0 32) 0 16) ∧ Half (f b) (bits (bits n 0 32) 16 16) ∧ Half (f c) (bits (bits n 32 32) 0 16) ∧ Half (f d) (bits (bits n 32 32) 16 16) := by
  obtain ⟨u, v, ⟨_, _, rfl, rfl, h1⟩, ⟨_, _, rfl, rfl, h2⟩, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := halves h1
  obtain ⟨h7, h8, h9⟩ := halves h2
  obtain ⟨h10, h11⟩ := pack_parts h3
  rw [h10, h11, Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h9]
  exact ⟨h4, h5, h7, h8⟩
theorem cells_ {P Q : Nat → Nat} (h : ∀ i < 32, Has f (quadE (P (4 * i)) (P (4 * i + 1)) (P (4 * i + 2)) (P (4 * i + 3))) (Q i)) : ∀ m < 128, Half (f (P m)) (halfOf (cellOf Q) m) := fun m hm => by
  obtain ⟨h0, h1, h2, h3⟩ := quad_ (h (m / 4) (by omega))
  unfold halfOf cellOf
  rw [show m / 2 / 2 = m / 4 by omega]
  rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with e | e | e | e
  · rw [show m / 2 % 2 = 0 by omega, show m % 2 = 0 by omega, show f (P m) = f (P (4 * (m / 4))) by congr 2; omega]; exact h0
  · rw [show m / 2 % 2 = 0 by omega, show m % 2 = 1 by omega, show f (P m) = f (P (4 * (m / 4) + 1)) by congr 2; omega]; exact h1
  · rw [show m / 2 % 2 = 1 by omega, show m % 2 = 0 by omega, show f (P m) = f (P (4 * (m / 4) + 2)) by congr 2; omega]; exact h2
  · rw [show m / 2 % 2 = 1 by omega, show m % 2 = 1 by omega, show f (P m) = f (P (4 * (m / 4) + 3)) by congr 2; omega]; exact h3

/-! ## The sum -/

theorem Adds.cong {a b : Nat} {F G : Nat → Nat} {js : List Nat} (h : Adds a (js.map F) b) (e : ∀ j ∈ js, F j = G j) : Adds a (js.map G) b := by rw [← List.map_congr_left e]; exact h
def chainE (z : Ex) (es : List Ex) : Ex := es.foldl (fun a e => .a2 add2 a e) z
theorem chain_ {i : Nat} (hi : i < 2) {v : Nat → Nat × Nat} : ∀ {js : List Nat} {z : Ex}, Has f (chainE z (js.map fun j => pairE (v j).1 (v j).2)) n →
    ∃ u, Has f z u ∧ Adds (bits u (32 * i) 32) (js.map fun j => f (if i = 0 then (v j).1 else (v j).2) % 2 ^ 32) (bits n (32 * i) 32)
  | [], z, h => ⟨n, h, .nil⟩
  | j :: js, z, h => by
    obtain ⟨w, ⟨u, u', hu, hu', h1⟩, h2⟩ := chain_ hi (js := js) (z := .a2 add2 z (pairE (v j).1 (v j).2)) h
    refine ⟨u, hu, .cons ?_ h2⟩
    have := two h1 hi
    simp only [List.map_cons, List.map_nil, pair_ hu' hi] at this
    exact this

/-- The sum of the weights in the registers `P`, in the text's order; `z` holds the first pair of the first two strands, where they begin with an earlier sum. -/
def strandE (P : Nat → Nat) (z : Option Ex) (k : Nat) : Ex := match z with
  | some z => if k = 0 then chainE z ((List.range 16).map fun j => pairE (P (8 * j)) (P (8 * j + 1))) else
    chainE (pairE (P (2 * k)) (P (2 * k + 1))) ((List.range 15).map fun j => pairE (P (8 * (j + 1) + 2 * k)) (P (8 * (j + 1) + 2 * k + 1)))
  | none => chainE (pairE (P (2 * k)) (P (2 * k + 1))) ((List.range 15).map fun j => pairE (P (8 * (j + 1) + 2 * k)) (P (8 * (j + 1) + 2 * k + 1)))
def treeE (P : Nat → Nat) (z : Option Ex) : Ex := .a2 add2 (.a2 add2 (strandE P z 0) (strandE P z 1)) (.a2 add2 (strandE P z 2) (strandE P z 3))
def sumE (P : Nat → Nat) (z : Option Ex) : Ex := .a2 add1 (.part 32 0 (treeE P z)) (.part 32 1 (treeE P z))

theorem strand_ {P : Nat → Nat} {z : Option Ex} {zv : Option Nat} (hP : ∀ m < 128, f (P m) < 2 ^ 32) (hz : match z, zv with | some z, some v => ∀ u, Has f z u → bits u 0 32 = v ∧ bits u 32 32 = 0 | none, none => True | _, _ => False) {k : Nat} (hk : k < 4) (h : Has f (strandE P z k) n) :
    ∀ i < 2, match zv, 2 * k + i with
      | some z, 0 => Adds z ((List.range 16).map fun j => f (P (8 * j))) (bits n (32 * i) 32)
      | some _, 1 => Adds 0 ((List.range 16).map fun j => f (P (8 * j + 1))) (bits n (32 * i) 32)
      | _, a => Adds (f (P a)) ((List.range 15).map fun j => f (P (8 * (j + 1) + a))) (bits n (32 * i) 32) := by
  have rest (h : Has f (chainE (pairE (P (2 * k)) (P (2 * k + 1))) ((List.range 15).map fun j => pairE (P (8 * (j + 1) + 2 * k)) (P (8 * (j + 1) + 2 * k + 1)))) n) (i : Nat) (hi : i < 2) :
      Adds (f (P (2 * k + i))) ((List.range 15).map fun j => f (P (8 * (j + 1) + (2 * k + i)))) (bits n (32 * i) 32) := by
    obtain ⟨u, hu, h1⟩ := chain_ hi (v := fun j => (P (8 * (j + 1) + 2 * k), P (8 * (j + 1) + 2 * k + 1))) h
    rw [pair_ hu hi] at h1
    have e0 : f (if i = 0 then P (2 * k) else P (2 * k + 1)) % 2 ^ 32 = f (P (2 * k + i)) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact Nat.mod_eq_of_lt (hP _ (by omega))
    rw [e0] at h1
    refine (List.map_congr_left fun j hj => ?_) ▸ h1
    have := List.mem_range.1 hj
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact Nat.mod_eq_of_lt (hP _ (by omega))
  intro i hi
  cases z with
  | none => cases zv with
    | none => exact rest h i hi
    | some => exact hz.elim
  | some z => cases zv with
    | none => exact hz.elim
    | some v =>
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨u, hu, h1⟩ := chain_ hi (v := fun j => (P (8 * j), P (8 * j + 1))) h
        obtain ⟨h2, h3⟩ := hz u hu
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [show bits u (32 * 0) 32 = v from h2] at h1
          have : Adds v ((List.range 16).map fun j => f (P (8 * j))) (bits n (32 * 0) 32) := Adds.cong h1 fun j hj => by
            have := List.mem_range.1 hj; exact Nat.mod_eq_of_lt (hP _ (by omega))
          exact this
        · rw [show bits u (32 * 1) 32 = 0 from h3] at h1
          have : Adds 0 ((List.range 16).map fun j => f (P (8 * j + 1))) (bits n (32 * 1) 32) := Adds.cong h1 fun j hj => by
            have := List.mem_range.1 hj; exact Nat.mod_eq_of_lt (hP _ (by omega))
          exact this
      · have h' := rest (by unfold strandE at h; simpa only [hk0, ↓reduceIte] using h) i hi
        obtain ⟨a, ha⟩ : ∃ a, 2 * k + i = a + 2 := ⟨2 * k + i - 2, by omega⟩
        rw [ha] at h' ⊢; exact h'

theorem sum_ {P : Nat → Nat} {z : Option Ex} {zv : Option Nat} (hP : ∀ m < 128, f (P m) < 2 ^ 32) (hz : match z, zv with | some z, some v => ∀ u, Has f z u → bits u 0 32 = v ∧ bits u 32 32 = 0 | none, none => True | _, _ => False) (h : Has f (sumE P z) n) :
    Summed zv (fun m => f (P m)) n := by
  obtain ⟨_, _, ⟨t, ht, rfl⟩, ⟨t', ht', rfl⟩, h1⟩ := h
  have both : ∀ {t}, Has f (treeE P z) t → ∃ k0 k1 k2 k3 a b, Has f (strandE P z 0) k0 ∧ Has f (strandE P z 1) k1 ∧ Has f (strandE P z 2) k2 ∧ Has f (strandE P z 3) k3 ∧
      ∀ i < 2, G .add [bits k0 (32 * i) 32, bits k1 (32 * i) 32] (bits a (32 * i) 32) ∧ G .add [bits k2 (32 * i) 32, bits k3 (32 * i) 32] (bits b (32 * i) 32) ∧ G .add [bits a (32 * i) 32, bits b (32 * i) 32] (bits t (32 * i) 32) := fun {t} h => by
    obtain ⟨a, b, ⟨k0, k1, h0, h1, ha⟩, ⟨k2, k3, h2, h3, hb⟩, hc⟩ := h
    exact ⟨k0, k1, k2, k3, a, b, h0, h1, h2, h3, fun i hi => ⟨two ha hi, two hb hi, two hc hi⟩⟩
  obtain ⟨k0, k1, k2, k3, a, b, h0, h1', h2, h3, hA⟩ := both ht
  obtain ⟨l0, l1, l2, l3, a', b', g0, g1, g2, g3, hB⟩ := both ht'
  have s0 := strand_ hP hz (by decide) h0
  have s1 := strand_ hP hz (by decide) h1'
  have s2 := strand_ hP hz (by decide) h2
  have s3 := strand_ hP hz (by decide) h3
  have r0 := strand_ hP hz (by decide) g0
  have r1 := strand_ hP hz (by decide) g1
  have r2 := strand_ hP hz (by decide) g2
  have r3 := strand_ hP hz (by decide) g3
  refine ⟨fun i => match i with | 0 => bits k0 (32 * 0) 32 | 1 => bits l0 (32 * 1) 32 | 2 => bits k1 (32 * 0) 32 | 3 => bits l1 (32 * 1) 32 | 4 => bits k2 (32 * 0) 32 | 5 => bits l2 (32 * 1) 32 | 6 => bits k3 (32 * 0) 32 | _ => bits l3 (32 * 1) 32,
    _, _, _, _, _, _, ?_, (hA 0 (by decide)).1, (hA 0 (by decide)).2.1, (hB 1 (by decide)).1, (hB 1 (by decide)).2.1, (hA 0 (by decide)).2.2, (hB 1 (by decide)).2.2, h1⟩
  intro i hi
  match i with
  | 0 => cases zv <;> exact s0 0 (by decide)
  | 1 => cases zv <;> exact r0 1 (by decide)
  | 2 => cases zv <;> exact s1 0 (by decide)
  | 3 => cases zv <;> exact r1 1 (by decide)
  | 4 => cases zv <;> exact s2 0 (by decide)
  | 5 => cases zv <;> exact r2 1 (by decide)
  | 6 => cases zv <;> exact s3 0 (by decide)
  | 7 => cases zv <;> exact r3 1 (by decide)
end
end Lachesis.FA4Causal.V
