import Kernels.MegaMhc.Writers
import Kernels.MegaMhc.Records
import Kernels.MegaMhc.Begin

/-! # The seats of a counter

Each launch adds to the counter of a tile at `n + 1` seats: 20 splits of the tile arrive, a block registers for each of the tile's groups, and one subtraction takes them all off. `Tag.tells` lists the lines that add, `Who.Seat` says which thread and leg fill which seat: every seat has one (`Who.seat_there`), and only one (`Who.seat_one`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

def moreT : Which → Term
  | .mix => t32 .sub (.var 7) (t32 .shl (.var 5) (.lit 4))
  | _ => .ternary (.madLo 32) (.var 5) (.lit 4294967272) (.var 8)
/-- What a counting line adds. -/
def Which.adds : Which → Term
  | .mix => .ternary .selp (.lit 4294967260) (t32 .sub (.lit 4294967276) (moreT .mix)) (.binary (.setp .gt 32 false) (moreT .mix) (.lit 16))
  | .norm => .ternary .selp (.lit 4294967252) (t32 .sub (.lit 4294967276) (moreT .norm)) (.binary (.setp .gt 32 false) (moreT .norm) (.lit 24))
  | _ => .lit 1
/-- Whether it is a `red.async`. -/
def Which.red : Which → Bool | .toNorm | .toMix => true | _ => false

/-- The lines of a leg that add to a counter: their steps, and which. -/
def Tag.tells : Tag → List (Nat × Which)
  | .mix true => [(30, .mix)]
  | .mixR c => (List.range c).map fun i => (27 + 10 * i, .mixR i)
  | .norm true => [(32, .norm)]
  | .normR c => if c < 4 then (List.range c).map fun i => (25 + 10 * i, .normR i false) else (List.range c).map fun i => (24 + 6 * i, .normR i true)
  | .coef true last _ => [(if last then 301 else 333, .toNorm)]
  | .drain true true _ h _ => [(if h then 101 else 116, .toMix)]
  | _ => []

def isCount : Term → Bool
  | .disp (.binary (.add 64) (.var 392) _) 64 _ => true
  | _ => false
/-- Of a line: whether it is an addition of `.gpu` scope, and by which instruction. -/
def addsBy : Instr Nat → Option Bool
  | .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 (.alu (.add 32)) _ _ [_] => some false
  | .redAsync (.strong (.relaxed, .release) .gpu) 4 (.alu (.add 32)) _ _ none => some true
  | _ => none
noncomputable def Item.counted (it : Item) : Option (Nat × Nat × Term × List Term × Option Bool) := match it.place with
  | some (.gl true n a) => bif isCount a then some (it.o, n, a, it.args, addsBy (lines it.pc).2) else none
  | _ => none

set_option maxRecDepth 100000 in
theorem tells_all : (Tag.all.all fun t => decide (t.log.items.filterMap Item.counted = t.tells.map fun x => (x.1, 4, (Glo.count x.2).term, [(Glo.count x.2).term, x.2.adds], some x.2.red))) = true := by decide +kernel
theorem Tag.tells_eq {t : Tag} (h : t.ok = true) : t.log.items.filterMap Item.counted = t.tells.map fun x => (x.1, 4, (Glo.count x.2).term, [(Glo.count x.2).term, x.2.adds], some x.2.red) := of_decide_eq_true (List.all_eq_true.1 tells_all t (Tag.mem_all t h))

/-- **A counting line's item.** -/
theorem Tag.tells_item {t : Tag} (h : t.ok = true) {o : Nat} {c : Which} (hc : (o, c) ∈ t.tells) : ∃ it ∈ t.log.items, it.o = o ∧ it.place = some (.gl true 4 (Glo.count c).term) ∧ it.args = [(Glo.count c).term, c.adds] ∧ addsBy (lines it.pc).2 = some c.red := by
  have h1 := List.mem_map_of_mem (f := fun x : Nat × Which => (x.1, 4, (Glo.count x.2).term, [(Glo.count x.2).term, x.2.adds], some x.2.red)) hc
  rw [← Tag.tells_eq h] at h1
  obtain ⟨it, h2, h3⟩ := List.mem_filterMap.1 h1
  unfold Item.counted at h3
  split at h3
  · next n a hp =>
    cases hb : isCount a <;> rw [hb] at h3 <;> simp only [Bool.cond_true, Bool.cond_false, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h3
    obtain ⟨h4, rfl, rfl, h5, h6⟩ := h3
    exact ⟨it, h2, h4, hp, h5, h6⟩
  · cases h3
/-- And an item that writes in a counter is one. -/
theorem Tag.item_tells {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {n : Nat} {c : Which} (hp : it.place = some (.gl true n (Glo.count c).term)) :
    ∃ c', (it.o, c') ∈ t.tells ∧ (Glo.count c').term = (Glo.count c).term ∧ it.args = [(Glo.count c').term, c'.adds] ∧ addsBy (lines it.pc).2 = some c'.red := by
  have h1 : it.counted = some (it.o, n, (Glo.count c).term, it.args, addsBy (lines it.pc).2) := by unfold Item.counted; rw [hp]; rfl
  have h2 := List.mem_filterMap.2 ⟨it, hi, h1⟩
  rw [Tag.tells_eq h] at h2
  obtain ⟨⟨o, c'⟩, h3, h4⟩ := List.mem_map.1 h2
  simp only [Prod.mk.injEq] at h4
  obtain ⟨rfl, -, h5, h6, h7⟩ := h4
  exact ⟨c', h3, h5, h6.symm, h7.symm⟩

/-! ## Seats in numbers -/

/-- How many ones a launch of `rows` tokens adds to the word `m`: 20 splits, and the groups of the tile. -/
def ones (rows m : Nat) : Nat := 20 + if m < 16384 then min 24 ((3 * ((rows + 1) / 2) + 3) / 4 - 24 * m) else min 16 ((rows + 3) / 4 - 16 * (m - 16384))
theorem ones_low {rows m : Nat} (h : m < 16384) : ones rows m = 20 + min 24 ((3 * ((rows + 1) / 2) + 3) / 4 - 24 * m) := by rw [ones, ite_eq_left h]
theorem ones_high {rows t : Nat} : ones rows (16384 + t) = 20 + min 16 ((rows + 3) / 4 - 16 * t) := by rw [ones, ite_eq_right (by omega), Nat.add_sub_cancel_left]
theorem ones_ge {rows m : Nat} : 20 ≤ ones rows m ∧ ones rows m ≤ 44 := by unfold ones; split_ifs <;> omega
/-- The words of Norm, that are the lower. -/
def Which.low : Which → Bool | .norm | .normR .. | .toNorm | .ofNorm => true | _ => false
/-- Whether a launch of `rows` tokens uses the word. -/
def Tile (rows m : Nat) : Prop := m % 16384 < (rows + 63) / 64 ∧ m < 32768

namespace Who
variable (u : Who)

/-- Which of a word's seats a line fills. -/
def seat (a : Spot) : Which → Nat
  | .mix => ones u.rows (16384 + u.head)
  | .norm => ones u.rows u.head
  | .mixR i => 20 + (u.head + 113664 * i) % 16
  | .normR i _ => 20 + (u.head + 113664 * i) % 24
  | _ => a.d % 20

/-- The leg `j` of the thread, with the numbers `a`, adds by the line `c` at its step `o`. -/
inductive Told (a : Spot) : Nat → Nat → Which → Prop
  | mix (h : u.head < u.tiles) : Told a 2 30 .mix
  | norm (h : u.head < u.tiles) : Told a 4 32 .norm
  | mixR (i : Nat) (h : u.head + 113664 * i < u.mixes) : Told a 3 (27 + 10 * i) (.mixR i)
  | normR (i : Nat) (h : u.head + 113664 * i < u.norms) (b : Bool) (hb : b = decide (4 ≤ u.shares u.norms)) : Told a 5 (if b then 24 + 6 * i else 25 + 10 * i) (.normR i b)
  | toNorm (s : Nat) (hs : s < u.splits) (hw : u.w = 3) (he : u.el = true) (ha : a.d = u.b + 148 * s) : Told a (7 + s) (if u.last s then 301 else 333) .toNorm
  | toMix (s : Nat) (hs : s < u.splits) (hw : u.w = 12) (he : u.el = true) (ha : a.d = u.b + 148 * s) : Told a (7 + s) (if 15 < u.l then 101 else 116) .toMix
variable {u}

theorem told {j : Nat} {x : Tag × Spot} (h : u.At j x) {o : Nat} {c : Which} (hc : (o, c) ∈ x.1.tells) : u.Told x.2 j o c := by
  obtain ⟨t, a⟩ := x
  cases t <;> simp only [Tag.tells, List.not_mem_nil] at hc
  case mix on =>
    cases on <;> simp only [Tag.tells, List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc; obtain ⟨rfl, h1, -⟩ := h; exact .mix (of_decide_eq_true h1.symm)
  case norm on =>
    cases on <;> simp only [Tag.tells, List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc; obtain ⟨rfl, h1, -⟩ := h; exact .norm (of_decide_eq_true h1.symm)
  case mixR c' =>
    obtain ⟨rfl, rfl, -⟩ := h
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hc
    cases e; exact .mixR i (by have := List.mem_range.1 hi; unfold shares at this; omega)
  case normR c' =>
    obtain ⟨rfl, rfl, -⟩ := h
    by_cases h4 : u.shares u.norms < 4
    · rw [ite_eq_left h4] at hc
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hc
      cases e; exact .normR i (by have := List.mem_range.1 hi; unfold shares at this; omega) false (by simp; omega)
    · rw [ite_eq_right h4] at hc
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hc
      cases e; exact .normR i (by have := List.mem_range.1 hi; unfold shares at this; omega) true (by simp; omega)
  case coef el last q =>
    obtain ⟨hw, rfl, s, hs, rfl, -, rfl, rfl⟩ := h
    cases he : u.el <;> rw [he] at hc <;> simp only [Tag.tells, List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc; exact .toNorm s hs hw he rfl
  case drain w12 el q h' last =>
    obtain ⟨-, -, hw, rfl, rfl, s, hs, rfl, -, rfl, rfl⟩ := h
    cases w12 <;> cases he : u.el <;> rw [he] at hc <;> simp only [Tag.tells, List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [decide_eq_true_eq]
    exact .toMix s hs (of_decide_eq_true hw.symm) he rfl

/-- What the numbers say is a line of the leg. -/
theorem Told.tells (f : u.Fits) {a : Spot} {j o : Nat} {c : Which} (h : u.Told a j o c) : ∃ x, u.sched j = some x ∧ (c.word u x.2 = c.word u a ∧ u.seat x.2 c = u.seat a c) ∧ (o, c) ∈ x.1.tells := by
  cases h with
  | mix h => exact ⟨(u.early 2, u.start), rfl, ⟨rfl, rfl⟩, by simp [early, Tag.tells, h]⟩
  | norm h => exact ⟨(u.early 4, u.start), rfl, ⟨rfl, rfl⟩, by simp [early, Tag.tells, h]⟩
  | mixR i h => exact ⟨(u.early 3, u.start), rfl, ⟨rfl, rfl⟩, List.mem_map.2 ⟨i, List.mem_range.2 (by unfold shares; omega), rfl⟩⟩
  | normR i h b hb =>
    refine ⟨(u.early 5, u.start), rfl, ⟨rfl, rfl⟩, ?_⟩
    have hi : i ∈ List.range (u.shares u.norms) := List.mem_range.2 (by unfold shares; omega)
    change _ ∈ if u.shares u.norms < 4 then _ else _
    by_cases h4 : u.shares u.norms < 4
    · obtain rfl : b = false := by rw [hb]; simp; omega
      rw [ite_eq_left h4]; exact List.mem_map.2 ⟨i, hi, rfl⟩
    · obtain rfl : b = true := by rw [hb]; simp; omega
      rw [ite_eq_right h4]; exact List.mem_map.2 ⟨i, hi, rfl⟩
  | toNorm s h hw he ha =>
    have ht : s < u.turns := by unfold turns; simp only [hw]; simpa using h
    refine ⟨u.turn s, sched_turn ht, ?_, ?_⟩
    all_goals unfold turn; simp only [hw]; norm_num
    · simp [Which.word, seat, split, ha]
    · simp [Tag.tells, he]
  | toMix s h hw he ha =>
    have ht : s < u.turns := by unfold turns; simp only [hw]; simpa using h
    refine ⟨u.turn s, sched_turn ht, ?_, ?_⟩
    all_goals unfold turn; simp only [hw]; norm_num
    · simp [Which.word, seat, split, ha]
    · simp [Tag.tells, he]

theorem Told.tile (f : u.Fits) {a : Spot} {j o : Nat} {c : Which} (h : u.Told a j o c) : Tile u.rows (c.word u a) ∧ u.seat a c ≤ ones u.rows (c.word u a) ∧ (u.seat a c = ones u.rows (c.word u a) ↔ c = .mix ∨ c = .norm) ∧ (c.word u a < 16384 ↔ c.low = true) := by
  have hr := f.rows
  have ht : (u.rows + 63) / 64 ≤ 16384 := by omega
  cases h with
  | mix h => unfold tiles at h; simp only [Which.word, Tile, seat, Which.low, true_or, le_refl, true_and, iff_true]; simp; omega
  | norm h => unfold tiles at h; simp only [Which.word, Tile, seat, Which.low, or_true, le_refl, true_and, iff_true]; omega
  | mixR i h =>
    unfold mixes at h
    simp only [Which.word, Tile, seat, ones_high, Which.low, reduceCtorEq, or_false, iff_false]
    generalize u.head + 113664 * i = g at *
    omega
  | normR i h =>
    unfold norms tasks at h
    have hg : (u.head + 113664 * i) / 24 < 16384 := by omega
    simp only [Which.word, Tile, seat, ones_low hg, Which.low, reduceCtorEq, or_false, iff_false, iff_true]
    generalize u.head + 113664 * i = g at *
    omega
  | toNorm s h _ _ ha =>
    have h := split_lt f h
    rw [← ha] at h; unfold tiles at h
    have hg : a.d / 20 < 16384 := by omega
    simp only [Which.word, Tile, seat, ones_low hg, Which.low, reduceCtorEq, or_false, iff_false, iff_true]; omega
  | toMix s h _ _ ha =>
    have h := split_lt f h
    rw [← ha] at h; unfold tiles at h
    simp only [Which.word, Tile, seat, ones_high, Which.low, reduceCtorEq, or_false, iff_false]; omega

/-- **A seat has one adder.** -/
theorem Told.one {u' : Who} (f : u.Fits) (f' : u'.Fits) (M : Fellows u u') {a a' : Spot} {j j' o o' : Nat} {c c' : Which} (h : u.Told a j o c) (h' : u'.Told a' j' o' c') (hm : c.word u a = c'.word u' a') (hp : u.seat a c = u'.seat a' c') :
    u.b = u'.b ∧ u.w = u'.w ∧ u.l = u'.l ∧ j = j' ∧ o = o' ∧ c = c' := by
  have h1 := h.tile f; have h1' := h'.tile f'
  have hb := f.b; have hw := f.w; have hl := f.l; have hr := f.rows
  have hb' := f'.b; have hw' := f'.w; have hl' := f'.l
  have hc : (c = .mix ∨ c = .norm) ↔ (c' = .mix ∨ c' = .norm) := by rw [← h1.2.2.1, ← h1'.2.2.1, hm, hp, M.rows]
  have lo : c.low = c'.low := by rw [Bool.eq_iff_iff, ← h1.2.2.2, ← h1'.2.2.2, hm]
  have hd : u.head = u'.head → u.b = u'.b ∧ u.w = u'.w ∧ u.l = u'.l := by unfold head tid; omega
  have hh : u.head < 113664 ∧ u'.head < 113664 := by unfold head tid; omega
  have sh : u.head = u'.head → u.shares u.norms = u'.shares u'.norms := fun e => by unfold shares norms tasks; rw [e, M.rows]
  have dd : a.d = a'.d → u.w = u'.w → u.el = true → u'.el = true → ∀ s s', a.d = u.b + 148 * s → a'.d = u'.b + 148 * s' → u.b = u'.b ∧ u.w = u'.w ∧ u.l = u'.l ∧ s = s' ∧ u.last s = u'.last s' := fun h0 h1 h2 h3 s s' h4 h5 => by
    have h6 : u.b = u'.b ∧ s = s' := by omega
    obtain ⟨h6, rfl⟩ := h6
    exact ⟨h6, h1, M.el h6 h1 h2 h3, rfl, by unfold last splits tiles; rw [h6, M.rows]⟩
  cases h <;> cases h' <;> simp only [Which.low, reduceCtorEq] at lo <;> simp only [reduceCtorEq, or_false, false_or, or_self, true_iff, iff_true, iff_false, not_true_eq_false, not_false_eq_true] at hc <;> simp only [Which.word, seat] at hm hp
  case mix.mix => obtain ⟨h2, h3, h4⟩ := hd (by omega); exact ⟨h2, h3, h4, rfl, rfl, rfl⟩
  case norm.norm => obtain ⟨h2, h3, h4⟩ := hd (by omega); exact ⟨h2, h3, h4, rfl, rfl, rfl⟩
  case mixR.mixR i h i' h' =>
    have : u.head = u'.head ∧ i = i' := by omega
    obtain ⟨h5, rfl⟩ := this
    obtain ⟨h2, h3, h4⟩ := hd h5; exact ⟨h2, h3, h4, rfl, rfl, rfl⟩
  case normR.normR i h b hb i' h' b' hb' =>
    have : u.head = u'.head ∧ i = i' := by omega
    obtain ⟨h5, rfl⟩ := this
    obtain rfl : b = b' := by rw [hb, hb', sh h5]
    obtain ⟨h2, h3, h4⟩ := hd h5; exact ⟨h2, h3, h4, rfl, rfl, rfl⟩
  case toNorm.toNorm s hs hw he ha s' hs' hw' he' ha' =>
    obtain ⟨h2, h3, h4, rfl, h5⟩ := dd (by omega) (by omega) he he' _ _ ha ha'
    exact ⟨h2, h3, h4, rfl, by rw [h5], rfl⟩
  case toMix.toMix s hs hw he ha s' hs' hw' he' ha' =>
    obtain ⟨h2, h3, h4, rfl, h5⟩ := dd (by omega) (by omega) he he' _ _ ha ha'
    exact ⟨h2, h3, h4, rfl, by rw [h4], rfl⟩
  all_goals (exfalso; omega)

/-- **Every seat has an adder.** -/
theorem seat_there {rows m p : Nat} (hr : 1 ≤ rows ∧ rows ≤ 2 ^ 20) (hm : Tile rows m) (hp : p ≤ ones rows m) :
    ∃ b < 148, ∃ w < 24, (∃ l < 32, ∀ u : Who, u.rows = rows → u.b = b → u.w = w → u.l = l → ∃ a j o c, u.Told a j o c ∧ c.word u a = m ∧ u.seat a c = p) ∨
      ∀ u : Who, u.rows = rows → u.b = b → u.w = w → u.el = true → ∃ a j o c, u.Told a j o c ∧ c.word u a = m ∧ u.seat a c = p := by
  obtain ⟨h1, h2⟩ := hm
  have ht : (rows + 63) / 64 ≤ 16384 := by omega
  -- a thread by its number
  have thread : ∀ h < 113664, (∀ u : Who, u.rows = rows → u.head = h → ∃ a j o c, u.Told a j o c ∧ c.word u a = m ∧ u.seat a c = p) →
      ∃ b < 148, ∃ w < 24, (∃ l < 32, ∀ u : Who, u.rows = rows → u.b = b → u.w = w → u.l = l → ∃ a j o c, u.Told a j o c ∧ c.word u a = m ∧ u.seat a c = p) ∨
      ∀ u : Who, u.rows = rows → u.b = b → u.w = w → u.el = true → ∃ a j o c, u.Told a j o c ∧ c.word u a = m ∧ u.seat a c = p := fun h hh k =>
    ⟨h % 148, Nat.mod_lt _ (by omega), h / 148 / 32, by omega, .inl ⟨h / 148 % 32, Nat.mod_lt _ (by omega), fun u e1 e2 e3 e4 => k u e1 (by unfold head tid; omega)⟩⟩
  have split : ∀ {d}, d < 20 * ((rows + 63) / 64) → ∀ u : Who, u.rows = rows → u.b = d % 148 → d / 148 < u.splits ∧ d = u.b + 148 * (d / 148) := fun h u e1 e2 => by unfold splits tiles; rw [e1]; omega
  let a (d : Nat) : Spot := ⟨⟨d, 0, 0, 0⟩, 0⟩
  by_cases lo : m < 16384
  · rw [ones_low lo] at hp
    by_cases h3 : p < 20
    · refine ⟨(20 * m + p) % 148, by omega, 3, by omega, .inr fun u e1 e2 e3 e4 => ?_⟩
      obtain ⟨h4, h5⟩ := split (d := 20 * m + p) (by omega) u e1 e2
      exact ⟨a (20 * m + p), _, _, _, .toNorm _ h4 e3 e4 h5, by simp only [Which.word, a]; omega, by simp only [seat, a]; omega⟩
    by_cases h4 : p = ones rows m
    · refine thread m (by omega) fun u e1 e2 => ⟨a 0, _, _, _, .norm (by unfold tiles; omega), e2, by simp only [seat]; rw [e1, e2, h4]⟩
    · rw [ones_low lo] at h4
      refine thread ((24 * m + (p - 20)) % 113664) (by omega) fun u e1 e2 => ⟨a 0, _, _, _, .normR ((24 * m + (p - 20)) / 113664) (by unfold norms tasks; omega) _ rfl, ?_, ?_⟩ <;> simp only [Which.word, seat] <;> omega
  · obtain ⟨t, rfl⟩ : ∃ t, m = 16384 + t := ⟨m - 16384, by omega⟩
    rw [ones_high] at hp
    by_cases h3 : p < 20
    · refine ⟨(20 * t + p) % 148, by omega, 12, by omega, .inr fun u e1 e2 e3 e4 => ?_⟩
      obtain ⟨h4, h5⟩ := split (d := 20 * t + p) (by omega) u e1 e2
      exact ⟨a (20 * t + p), _, _, _, .toMix _ h4 e3 e4 h5, by simp only [Which.word, a]; omega, by simp only [seat, a]; omega⟩
    by_cases h4 : p = ones rows (16384 + t)
    · refine thread t (by omega) fun u e1 e2 => ⟨a 0, _, _, _, .mix (by unfold tiles; omega), by simp only [Which.word]; rw [e2], by simp only [seat]; rw [e1, e2, h4]⟩
    · rw [ones_high] at h4
      refine thread ((16 * t + (p - 20)) % 113664) (by omega) fun u e1 e2 => ⟨a 0, _, _, _, .mixR ((16 * t + (p - 20)) / 113664) (by unfold mixes; omega), ?_, ?_⟩ <;> simp only [Which.word, seat] <;> omega
end Who
end Lachesis.MegaMhc
