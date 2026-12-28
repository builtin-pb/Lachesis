import Kernels.MegaMhc.Hands

/-! # Where in its leg a slot is used

`within` checks that an item with a place in a slot comes after the wait that opens the slot, or `tcgen05`'s after-fence behind it, and before what completes the use; `lined` that the leg has these lines. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- The leg that the elected lane of the warp does meanwhile, `h` its half. -/
def Tag.led (h : Bool) : Tag → Tag
  | postP g _ q => postP g true q
  | postK g _ q k => postK g true q k
  | postE g _ q _ last => postE g true q h last
  | drain w12 _ q _ last => drain w12 true q h last
  | coef _ last q => coef true last q
  | t => t
theorem turnTag_led {w : Nat} {el h h' last : Bool} {c : Nat} (hw : 3 ≤ w) : turnTag w true h' last c = (turnTag w el h last c).led h' := by
  unfold turnTag
  simp only [show ¬w = 0 by omega, show ¬w = 1 by omega, show ¬w = 2 by omega, ite_false]
  (repeat' split) <;> rfl

/-- The offsets of Post's turn `r` of a hidden block: its after-fence, the wait for its stores and the before-fence, and of a step `r` of the products: its after-fence and its commit. -/
def aIn (g r : Nat) : Nat := (if g = 0 then [57, 240, 418, 593] else [58, 242, 420, 595]).getD r 0
def aOut (g r : Nat) : Nat := (if g = 0 then [202, 380, 556, 733] else [204, 382, 558, 735]).getD r 0
def aWait (g r : Nat) : Nat := (if g = 0 then [199, 377, 554, 731] else [201, 379, 556, 733]).getD r 0
def aDone (g r : Nat) : Nat := (if g = 0 then [200, 378, 555, 732] else [202, 380, 557, 734]).getD r 0
def mIn (r : Nat) : Nat := [13, 105, 197, 289, 381, 473, 566, 659].getD r 0
def mOut (r : Nat) : Nat := [99, 191, 283, 375, 467, 560, 653, 746].getD r 0
/-- Warp 3's commit of the group of its copies of hidden block `k`, and the wait for them. -/
def saveA (last : Bool) (k : Nat) : Nat := if k < 3 then 58 + 60 * k else if last then 238 else 251
def saveB (last : Bool) (k : Nat) : Nat := if k < 3 then 60 + 60 * k else if last then 240 else 272
/-- The barrier of the warp past a use: the loads of the sums or, `tc`, of the Tensor Memory. -/
def Tag.barrier (tc : Bool) : Tag → Nat
  | postP .. => 31
  | postK g _ _ _ => 734 + 2 * g
  | postE _ _ _ h _ => if h then 28 else 39
  | drain _ el _ h _ => if tc then 55 else if h then (if el then 72 else 70) else if el then 87 else 85
  | coef el last _ => if el then if last then 286 else 318 else if last then 178 else 191
  | _ => 0
/-- The elected lane's proxy fence, behind it. -/
def Tag.fence : Tag → Nat
  | postP .. => 40
  | postK g _ _ _ => 742 + 2 * g
  | _ => 0
noncomputable def meeting (t : Tag) (tc : Bool) : Bool := [true, false].all fun h => (t.led h).has .pull ((t.led h).barrier tc) && Nat.ble (t.met (t.barrier tc)) ((t.led h).met ((t.led h).barrier tc))
/-- The lines that a leg has for its slots. -/
noncomputable def lined (t : Tag) : Bool := match t with
  | .coef el last _ => meeting t false && (!el || (List.range 4).all fun k => t.has .group (saveA last k) && t.has .done (saveB last k))
  | .postK g _ _ _ => meeting t false && [true, false].all (fun h => (t.led h).has .proxy t.fence) && (List.range 4).all fun r => t.has .after (aIn g r) && t.has (.tc true) (aWait g r) && t.has .before (aDone g r)
  | .mulK true _ _ => t.has .after 8 && (List.range 8).all fun r => t.has .after (mIn r)
  | .postP .. => meeting t false && [true, false].all fun h => (t.led h).has .proxy t.fence
  | .postE .. => meeting t false
  | .drain .. => meeting t false && meeting t true && t.has .after 21 && t.has (.tc false) 29 && t.has .before 54 && t.stops.all fun it => !Nat.beq it.o 54
  | _ => true
def within (t : Tag) (o : Nat) (p : Place) : Bool := match t, p with
  | .res .., .fill _ _ q _ => Nat.ble (18 + 30 * ((q - 226304) / 8)) o && Nat.ble o (31 + 30 * ((q - 226304) / 8))
  | .fn _, .fill _ _ _ (.wt k _) => Nat.ble (18 + 29 * k) o && Nat.ble o (30 + 29 * k)
  | .coef true last _, .fill .. => !last && Nat.ble 225 o && Nat.ble o 271
  | .coef true last _, .save _ _ (.big k _) => Nat.ble (30 + 60 * k) o && Nat.blt o (saveA last k)
  | .postK .., .sm _ 4 _ _ => Nat.ble 10 o && Nat.blt o (t.barrier false)
  | .postK g _ _ _, .tcSt m => (List.range 4).any fun r => Nat.beq (2 * (r % 2) + g) m && Nat.blt (aIn g r) o && Nat.blt o (aWait g r)
  | .mulK true _ _, .mma _ n _ _ _ => (List.range 8).any fun r => Nat.beq (r % 4) (n / 4) && Nat.blt (mIn r) o && Nat.blt o (mOut r)
  | .postP .., .sm _ 16 _ _ => Nat.ble 6 o && Nat.blt o (t.barrier false)
  | .postE .., .sm true 4 _ .sum => Nat.ble 7 o && Nat.blt o (t.barrier false)
  | .drain _ el _ _ _, .sm false 4 _ .drain => Nat.ble (if el then 71 else 69) o && Nat.blt o (t.barrier false)
  | .drain .., .tcLd .. => Nat.blt 21 o && Nat.blt o 29
  | .coef el last _, .sm false 4 _ .lane => Nat.ble (if el then if last then 260 else 292 else if last then 152 else 165) o && Nat.blt o (t.barrier false)
  | _, _ => true
set_option maxRecDepth 100000
private theorem lined_all : (Tag.all.all lined) = true := by decide +kernel
theorem lined_at {t : Tag} (h : t.ok = true) : lined t = true := List.all_eq_true.1 lined_all t (Tag.mem_all t h)
private theorem within_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some p => within t it.o p | none => true) = true := by decide +kernel
theorem within_at {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {p : Place} (hp : it.place = some p) : within t it.o p = true := by
  have := List.all_eq_true.1 (List.all_eq_true.1 within_all t (Tag.mem_all t h)) it hi
  rwa [hp] at this
theorem Tag.met_grows (t : Tag) {m n : Nat} (h : m ≤ n) : t.met m ≤ t.met n := by
  unfold Tag.met
  refine List.Sublist.length_le (List.monotone_filter_right _ fun it h' => ?_)
  rw [Nat.blt_eq] at h' ⊢; omega
theorem meeting_at {t : Tag} {tc : Bool} (h : meeting t tc = true) (h' : Bool) {o : Nat} (ho : o ≤ t.barrier tc) : (t.led h').has .pull ((t.led h').barrier tc) = true ∧ t.met o ≤ (t.led h').met ((t.led h').barrier tc) := by
  have := List.all_eq_true.1 h h' (by cases h' <;> simp)
  rw [Bool.and_eq_true, Nat.ble_eq] at this
  exact ⟨this.1, (t.met_grows ho).trans this.2⟩

/-- A copy's item is the mark of its signal; and what has a place that this file is about is no meeting. -/
private theorem fills_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.fill b _ q _) => t.marks.contains ⟨it.o, 1024 + q, .cp b.box⟩ | some (.sm _ n _ _) => Nat.beq n 8 || !it.stop | _ => true) = true := by decide +kernel
theorem fill_mark {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {b : Buf} {o q : Nat} {a : Box} (hp : it.place = some (.fill b o q a)) : (⟨it.o, 1024 + q, .cp b.box⟩ : Mark) ∈ t.marks := by
  have := List.all_eq_true.1 (List.all_eq_true.1 fills_all t (Tag.mem_all t h)) it hi
  rw [hp] at this; exact List.contains_iff_mem.1 this
theorem sm_still {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {st : Bool} {n o : Nat} {r : Rel} (hp : it.place = some (.sm st n o r)) (hn : n ≠ 8) : it.stop = false := by
  have := List.all_eq_true.1 (List.all_eq_true.1 fills_all t (Tag.mem_all t h)) it hi
  rw [hp] at this; simpa [hn] using this
end Lachesis.MegaMhc
