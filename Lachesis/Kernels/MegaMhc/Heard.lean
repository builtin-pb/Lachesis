import Kernels.MegaMhc.Mates
import Kernels.MegaMhc.Static

/-! # What a leg hears

The numbers that a leg takes on trust are these: whether the warp elects its lane, words of the parameters, its warp's number and its ticket from lane 0, and the first column of the block's Tensor Memory. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- What a leg's name says of the lane: whether the warp elects it. -/
def Tag.el : Tag → Option Bool
  | first w el => bif Nat.blt w 3 then some el else none
  | go r v => bif Nat.blt r 2 then some (Nat.blt v 2) else bif Nat.beq r 3 && Nat.blt v 2 then some (Nat.beq v 0) else none
  | res .. | fn _ => some true
  | mulK el .. | mulE el .. | coef el .. | postP _ el _ | postK _ el .. | postE _ el .. => some el
  | drain _ el .. => some el
  | _ => none

/-- That an item is where a leg hears what it owes. -/
noncomputable def Item.tells (el : Option Bool) (it : Item) (w : Owe) : Bool := it.on.isNone && match (lines it.pc).2, it.args, w with
  | .ld .weak (.sp .param) n ds _, [.lit a], .same (.var x) (.var v) =>
    (List.range ds.length).any fun k => Nat.beq x (1000 + 8 * it.o + k) && Nat.ble 200 v && Nat.blt v 1000 && Nat.beq (parAt v) (a + k * n) && Nat.beq (parSize v) n &&
      Nat.beq (a % (n * ds.length)) 0 && Nat.beq (8 % (n * ds.length)) 0 && decide ds.Nodup && decide (Inside a (n * ds.length)) && decide (Inside (a + k * n) n) && Nat.blt k 8
  | .elect d p _, [.lit n], .same (.var x) (.lit y) => Nat.beq x (1000 + 8 * it.o + 1) && Nat.beq (n % 2 ^ 32) full && !Nat.beq d p && el.any fun b => Nat.beq y (bif b then 1 else 0)
  | .shfl .idx d p _ _ _ _, [t, .lit b, .lit c, .lit n], .same (.var x) (.var v) => Nat.beq x (1000 + 8 * it.o) && Nat.beq (n % 2 ^ 32) full && !Nat.beq d p && Nat.beq b 0 && Nat.beq c 31 &&
      (Nat.beq v 3 && Nat.beq it.pc 12 && decide (t = .binary (.shr 32 false) (.var 0) (.lit 5)) || Nat.beq v 15 && Nat.beq it.pc 3911)
  | .ld .weak (.sp .shared) 4 ds _, [.lit a], .same (.var x) (.var 4) => Nat.beq x (1000 + 8 * it.o) && Nat.beq it.pc 466 && Nat.beq a (1024 + 226584) && Nat.beq ds.length 1
  | _, _, _ => false

set_option maxRecDepth 100000 in
private theorem heard_all : (Tag.all.all fun t => t.log.owes.all fun w => !w.2.heard || t.log.items.any fun it => Nat.beq it.o w.1 && it.tells t.el w.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem at_12 : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 12 || it.on.isNone && decide (it.args = [.binary (.shr 32 false) (.var 0) (.lit 5), .lit 0, .lit 31, .lit full])) = true := by decide +kernel
theorem Tag.warp_item {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) (hp : it.pc = 12) : it.on = none ∧ it.args = [.binary (.shr 32 false) (.var 0) (.lit 5), .lit 0, .lit 31, .lit full] := by
  have := List.all_eq_true.1 (List.all_eq_true.1 at_12 t (mem_all t h)) it hi
  rwa [hp, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at this

private theorem at_3911 : (Tag.all.all fun t => t.sites.tail.all fun p => !Nat.beq p 3911) = true := by decide +kernel
theorem Tag.ticket_site {t : Tag} (h : t.ok = true) {n : Nat} (hn : t.sites[n]? = some 3911) : n = 0 ∧ t.sites.head? = some 3911 := by
  have := List.all_eq_true.1 at_3911 t (mem_all t h)
  cases n with
  | zero => exact ⟨rfl, by rwa [List.head?_eq_getElem?]⟩
  | succ n =>
    have := List.all_eq_true.1 this 3911 (List.mem_of_getElem? (by rwa [List.getElem?_tail]))
    simp at this

theorem Tag.heard {t : Tag} (h : t.ok = true) {w : Nat × Owe} (hw : w ∈ t.log.owes) (hh : w.2.heard = true) : ∃ it ∈ t.log.items, it.o = w.1 ∧ it.tells t.el w.2 = true := by
  have := List.all_eq_true.1 (List.all_eq_true.1 heard_all t (mem_all t h)) w hw
  rw [hh, Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨it, h1, h2⟩ := this
  rw [Bool.and_eq_true, Nat.beq_eq] at h2
  exact ⟨it, h1, h2⟩

/-- A leg's name says of the lane what is so. -/
theorem Who.el_ok {u : Who} {j : Nat} {x : Tag × Spot} (h : u.sched j = some x) {b : Bool} (hb : x.1.el = some b) : b = u.el := by
  unfold sched at h
  split at h
  · cases h
    unfold early at hb
    split at hb <;> try cases hb
    · change (bif Nat.blt (min u.w 4) 3 then some _ else none) = _ at hb
      by_cases h3 : u.w < 3
      · rw [ite_eq_left h3, show Nat.blt (min u.w 4) 3 = true from Nat.blt_eq.mpr (by omega)] at hb; cases hb; rfl
      · rw [show Nat.blt (min u.w 4) 3 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega] at hb; cases hb
    · unfold goes at hb
      split at hb
      · next h0 =>
        have : Nat.blt u.w 2 = true := Nat.blt_eq.mpr (by omega)
        simp only [Tag.el, this, Bool.cond_true, Option.some.injEq] at hb
        cases he : u.el <;> simp only [he, ite_true] at hb <;> subst hb
        · rfl
        · split <;> rfl
      split at hb
      · split at hb <;> cases hb
      split at hb
      · split at hb
        · cases hb
        · cases he : u.el <;> simp only [he, ite_true] at hb <;> cases hb <;> rfl
      have no : ∀ {r v}, 3 < r → (Tag.go r v).el = none := fun {r v} hr => by
        simp only [Tag.el, show Nat.blt r 2 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega, show Nat.beq r 3 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega]; rfl
      (repeat' split at hb) <;> (rw [no (by omega)] at hb; cases hb)
  split at h
  · cases h
    next h1 =>
    unfold turns at h1
    unfold turn at hb
    split at hb
    · next h0 => rw [ite_eq_left (.inl h0)] at h1; cases hb; split at h1 <;> [exact (‹u.el = true›).symm; omega]
    split at hb
    · next h0 => rw [ite_eq_left (.inr h0)] at h1; cases hb; split at h1 <;> [exact (‹u.el = true›).symm; omega]
    (repeat' split at hb) <;> first | (cases hb; rfl) | (dsimp only at hb; (repeat' split at hb) <;> cases hb)
  · have : ∀ {n y}, u.gate n = some y → y.1.el = none := by
      intro n y hy
      cases n with
      | zero => cases hy; dsimp only; split <;> rfl
      | succ n =>
        simp only [gate, round] at hy
        (repeat' split at hy) <;> cases hy <;> first | rfl | (dsimp only; split <;> rfl)
    unfold tail at h
    split at h
    · (repeat' split at h) <;> cases h <;> first | cases hb | (dsimp only at hb; split at hb <;> cases hb)
    split at h
    · split at h
      · cases h; cases hb
      · rw [this h] at hb; cases hb
    · rw [this h] at hb; cases hb
end Lachesis.MegaMhc
