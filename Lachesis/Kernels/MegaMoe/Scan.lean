import Kernels.MegaMoe.Table

/-! # The check of the banks, and what a thread's registers hold

`scan` runs a block's lines on its bank. -/

namespace Lachesis.MegaMoe
open Front Flow

def own (B : Cut) (v : Nat) : Bool := Nat.ble B.lo v && Nat.blt v B.hi

def sameT : Term → Term → Bool
  | .lit n, .lit m => Nat.beq n m
  | .var i, .var j => Nat.beq i j
  | .unary o x, .unary o' x' => decide (o = o') && sameT x x'
  | .binary o x y, .binary o' x' y' => decide (o = o') && sameT x x' && sameT y y'
  | .ternary o x y z, .ternary o' x' y' z' => decide (o = o') && sameT x x' && sameT y y' && sameT z z'
  | .part x l w, .part x' l' w' => Nat.beq l l' && Nat.beq w w' && sameT x x'
  | .disp x w k, .disp x' w' k' => Nat.beq w w' && decide (k = k') && sameT x x'
  | _, _ => false

theorem sameT_eq : ∀ {t u : Term}, sameT t u = true → t = u := by
  intro t
  induction t with
  | lit | var => intro u h; cases u <;> simp_all [sameT, beq_dec]
  | unary o x ih => intro u h; cases u <;> simp only [sameT, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; rw [h.1, ih h.2]
  | binary o x y i1 i2 => intro u h; cases u <;> simp only [sameT, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; rw [h.1.1, i1 h.1.2, i2 h.2]
  | ternary o x y z i1 i2 i3 => intro u h; cases u <;> simp only [sameT, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; rw [h.1.1.1, i1 h.1.1.2, i2 h.1.2, i3 h.2]
  | part x l w ih => intro u h; cases u <;> simp only [sameT, Bool.false_eq_true, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h; rw [h.1.1, h.1.2, ih h.2]
  | disp x w k ih => intro u h; cases u <;> simp only [sameT, Bool.false_eq_true, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h; rw [h.1.1, h.1.2, ih h.2]

/-- A term without its moves. -/
def strip : Term → Term
  | .unary .mov x => strip x
  | .unary o x => .unary o (strip x)
  | .binary o x y => .binary o (strip x) (strip y)
  | .ternary o x y z => .ternary o (strip x) (strip y) (strip z)
  | .part x a b => .part (strip x) a b
  | .disp x a b => .disp (strip x) a b
  | t => t

theorem strip_eval (ρ : Valuation) : ∀ t : Term, (strip t).eval ρ = t.eval ρ
  | .lit _ => rfl
  | .var _ => rfl
  | .unary o x => by
    unfold strip; split
    · rename_i heq; cases heq; rw [strip_eval ρ]; rfl
    · rename_i heq; cases heq; simp only [Term.eval, strip_eval ρ]
    all_goals first | rfl | (rename_i heq; cases heq)
  | .binary o x y => by simp only [strip, Term.eval, strip_eval ρ]
  | .ternary o x y z => by simp only [strip, Term.eval, strip_eval ρ]
  | .part x a b => by simp only [strip, Term.eval, strip_eval ρ]
  | .disp x a b => by simp only [strip, Term.eval, strip_eval ρ]

/-- What a way into a block must bring. -/
def edgeOk (b : Bk) (B : Cut) : Bool := B.bank.all fun (x, t) => match look b x with
  | none => false
  | some u => match t with
    | .var v => own B v || sameT u (.var v)
    | t => sameT u t

def scan : Nat → Nat → Bk → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, p, b, stop => Nat.ble p stop && Nat.blt p len && lineOk p b &&
    let b' := evolve p b
    (Warp.succs p (line p).1 (line p).2).all fun q => match cutOf q with
      | some B => Nat.blt q len && edgeOk b' B
      | none => Nat.beq q (p + 1) && scan f q b' stop

/-- The register whose number of its own a block's `v` is. -/
def regOf (v : Nat) : Bk → Option Nat
  | [] => none
  | (x, .var w) :: b => bif Nat.beq v w then some x else regOf v b
  | _ :: b => regOf v b

def cutOk (B : Cut) : Bool :=
  Nat.ble 100000 B.lo && Nat.ble (ans B.stop 8) B.lo &&
  (B.bank.all fun (x, t) => t.avoids (ans B.pc 0) (ans B.stop 8) && match t with
    | .var v => bif own B v then (match regOf v B.bank with | some y => Nat.beq x y | none => false) else true
    | t => t.avoids B.lo B.hi) &&
  scan 400 B.pc B.bank B.stop

def headOk (p : Nat) : Bool := match cutOf p with
  | some B => Nat.beq B.pc p && cutOk B
  | none => false

set_option maxRecDepth 100000

theorem heads0 : ((headList.drop 0).take 25).all headOk = true := by decide +kernel
theorem heads1 : ((headList.drop 25).take 25).all headOk = true := by decide +kernel
theorem heads2 : ((headList.drop 50).take 25).all headOk = true := by decide +kernel
theorem heads3 : ((headList.drop 75).take 25).all headOk = true := by decide +kernel
theorem heads4 : ((headList.drop 100).take 25).all headOk = true := by decide +kernel
theorem heads5 : ((headList.drop 125).take 25).all headOk = true := by decide +kernel
theorem heads6 : ((headList.drop 150).take 25).all headOk = true := by decide +kernel
theorem heads7 : ((headList.drop 175).take 25).all headOk = true := by decide +kernel
theorem heads8 : ((headList.drop 200).take 25).all headOk = true := by decide +kernel
theorem heads9 : ((headList.drop 225).take 25).all headOk = true := by decide +kernel

theorem heads_ok : ∀ p ∈ headList, headOk p = true := by
  have e : headList = (List.range 10).flatMap fun j => (headList.drop (25 * j)).take 25 := by decide +kernel
  intro p hp
  rw [e] at hp
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.1 hp
  have : ∀ j < 10, ((headList.drop (25 * j)).take 25).all headOk = true := by
    intro j hj
    interval_cases j
    exacts [heads0, heads1, heads2, heads3, heads4, heads5, heads6, heads7, heads8, heads9]
  exact List.all_eq_true.1 (this j (List.mem_range.1 hj)) p hp

theorem heads_all : ((List.range len).all fun q => (cutOf q).isNone || headList.contains q) = true := by decide +kernel

theorem head_ok {q : Nat} {B : Cut} (hq : q < len) (h : cutOf q = some B) : B.pc = q ∧ cutOk B = true := by
  have h1 := List.all_eq_true.1 heads_all q (List.mem_range.2 hq)
  rw [h] at h1
  have h2 := heads_ok q (by simpa using h1)
  simpa [headOk, h, beq_dec] using h2

end Lachesis.MegaMoe
