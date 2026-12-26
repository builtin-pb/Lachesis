import Kernels.MegaMoeEightGpus.Table

/-! # The check of the banks, and what a thread's registers hold

`scan` runs a block's lines on its bank. A register that a way may leave unset is read only behind a jump that says that it is set: no line has to be believed (`edgeOk`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow

def owns (B : Cut) (v : Nat) : Bool := Nat.ble B.lo v && Nat.blt v B.hi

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

/-- The value `u` that a way brings is the one that the block says: the same, or a number of the block's own. -/
def takes (B : Cut) (u : Term) : Term → Bool
  | .var v => owns B v || sameT u (.var v)
  | t => sameT u t

def sameL (a b : Lit) : Bool := sameT a.1 b.1 && (a.2 == b.2)

def find : May → Nat → Option (Term × Lit)
  | [], _ => none
  | (x, t, l) :: m, r => bif Nat.beq x r then some (t, l) else find m r

/-- The register whose number of its own a block's `v` is. -/
def regOf (v : Nat) : Bk → Option Nat
  | [] => none
  | (x, .var w) :: b => bif Nat.beq v w then some x else regOf v b
  | _ :: b => regOf v b

/-- A term of the block's in the numbers of a way into it. -/
def pull (B : Cut) (b : Bk) : Term → Option Term
  | .lit n => some (.lit n)
  | .var v => bif owns B v then (regOf v B.all).bind (look b) else some (.var v)
  | .unary o x => (pull B b x).map (.unary o)
  | .binary o x y => (pull B b x).bind fun x => (pull B b y).map (.binary o x)
  | .ternary o x y z => (pull B b x).bind fun x => (pull B b y).bind fun y => (pull B b z).map (.ternary o x y)
  | .part x l w => (pull B b x).map (.part · l w)
  | .disp x w k => (pull B b x).map (.disp · w k)

/-- A literal that does not hold: a number says so, or what the jump's way says, `f`. -/
def never (f : Option Lit) (l : Lit) : Bool := match l.1 with
  | .lit n => (!Nat.beq n 0) != l.2
  | t => f.any fun g => sameT g.1 t && (g.2 != l.2)

/-- What a way into a block must bring: its registers, those that may be unset (`m`) only where their literal is what the jump says; and of those that the block says may be unset, that they are set where the block's literal holds. -/
def edgeOk (b : Bk) (m : May) (f : Option Lit) (B : Cut) : Bool :=
  (B.bank.all fun (x, t) => match look b x with
    | some u => takes B u t
    | none => match find m x with
      | some (u, l) => takes B u t && f.any (sameL · l)
      | none => false) &&
  B.may.all fun (x, t, l) => match look b x with
    | some u => takes B u t
    | none => match (pull B b l.1).map fun u => Lit.norm (u, l.2) with
      | none => false
      | some l' => match find m x with
        | some (u, k) => takes B u t && (never f l' || sameL l' k)
        | none => takes B (.lit 0) t && never f l' && match t with | .var _ => true | _ => false

def scan (m : May) : Nat → Nat → Bk → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, p, b, stop => Nat.ble p stop && Nat.blt p len && lineOk p b &&
    let b' := evolve p b
    (Warp.succs p (line p).1 (line p).2).all fun q => match cutOf q with
      | some B => Nat.blt q len && edgeOk b' m ((fact p q b).map Lit.norm) B
      | none => Nat.beq q (p + 1) && scan m f q b' stop

def cutOk (B : Cut) : Bool :=
  Nat.ble 100000 B.lo && Nat.ble (ans B.stop 8) B.lo &&
  (B.all.all fun (x, t) => t.avoids (ans B.pc 0) (ans B.stop 8) && match t with
    | .var v => bif owns B v then (match regOf v B.all with | some y => Nat.beq x y | none => false) else true
    | t => t.avoids B.lo B.hi) &&
  (B.may.all fun (_, _, l) => l.1.avoids (ans B.pc 0) (ans B.stop 8)) &&
  scan B.may 400 B.pc B.bank B.stop

def headOk (p : Nat) : Bool := match cutOf p with
  | some B => Nat.beq B.pc p && cutOk B
  | none => false

set_option maxRecDepth 100000

theorem heads0 : ((headList.drop 0).take 10).all headOk = true := by decide +kernel
theorem heads1 : ((headList.drop 10).take 10).all headOk = true := by decide +kernel
theorem heads2 : ((headList.drop 20).take 10).all headOk = true := by decide +kernel
theorem heads3 : ((headList.drop 30).take 10).all headOk = true := by decide +kernel
theorem heads4 : ((headList.drop 40).take 10).all headOk = true := by decide +kernel
theorem heads5 : ((headList.drop 50).take 10).all headOk = true := by decide +kernel
theorem heads6 : ((headList.drop 60).take 10).all headOk = true := by decide +kernel
theorem heads7 : ((headList.drop 70).take 10).all headOk = true := by decide +kernel
theorem heads8 : ((headList.drop 80).take 10).all headOk = true := by decide +kernel
theorem heads9 : ((headList.drop 90).take 10).all headOk = true := by decide +kernel
theorem heads10 : ((headList.drop 100).take 10).all headOk = true := by decide +kernel
theorem heads11 : ((headList.drop 110).take 10).all headOk = true := by decide +kernel
theorem heads12 : ((headList.drop 120).take 10).all headOk = true := by decide +kernel
theorem heads13 : ((headList.drop 130).take 10).all headOk = true := by decide +kernel
theorem heads14 : ((headList.drop 140).take 10).all headOk = true := by decide +kernel
theorem heads15 : ((headList.drop 150).take 10).all headOk = true := by decide +kernel
theorem heads16 : ((headList.drop 160).take 10).all headOk = true := by decide +kernel
theorem heads17 : ((headList.drop 170).take 10).all headOk = true := by decide +kernel
theorem heads18 : ((headList.drop 180).take 10).all headOk = true := by decide +kernel
theorem heads19 : ((headList.drop 190).take 10).all headOk = true := by decide +kernel
theorem heads20 : ((headList.drop 200).take 10).all headOk = true := by decide +kernel
theorem heads21 : ((headList.drop 210).take 10).all headOk = true := by decide +kernel
theorem heads22 : ((headList.drop 220).take 10).all headOk = true := by decide +kernel
theorem heads23 : ((headList.drop 230).take 10).all headOk = true := by decide +kernel
theorem heads24 : ((headList.drop 240).take 10).all headOk = true := by decide +kernel
theorem heads25 : ((headList.drop 250).take 10).all headOk = true := by decide +kernel
theorem heads26 : ((headList.drop 260).take 10).all headOk = true := by decide +kernel
theorem heads27 : ((headList.drop 270).take 10).all headOk = true := by decide +kernel
theorem heads28 : ((headList.drop 280).take 10).all headOk = true := by decide +kernel

theorem heads_ok : ∀ p ∈ headList, headOk p = true := by
  have e : headList = (List.range 29).flatMap fun j => (headList.drop (10 * j)).take 10 := by decide +kernel
  intro p hp
  rw [e] at hp
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.1 hp
  have : ∀ j < 29, ((headList.drop (10 * j)).take 10).all headOk = true := by
    intro j hj
    interval_cases j
    exacts [heads0, heads1, heads2, heads3, heads4, heads5, heads6, heads7, heads8, heads9, heads10, heads11, heads12, heads13, heads14, heads15, heads16, heads17, heads18, heads19, heads20, heads21, heads22, heads23, heads24, heads25, heads26, heads27, heads28]
  exact List.all_eq_true.1 (this j (List.mem_range.1 hj)) p hp

theorem heads_all : ((List.range len).all fun q => (cutOf q).isNone || headList.contains q) = true := by decide +kernel

theorem head_ok {q : Nat} {B : Cut} (hq : q < len) (h : cutOf q = some B) : B.pc = q ∧ cutOk B = true := by
  have h1 := List.all_eq_true.1 heads_all q (List.mem_range.2 hq)
  rw [h] at h1
  have h2 := heads_ok q (by simpa using h1)
  simpa [headOk, h, beq_dec] using h2

end Lachesis.MegaMoeEightGpus
