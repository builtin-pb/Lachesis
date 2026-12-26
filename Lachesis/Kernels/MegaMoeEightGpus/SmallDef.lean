import Kernels.MegaMoeEightGpus.Loop

/-!
# Numbers of few values

Slots, phases and small counts take few values whatever a thread is told. `allOver` tries them all, with a thread's warp, rank and lane, so what follows for an address is found by trying. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

/-- The numbers of lane `l` of warp `w` of the block of rank `r`. -/
def laneNums (w r l : Nat) : Nat → Nat := fun v =>
  bif Nat.beq v 0 then r else bif Nat.beq v 1 then 32 * w + l else bif Nat.beq v 2 then l else bif Nat.beq v 4 then r * 2 ^ 24 else bif Nat.beq v 284 then w else 0

def isBase (v : Nat) : Bool := Nat.blt v 3 || Nat.beq v 4 || Nat.beq v 284

def put (v x : Nat) (σ : Nat → Nat) : Nat → Nat := fun u => bif Nat.beq u v then x else σ u

/-- All values of the numbers listed, each up to its bound. -/
def allOver (P : (Nat → Nat) → Bool) : List (Nat × Nat) → (Nat → Nat) → Bool
  | [], σ => P σ
  | (v, n) :: vs, σ => (List.range (n + 1)).all fun x => allOver P vs (put v x σ)

def varsOf : Term → List Nat → List Nat
  | .lit _, a => a
  | .var v, a => bif isBase v || a.any (Nat.beq v) then a else v :: a
  | .unary _ x, a | .part x _ _, a | .disp x _ _, a => varsOf x a
  | .binary _ x y, a => varsOf x (varsOf y a)
  | .ternary _ x y z, a => varsOf x (varsOf y (varsOf z a))

/-- What a line of arithmetic computes, as a term. -/
def raw (p : Nat) : Option Term := match line p with
  | (none, .alu o _ xs) => bif detOp o then (match xs.mapM (rd (bankAt p)) with
    | some [x] => some (.unary o x)
    | some [x, y] => some (.binary o x y)
    | some [x, y, z] => some (.ternary o x y z)
    | _ => none) else none
  | _ => none

def bounds (sm : Nat → Option Nat) (vs : List Nat) : Option (List (Nat × Nat)) := vs.mapM fun v => (sm v).map (v, ·)

/-- Some role that a line has. -/
def rolesAt (p : Nat) : List Nat := (List.range 32).filter fun j => (roleAt p).testBit j
def usesLane : Term → Bool
  | .lit _ => false
  | .var v => Nat.beq v 1 || Nat.beq v 2
  | .unary _ x | .part x _ _ | .disp x _ _ => usesLane x
  | .binary _ x y => usesLane x || usesLane y
  | .ternary _ x y z => usesLane x || usesLane y || usesLane z

/-- The numbers of few values, each with its greatest: found by trying, checked below. -/
def smalls : List (Nat × Nat) := [(10092, 1), (10148, 5), (10332, 1), (12692, 1), (13108, 5), (14692, 1), (15156, 5), (19076, 1), (19724, 1), (19940, 5), (20636, 1), (20828, 5), (105888, 1), (115360, 1), (115361, 1), (117152, 1), (117154, 1), (117155, 5), (117156, 1), (119968, 5), (119970, 1), (120736, 5), (120737, 1), (121504, 5), (121506, 1), (123296, 1), (123297, 5), (123298, 1), (123299, 1), (125090, 5), (125091, 1), (128161, 5), (128162, 1), (129185, 1), (129188, 5), (129189, 1), (129190, 1), (129442, 5), (129443, 1), (132000, 5), (132001, 1), (133024, 1), (133025, 5), (133026, 1), (133027, 1), (133281, 5), (133282, 1), (134816, 1), (134817, 1), (136352, 1), (136353, 1), (137120, 1), (137124, 1), (141472, 1), (141475, 1), (143008, 1), (143009, 1), (144544, 1), (144546, 1), (164001, 1), (164002, 1), (165392, 1), (165393, 1), (166048, 1), (166161, 1)]
def smallOf (v : Nat) : Option Nat := (smalls.find? fun x => Nat.beq x.1 v).map (·.2)

/-- What holds of a term's value for every thread that may be at line `p`. -/
def tries (p : Nat) (t : Term) (P : (w r l : Nat) → (Nat → Nat) → Nat → Bool) : Bool := match bounds smallOf (varsOf t []) with
  | some vs => (rolesAt p).all fun j => (List.range 32).all fun l => allOver (fun σ => P (j / 2) (j % 2) l σ (t.eval σ)) vs (laneNums (j / 2) (j % 2) l)
  | none => false

/-- A bound of a term's value there. -/
def upTo (p : Nat) (t : Term) (n : Nat) : Bool := match bounds smallOf (varsOf t []) with
  | some vs => (rolesAt p).all fun j => (bif usesLane t then List.range 32 else [0]).all fun l => allOver (fun σ => Nat.ble (t.eval σ) n) vs (laneNums (j / 2) (j % 2) l)
  | none => false

theorem put_eval {σ : Nat → Nat} {v x u : Nat} : put v x σ u = if u = v then x else σ u := by
  simp only [put, beq_dec]; by_cases h : u = v <;> simp [h]

/-- One of the values tried is the one at hand. -/
theorem allOver_ok {P : (Nat → Nat) → Bool} {ρ : Nat → Nat} : ∀ {vs : List (Nat × Nat)} {σ : Nat → Nat}, allOver P vs σ = true → (∀ x ∈ vs, ρ x.1 ≤ x.2) → ∃ τ, P τ = true ∧ (∀ u, u ∈ vs.map (·.1) → τ u = ρ u) ∧ ∀ u, u ∉ vs.map (·.1) → τ u = σ u
  | [], σ, h, _ => ⟨σ, h, by simp, fun _ _ => rfl⟩
  | (v, n) :: vs, σ, h, hb => by
    have h1 := hb (v, n) (List.mem_cons_self ..)
    have h2 := List.all_eq_true.1 h (ρ v) (List.mem_range.2 (by simpa [Nat.lt_succ_iff] using h1))
    obtain ⟨τ, h3, h4, h5⟩ := allOver_ok h2 fun x hx => hb x (List.mem_cons_of_mem _ hx)
    refine ⟨τ, h3, fun u hu => ?_, fun u hu => ?_⟩
    · by_cases hv : u ∈ vs.map (·.1)
      · exact h4 u hv
      · rw [h5 u hv, put_eval]
        rw [List.map_cons, List.mem_cons] at hu
        rw [ite_eq_left (hu.resolve_right hv), hu.resolve_right hv]
    · rw [List.map_cons, List.mem_cons, not_or] at hu
      rw [h5 u hu.2, put_eval, ite_eq_right hu.1]

theorem eval_on {ρ ρ' : Valuation} : ∀ {t : Term} {a : List Nat}, (∀ u, (isBase u = true ∨ u ∈ varsOf t a) → ρ u = ρ' u) → t.eval ρ = t.eval ρ'
  | .lit _, _, _ => rfl
  | .var v, a, h => by
    by_cases hv : isBase v = true ∨ v ∈ varsOf (.var v) a
    · exact h v hv
    · exfalso
      rw [not_or] at hv
      unfold varsOf at hv
      simp only [Bool.eq_false_iff.2 hv.1, Bool.false_or] at hv
      cases ha : a.any (Nat.beq v) with
      | true => obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 ha; rw [Nat.beq_eq] at h2; subst h2; rw [ha] at hv; exact hv.2 h1
      | false => rw [ha] at hv; exact hv.2 (List.mem_cons_self ..)
  | .unary _ x, a, h => by simp only [Term.eval]; rw [eval_on (t := x) (a := a) h]
  | .part x _ _, a, h => by simp only [Term.eval]; rw [eval_on (t := x) (a := a) h]
  | .disp x _ _, a, h => by simp only [Term.eval]; rw [eval_on (t := x) (a := a) h]
  | .binary _ x y, a, h => by
    have mono : ∀ (t : Term) (a : List Nat) u, u ∈ a → u ∈ varsOf t a := mem_varsOf
    simp only [Term.eval]
    rw [eval_on (t := x) (a := varsOf y a) h, eval_on (t := y) (a := a) fun u hu => h u (hu.imp_right fun hu => mono x _ u hu)]
  | .ternary _ x y z, a, h => by
    have mono : ∀ (t : Term) (a : List Nat) u, u ∈ a → u ∈ varsOf t a := mem_varsOf
    simp only [Term.eval]
    rw [eval_on (t := x) (a := varsOf y (varsOf z a)) h, eval_on (t := y) (a := varsOf z a) fun u hu => h u (hu.imp_right fun hu => mono x _ u hu),
      eval_on (t := z) (a := a) fun u hu => h u (hu.imp_right fun hu => mono x _ u (mono y _ u hu))]
where
  mem_varsOf : ∀ (t : Term) (a : List Nat) u, u ∈ a → u ∈ varsOf t a
  | .lit _, _, _, h => h
  | .var v, a, u, h => by unfold varsOf; cases isBase v || a.any (Nat.beq v) <;> [exact List.mem_cons_of_mem _ h; exact h]
  | .unary _ x, a, u, h => mem_varsOf x a u h
  | .part x _ _, a, u, h => mem_varsOf x a u h
  | .disp x _ _, a, u, h => mem_varsOf x a u h
  | .binary _ x y, a, u, h => mem_varsOf x _ u (mem_varsOf y a u h)
  | .ternary _ x y z, a, u, h => mem_varsOf x _ u (mem_varsOf y _ u (mem_varsOf z a u h))

/-- A thread's numbers: its warp, rank and lane, and the small numbers in their bounds. -/
structure Fit (w r l : Nat) (ρ : Valuation) : Prop where
  base : ∀ u, isBase u = true → ρ u = laneNums w r l u
  small : ∀ v n, smallOf v = some n → ρ v ≤ n

theorem bounds_ok {ρ : Valuation} {sm : Nat → Option Nat} (h : ∀ v n, sm v = some n → ρ v ≤ n) : ∀ {us : List Nat} {vs : List (Nat × Nat)}, bounds sm us = some vs → vs.map (·.1) = us ∧ ∀ x ∈ vs, ρ x.1 ≤ x.2
  | [], vs, hb => by cases hb; exact ⟨rfl, by simp⟩
  | u :: us, vs, hb => by
    simp only [bounds, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨_, ⟨n, h1, rfl⟩, ws, h2, rfl⟩ := hb
    obtain ⟨h3, h4⟩ := bounds_ok h h2
    exact ⟨by simp [h3], fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h _ _ h1
      · exact h4 x hx⟩

/-- **What is tried for all holds of the one at hand.** -/
theorem tries_ok {p w r l : Nat} {ρ : Valuation} {t : Term} {P : (w r l : Nat) → (Nat → Nat) → Nat → Bool} (h : tries p t P = true) (hf : Fit w r l ρ) (hr : (roleAt p).testBit (2 * w + r) = true) (h2 : r < 2) (hw : w < 16) (hl : l < 32) :
    ∃ σ, P w r l σ (t.eval ρ) = true ∧ ∀ u, u ∈ varsOf t [] → σ u = ρ u := by
  unfold tries at h
  split at h
  · rename_i vs hb
    obtain ⟨h3, h4⟩ := bounds_ok hf.small hb
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 h (2 * w + r) (List.mem_filter.2 ⟨List.mem_range.2 (by omega), hr⟩)) l (List.mem_range.2 hl)
    rw [show (2 * w + r) / 2 = w by omega, show (2 * w + r) % 2 = r by omega] at h5
    obtain ⟨σ, h6, h7, h8⟩ := allOver_ok h5 h4
    rw [h3] at h7 h8
    refine ⟨σ, ?_, h7⟩
    rw [eval_on (ρ' := σ) (a := []) fun u hu => ?_]; exact h6
    by_cases hv : u ∈ varsOf t []
    · exact (h7 u hv).symm
    · rw [h8 u hv, hf.base u (hu.resolve_right hv)]
  · cases h

theorem eval_lane {ρ ρ' : Valuation} (h : ∀ u, u ≠ 1 → u ≠ 2 → ρ u = ρ' u) : ∀ {t : Term}, usesLane t = false → t.eval ρ = t.eval ρ'
  | .lit _, _ => rfl
  | .var v, hv => by
    simp only [usesLane, Bool.or_eq_false_iff, beq_dec, decide_eq_false_iff_not] at hv
    exact h v hv.1 hv.2
  | .unary _ x, hv => by simp only [Term.eval]; rw [eval_lane h (t := x) hv]
  | .part x _ _, hv => by simp only [Term.eval]; rw [eval_lane h (t := x) hv]
  | .disp x _ _, hv => by simp only [Term.eval]; rw [eval_lane h (t := x) hv]
  | .binary _ x y, hv => by
    simp only [usesLane, Bool.or_eq_false_iff] at hv
    simp only [Term.eval]; rw [eval_lane h hv.1, eval_lane h hv.2]
  | .ternary _ x y z, hv => by
    simp only [usesLane, Bool.or_eq_false_iff] at hv
    simp only [Term.eval]; rw [eval_lane h hv.1.1, eval_lane h hv.1.2, eval_lane h hv.2]

theorem upTo_ok {p w r l n : Nat} {ρ : Valuation} {t : Term} (h : upTo p t n = true) (hf : Fit w r l ρ) (hr : (roleAt p).testBit (2 * w + r) = true) (h2 : r < 2) (hw : w < 16) (hl : l < 32) : t.eval ρ ≤ n := by
  unfold upTo at h
  split at h
  · rename_i vs hb
    obtain ⟨h3, h4⟩ := bounds_ok hf.small hb
    have h5 := List.all_eq_true.1 h (2 * w + r) (List.mem_filter.2 ⟨List.mem_range.2 (by omega), hr⟩)
    rw [show (2 * w + r) / 2 = w by omega, show (2 * w + r) % 2 = r by omega] at h5
    have key : ∀ l', (l' = l ∨ usesLane t = false) → allOver (fun σ => Nat.ble (t.eval σ) n) vs (laneNums w r l') = true → t.eval ρ ≤ n := fun l' hl' h5 => by
      obtain ⟨σ, h6, h7, h8⟩ := allOver_ok h5 h4
      rw [h3] at h7 h8
      rw [ble_dec, decide_eq_true_eq] at h6
      refine le_trans (le_of_eq ?_) h6
      rcases hl' with rfl | hl'
      · refine eval_on (a := []) fun u hu => ?_
        by_cases hv : u ∈ varsOf t []
        · exact (h7 u hv).symm
        · rw [h8 u hv, hf.base u (hu.resolve_right hv)]
      · let ρ0 : Valuation := fun u => if u = 1 ∨ u = 2 then σ u else ρ u
        rw [eval_lane (ρ' := ρ0) (fun u h1 h2 => by simp [ρ0, h1, h2]) hl']
        refine eval_on (a := []) fun u hu => ?_
        by_cases hu12 : u = 1 ∨ u = 2
        · simp [ρ0, hu12]
        · simp only [ρ0, hu12, ite_false]
          by_cases hv : u ∈ varsOf t []
          · exact (h7 u hv).symm
          · rw [h8 u hv, hf.base u (hu.resolve_right hv)]
            simp only [not_or] at hu12
            simp only [laneNums, beq_dec, hu12.1, hu12.2, decide_false, Bool.cond_false]
    cases hu : usesLane t with
    | true => rw [hu, Bool.cond_true] at h5; exact key l (.inl rfl) (List.all_eq_true.1 h5 l (List.mem_range.2 hl))
    | false => rw [hu, Bool.cond_false] at h5; exact key 0 (.inr hu) (by simpa using h5)
  · cases h

/-- Each term that a small number is given is in its bound. -/
def smallOk (v n : Nat) : Bool :=
  bif Nat.blt v 100000 then Nat.ble 100 v && Nat.beq ((v - 100) % 8) 0 && Nat.ble 24 ((v - 100) / 8) && (match raw ((v - 100) / 8) with | some t => upTo ((v - 100) / 8) t n | none => false)
  else match headOfVar v with
    | some q => (predT q).all fun p => Nat.ble 24 p && (match (edge p q).find? fun x => Nat.beq x.1 v with | some (_, some t) => upTo p t n | _ => false)
    | none => false

theorem smalls_ok : (smalls.all fun (v, n) => smallOk v n) = true := by decide +kernel
theorem small_mem {v n : Nat} (h : smallOf v = some n) : (v, n) ∈ smalls := by
  obtain ⟨⟨a, b⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have h2 := List.find?_some h1
  rw [Nat.beq_eq] at h2; subst h2
  exact List.mem_of_find?_eq_some h1

end Lachesis.MegaMoeEightGpus
