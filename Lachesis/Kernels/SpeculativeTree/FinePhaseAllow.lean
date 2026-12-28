import Kernels.SpeculativeTree.FineScanTrace

/-! # Local tests of the replies at scan instructions

A shuffle requires the offers for that line. A barrier only requires
success. A scalar load tests the value in its phase's one active word. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open FinalShared (dynName read write)

variable {S : Launches} {t : S.Thread} {x : Batch} {c : Nat}

def checkOffers (sites : Nat → Option (Nat → Nat)) (other : Record → Prop) (r : Record) :=
  match r.own with
  | (.meet _ o ins :: _) :: _ => r.fails = false ∧ ∀ f, sites o.site = some f → ins = table o.site f
  | _ => other r

theorem checkedOffers {sites : Nat → Option (Nat → Nat)} {other : Record → Prop}
    {m pc : Nat} {f : Nat → Nat} (h : sites pc = some f) :
    OffersAt (S:=S) t m pc f (checkOffers sites other) := by
  constructor
  · intro v u
    change (false = false ∧ ∀ g, sites pc = some g → u.ins = table pc g) ↔ _
    simp [h]
  · intro v u h
    exact Bool.noConfusion h.1

theorem checkedBar {sites : Nat → Option (Nat → Nat)} {other : Record → Prop}
    {m pc : Nat} (h : sites pc = none) : BarAt (S:=S) t m pc (checkOffers sites other) := by
  intro u
  refine ⟨rfl,?_⟩
  intro f hf
  cases h.symm.trans hf

def oneRead (t : S.Thread) (name : String) (off value : Nat) (r : Record) :=
  ∀ v, r = read (S:=S) t name off v → v = .num value

theorem oneRead_iff (name : String) (off value : Nat) (v : Val) :
    oneRead (S:=S) t name off value (read (S:=S) t name off v) ↔ v = .num value := by
  constructor
  · intro h; exact h _ rfl
  · rintro rfl u e
    cases e
    rfl

def laneSites (f : Nat → Nat) (pc : Nat) :=
  if pc < 467 then some (up f ((pc-442)/5))
  else if pc = 467 then some (up f 5)
  else if pc < 495 then some (down f ((pc-471)/5))
  else none

def laneAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  checkOffers (laneSites (laneInput x t c)) (fun _ => True)

theorem laneOK : LaneReads (S:=S) x t c (laneAllow x t c) where
  rise k hk := checkedOffers (by interval_cases k <;> rfl)
  idx := checkedOffers rfl
  fall k hk := checkedOffers (by interval_cases k <;> rfl)
  sync := checkedBar rfl

def warpSites (f : Nat → Nat) (pc : Nat) :=
  if pc < 528 then some (up f ((pc-512)/3))
  else if pc < 549 then some (down f ((pc-528)/4))
  else none

def warpAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  let f := warps x t.2.1.val c
  checkOffers (warpSites f) (oneRead (S:=S) t dynName (4*t.2.2.val) (f t.2.2.val))

theorem warpOK : WarpReads (S:=S) x t c (warpAllow (S:=S) x t c) where
  load _ v := oneRead_iff _ _ _ v
  rise _ k hk := checkedOffers (by interval_cases k <;> rfl)
  fall _ k hk := checkedOffers (by interval_cases k <;> rfl)
  sync := checkedBar rfl

def carryAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  let w := t.2.2.val/32
  oneRead (S:=S) t dynName (4*w) (down (warps x t.2.1.val c) 5 w)

theorem carryOK : CarryReads (S:=S) x t c (carryAllow (S:=S) x t c) :=
  fun v => oneRead_iff _ _ _ v

end Lachesis.SpeculativeTree.Fine
