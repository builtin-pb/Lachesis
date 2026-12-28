import Kernels.FA4SplitContext.InputHeap

/-! # Forward accesses to the two output arrays and to the scheduler's count -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Corr.Fix (FitsRun Block)
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H)
  (ht : t.1.val=1)

open Exec
variable {r w : H.E} {y : Access Location Empty .thread} {buf : Buffer}
  {e : Ev Location} {k : Nat}

variable (U : H.Units) (all : ∀ t, H.Present t)
  (engine : ∀ {t : S.Thread}, t.1.val=1 → ∀ {r z : H.E} {b : Access Location H.E .unit}
    {l : Location}, H.X.ev r = .unit z b → H.X.thOf r = some t → H.X.Reads r → H.X.In r l →
    H.X.space l = .global →
    (∃ x ∈ [Buffer.q,.k,.v], ∃ j<c.bytes x, AtByte f.ℓ (c.base x+j) l) ∨
    ∃ j<c.bytes .maps, AtByte f.ℓ (c.base .maps+j) l)
include F D G R C K all engine ht

theorem globalRead (who : H.X.thOf r=some t) (rd : H.X.Reads r) (hit : H.X.In r l)
    (hj : j < c.bytes buf) (loc : AtByte f.ℓ (c.base buf+j) l) :
    buf ∈ [Buffer.cuQ,.cuK,.counts,.counter,.maps,.q,.k,.v] ∧
      (buf = .counts → ∃ w, H.X.rf w l r ∧ ¬H.X.IsInit w ∧ H.X.ctaOf w = (0,0)) := by
  by_cases hw : t.2.2.val/32=15
  · obtain ⟨h,get⟩ := W15.reads F D G ht hw (all t) who hit hj loc
    exact ⟨by simp at h ⊢; tauto,get⟩
  cases ev : H.X.ev r with
  | init => simp [Exec.Reads,acc?,ev] at rd
  | unit z b =>
    have sp : H.X.space l = .global := by
      obtain ⟨_,_,rfl⟩ := loc
      rw [H.graph.space]; rfl
    rcases engine ht ev who rd hit sp with ⟨x,hx,q,hq,loc'⟩|⟨q,hq,loc'⟩
    · obtain rfl := (loc.same H.contract hj hq loc').1
      simp at hx
      rcases hx with rfl|rfl|rfl <;> simp
    obtain rfl := (loc.same H.contract hj hq loc').1
    simp
  | own v q k a =>
    obtain rfl : v=t := by simpa [thOf,ev] using who
    obtain ⟨u,_,rfl,_⟩ := H.own ev
    cases a <;> try simp [Exec.Reads,acc?,ev] at rd
    case acc y =>
      have less : v.2.2.val/32<15 := by have := (Tile.limits H ht).2; omega
      have site := thread F D G R C K ht less ev (by simpa [Exec.Reads,acc?,ev] using rd)
      obtain ⟨h,get⟩ := Source.heap F D ht site ev hit hj loc
      exact ⟨by simp at h ⊢; tauto,get⟩

theorem parts (who : H.X.thOf r=some t) (hit : H.X.In r l)
    (buf : Buffer) (hx : buf ∈ [.part,.logs]) (j : Nat) (hj : j<c.bytes buf)
    (loc : AtByte f.ℓ (c.base buf+j) l) : H.X.Writes r ∧ ¬H.X.Reads r := by
  have no : ¬H.X.Reads r := by
    intro rd
    have possible := (globalRead F D G R C K ht all engine who rd hit hj loc).1
    simp at hx
    rcases hx with rfl|rfl <;> simp at possible
  exact ⟨(memory hit loc).resolve_left no,no⟩

theorem counts (who : H.X.thOf r=some t) (rd : H.X.Reads r) (hit : H.X.In r l)
    (j : Nat) (hj : j<c.bytes .counts) (loc : AtByte f.ℓ (c.base .counts+j) l) :
    ∃ w, H.X.rf w l r ∧ ¬H.X.IsInit w ∧ H.X.ctaOf w = (0,0) :=
  (globalRead F D G R C K ht all engine who rd hit hj loc).2 rfl

end Lachesis.FA4SplitContext.Tile.Input
