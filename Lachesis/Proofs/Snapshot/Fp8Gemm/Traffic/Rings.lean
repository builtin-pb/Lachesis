import Proofs.Snapshot.Fp8Gemm.Traffic.Origins
import Proofs.Snapshot.Shared.Project.Provenance

/-! # The two rings and their payloads in an actual execution -/

namespace Lachesis.Gemm.Traffic
open Project Front

def schedulerByte (j : Nat) : Prop := (208 ≤ j ∧ j < 240) ∨ (352 ≤ j ∧ j < 384)

variable {ℓ : KLaunch} {a b c u t j pc home : Nat} {out : StepOut Loc}

theorem Writer.ring (w : Writer ℓ u t home j pc out) (mem : schedulerByte j) :
    (∃ off, 208 ≤ off ∧ off < 240 ∧ off%8 = 0 ∧ pc = startPC off) ∨
    credit pc ∨ (pc = 747 ∧ t%32 < 4) ∨ pc = 752 := by
  unfold schedulerByte at mem
  cases w with
  | store pos => have := pos.bounds; omega
  | alloc | signal => omega
  | tile _ _ _ _ _ from_ => have := (Input.low _ _).trans from_; omega
  | commit _ _ _ span | arrive _ _ span => have := within span; omega
  | @init off n _ al cut _ span =>
    have := within span
    have lo : 208 ≤ off := by omega
    have hi : off < 240 := by omega
    exact .inl ⟨off,lo,hi,al,cut⟩
  | ack c => exact .inr (.inl c)
  | arm p lane => exact .inr (.inr (.inl ⟨p,lane⟩))
  | reply p => exact .inr (.inr (.inr p))

theorem Writer.payload (w : Writer ℓ u t home j pc out) (lo : 352 ≤ j) (hi : j < 384) :
    ∃ k < 2, ∃ raw v f y z, pc = 752 ∧ out = sent ℓ u (352+16*k) (208+8*k) raw v f y z := by
  cases w with
  | store pos => have := pos.bounds; omega
  | alloc | signal => omega
  | tile _ _ _ _ _ from_ => have := (Input.low _ _).trans from_; omega
  | commit _ _ _ span | arrive _ _ span | init _ _ _ _ span => have := within span; omega
  | ack _ _ span | arm _ _ _ span => have := within span; omega
  | reply p hk eq => exact ⟨_,hk,_,_,_,_,_,p,eq⟩

variable {E : Type} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  (h : Host ℓ program a b c)
  (x : ∀ t, Trace ((ℓ.prog program).env t) (runs t))
  (start : ∀ t, (x t).st 0 = ((ℓ.prog program).env t).start)
  (events : ∀ e, (ℓ.prog program).evAt runs (name e) = some ((G.ev e).mapE name))

include h start events

theorem source_event {e : E} (wr : G.Writes e) (point : G.In e (octet home j))
    (init : ¬G.IsInit e) :
    ∃ t i r, (name e).record = some (t,i) ∧ (runs t)[i]? = some r ∧
      Writer ℓ t.1 t.2 home j ((x t).st i).pc r := by
  obtain ⟨t,i,r,pos,hr,touch⟩ := Touch.write events wr point init
  exact ⟨t,i,r,pos,hr,writers h (u := t.1) (t := t.2) (x t) (start t) touch hr⟩

end Lachesis.Gemm.Traffic
