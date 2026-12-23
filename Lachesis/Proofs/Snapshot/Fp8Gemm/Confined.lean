import Proofs.Snapshot.Shared.Project.Reach
import Proofs.Snapshot.Fp8Gemm.Contract

/-! # Instructions that name no global and no parameter memory

What an instruction touches is named through its windows (`Touch.named`). Where these are shared memory, a cluster peer's or
Tensor Memory, it is a shared byte, a cell or one of the machine's own words. -/
namespace Lachesis.Project
open Front Warp Flow

/-- The instruction's windows are among those, whatever its operands. -/
def confined (i : Instr Nat) : Bool := (reach i).any fun x => x.windows.all [.sp .shared,.cluster,.sp .tmem].contains

/-- Bytes outside shared memory and the machine's words. -/
def Outer (l : Loc) : Prop := (∃ k b, l = .heap k b) ∨ (∃ n b, l = .byte n none b) ∨ ∃ n c t b, l = .byte n (some (c,some t)) b

theorem outer_of {V : Vars} {l : Loc} (h : V.spaceOf l ≠ .shared ∧ V.spaceOf l ≠ .tmem ∧ V.spaceOf l ≠ .res) : Outer l := by
  cases l with
  | heap => exact .inl ⟨_,_,rfl⟩
  | byte n p b =>
    rcases p with _|⟨c,_|t⟩
    · exact .inr (.inl ⟨_,_,rfl⟩)
    · exact absurd rfl h.1
    exact .inr (.inr ⟨_,_,_,_,rfl⟩)
  | hand => exact absurd rfl h.1
  | cell => exact absurd rfl h.2.1
  | _ => exact absurd rfl h.2.2

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s z : State} {i : Instr Nat} {r : StepOut Loc} {l : Loc} {w : Bool}

private theorem inner {V : Vars} {al a c' : Nat} (hit : V.locate c' t .shared al a = some l) : ¬Outer l := by
  obtain ⟨v,mem,val⟩ := List.exists_of_findSome?_eq_some hit
  have space := beq_iff_eq.mp (List.mem_filter.mp mem).2
  split at val <;> try contradiction
  rw [space] at val
  cases val
  rintro (⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,_,_,h⟩) <;> cases h

theorem inner_window {w : Win} {al a : Nat} (among : w ∈ [.sp .shared,.cluster,.sp .tmem]) (hit : (ℓ.env d c t).locate w al a = some l) :
    ¬Outer l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at among
  rcases among with rfl|rfl|rfl
  · change (d.vars ℓ.dyn).locateIn ℓ.clusters c t (.sp .shared) al a = _ at hit
    simp only [Vars.locateIn] at hit
    split at hit <;> try contradiction
    exact inner hit
  · change (d.vars ℓ.dyn).locateIn ℓ.clusters c t .cluster al a = _ at hit
    simp only [Vars.locateIn] at hit
    split at hit <;> try contradiction
    exact inner hit
  change (d.vars ℓ.dyn).locateIn ℓ.clusters c t (.sp .tmem) al a = _ at hit
  simp only [Vars.locateIn] at hit
  split at hit <;> cases hit
  rintro (⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,_,_,h⟩) <;> cases h

private theorem apart (out : Outer l) (heap : ∀ k b, l ≠ .heap k b) (byte : ∀ n p b, l ≠ .byte n p b) : False := by
  rcases out with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,_,_,h⟩
  · exact heap _ _ h
  · exact byte _ _ _ h
  exact byte _ _ _ h

/-- A confined instruction touches nothing outside. -/
theorem Touch.confined (hit : Touch r l w) (out : Outer l) (run : Took (ℓ.env d c t) s i r z) : Project.confined i = false := by
  by_contra yes
  obtain ⟨x,known,among⟩ := (Option.any_eq_true _ _).mp ((Bool.not_eq_false _).mp yes)
  rcases hit.named known run with (⟨w,mem,k,n,loc⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,he⟩|⟨_,p,peer,address⟩)|⟨_,rfl⟩
  · exact inner_window (by simpa using List.all_eq_true.mp among w mem) loc out
  · exact apart out (by nofun) (by nofun)
  · exact apart out (by nofun) (by nofun)
  · cases Option.some.inj he; exact apart out (by nofun) (by nofun)
  · change (if d.paired then some (pairOf ℓ.clusters c) else none) = some p at peer
    split at peer <;> cases peer
    rcases address with ⟨_,rfl⟩|⟨v,hv⟩
    · exact apart out (by nofun) (by nofun)
    cases v <;> simp only [pairOf,Option.map_eq_some_iff,reduceCtorEq] at hv <;> obtain ⟨_,_,rfl⟩ := hv <;>
      exact apart out (by nofun) (by nofun)
  exact apart out (by nofun) (by nofun)

end Lachesis.Project
