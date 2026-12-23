import Proofs.Snapshot.Shared.Project.Reach
import Proofs.Kit.Barriers.Access.Named

/-! # Only the tensor instructions reach Tensor Memory

Its cells, a CTA's allocator and a pair's hand-over byte are reached by the allocator's instructions, the multiply, the
matrix copies, loads and stores, and by nothing else (`Touch.named`). -/
namespace Lachesis.Project.Tensor
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s z : State} {r : StepOut Loc} {i : Instr Nat}

/-- Tensor Memory and what administers it. -/
def held : Loc → Bool | .cell .. | .alloc _ | .hand _ => true | _ => false

theorem of_bytes {e : Env Nat Loc} {w : Win} {al k n : Nat} {ls : List Loc} {l : Loc} (h : e.bytes w al k n = some ls)
    (hl : l ∈ ls) : ∃ j, e.locate w 1 (n+j) = some l := by
  obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,_,eq⟩ := mapM_mem hm _ hl
  exact ⟨j,eq⟩

/-- Some address of a window other than Tensor Memory's names `l`. -/
def Names (e : Env Nat Loc) (ws : List Win) (l : Loc) : Prop := ∃ w ∈ ws, ∃ k n, e.locate w k n = some l

/-- A Tensor Memory cell has no address in another window. -/
private theorem cellWindow {w : Win} {k n c l j : Nat}
    (hit : ((ℓ.prog d).env t).locate w k n = some (.cell c l j)) : w = .sp .tmem := by
  change ℓ.locate d t.1 t.2 w k n = _ at hit
  have variable_loc {v : Vars} {c' t' : Nat} {sp : Space} {p : Nat} :
      v.locate c' t' sp k p ≠ some (.cell c l j) := by
    intro h
    obtain ⟨_,_,eq⟩ := List.exists_of_findSome?_eq_some h
    split at eq <;> cases eq
  have var : (d.vars ℓ.dyn).locateIn (ℓ.clusters) t.1 t.2 w k n = some (.cell c l j) → w = .sp .tmem := by
    intro h
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact (variable_loc h).elim
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first | rfl | exact absurd rfl hg | exact (variable_loc h).elim
  have alloc : ℓ.allocLoc k n ≠ some (.cell c l j) := by
    intro h
    obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte h
    cases eq
  simp only [KLaunch.locate] at hit
  split at hit <;> first
    | exact var hit
    | (split at hit
       · cases hit; exact var ‹_›
       · exact (alloc hit).elim)

/-- A held location has no name but a Tensor Memory address. -/
theorem unnamed {l : Loc} (at_ : held l) {ws : List Win} (no : .sp .tmem ∉ ws) : ¬Names ((ℓ.prog d).env t) ws l := by
  rintro ⟨w,hw,k,n,hit⟩
  cases l with
  | cell => exact no (cellWindow hit ▸ hw)
  | alloc | hand => exact absurd (located (ℓ := ℓ) (d := d) (t := t) hit) (by simp [windowLoc])
  | _ => contradiction

/-- An instruction that never reaches Tensor Memory. -/
def away (i : Instr Nat) : Bool := (reach i).any fun x => !x.windows.contains (.sp .tmem) && !x.alloc && !x.peers

theorem only {l : Loc} {w : Bool} (at_ : held l) (hit : Touch r l w) (run : Took ((ℓ.prog d).env t) s i r z) :
    away i = false := by
  by_contra ok
  obtain ⟨x,known,far⟩ := (Option.any_eq_true _ _).mp ((Bool.not_eq_false _).mp ok)
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at far
  rcases hit.named known run with (names|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨own,_⟩|⟨own,_⟩)|⟨_,rfl⟩
  · exact unnamed at_ (by simpa using far.1.1) names
  · cases at_
  · cases at_
  · rw [far.1.2] at own; cases own
  · rw [far.2] at own; cases own
  cases at_

end Lachesis.Project.Tensor
