import Proofs.FA4Clc.Launch
import Proofs.FA4Clc.Zoning
import Proofs.Kit.Barriers.Access.Zones

/-! # Separation from every other instruction, before recovering the work -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol Prog

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc} {g : Schedule Cut LocalWord Nat}

theorem Checked.confined (h : Checked d g)
    (space : (Band.audit reservations).Covered description.crew d.body)
    (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1)) (hr : (ℓ.prog d).Runs runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)) :
    (∀ (j : Fin ℓ.nctas) b, b ∈ shared → Reserved G (LocalWord.fp "__dynamic_shmem__0" j (.mb b))) ∧
    Mailbox.Separate G tape "__dynamic_shmem__0" 2352 := by
  have bl := h.blocks ℓ block single
  have valid : (Band.audit reservations).Passes tape := space.passes (tape := tape) bl h.ready hr
  have bases : ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads),
      (description.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base = 1024 := fun _ => rfl
  constructor
  · intro j b inside
    rcases List.mem_append.mp inside with early | late
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp early
      rw [List.mem_range] at hi
      apply Band.reserved (z := ⟨1024,1264,.counter⟩) bl h.ready valid bases hn (by simp [reservations]) rfl
      dsimp; omega
    · simp [counters] at late
      apply Band.reserved (z := ⟨3360,3376,.counter⟩) bl h.ready valid bases hn (by simp [reservations]) rfl
      dsimp; omega
  · apply Band.separate (z := ⟨3376,3392,.response⟩) bl h.ready valid bases hn _ rfl (by decide)
    simp [reservations]

#print axioms Checked.confined
end Lachesis.FA4Clc.Proof
