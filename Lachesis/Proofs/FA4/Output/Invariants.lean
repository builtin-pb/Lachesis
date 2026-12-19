import Proofs.FA4.Output.Certified
import Proofs.FA4.Output.Invariant

/-!
# The block invariants, assembled for every tile and row

Choose a profile once for the execution and a single tape per row. Its
sequence is indexed by the launch's own key count. Block zero uses
`Invariant.base`, adjacent blocks use `Invariant.next`. This assertion
stops at P32 and the incoming O operand. It makes no assertion about
the error of a row or about a subsequent PV result.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.FA4.Matrix (Block Soft)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

theorem invariants (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hv : TileInputs ℓ d)
    (hr : (ℓ.prog d).Runs runs) (complete : (ℓ.prog d).Complete runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) :
    ∃ f : Profile ℓ runs, History d f G ∧
      ∀ tile < tiles ℓ, ∀ row < 256, ∃ (t : Thread ℓ) (x : ThreadTape d runs t) (rows : List Cut.Row) (i : Nat),
        work ℓ t.1 i = tile ∧ t.2.val = row ∧
        Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows ∧
        ∃ (hi : i < passes ℓ t.1) (hg : row/128 < 2) (s : Fin (keys ℓ) → Row),
          ∀ z : Fin (keys ℓ), Invariant (⟨i,z,row/128,hi,z.isLt,hg⟩ : Block ℓ t.1) f G x (s z) := by
  obtain ⟨f,H⟩ := history hd hc hr complete he ha
  refine ⟨f,H,?_⟩
  intro tile ht row hr
  let t : Thread ℓ := (⟨tile%ℓ.grid.1,by rw [hc.grid_size]; exact Nat.mod_lt _ hc.admits.x_pos.1⟩,
    ⟨row,by rw [H.matrix.threads]; omega⟩)
  let i := tile/ℓ.grid.1
  have hw : work ℓ t.1 i = tile := Nat.mod_add_div tile ℓ.grid.1
  have hi := hc.work_lt.mp (hw.symm ▸ ht : work ℓ t.1 i < tiles ℓ)
  have hg : row/128 < 2 := by omega
  obtain ⟨x,rows,hp⟩ := H.book.pages t
  have hs (z : Fin (keys ℓ)) := H.invariant hv hp
    (show Soft (⟨i,z,row/128,hi,z.isLt,hg⟩ : Block ℓ t.1) t from ⟨rfl,rfl⟩)
  choose s hs using hs
  exact ⟨t,x,rows,i,hw,rfl,hp,hi,hg,s,hs⟩

#print axioms invariants

end Lachesis.FA4.Out
