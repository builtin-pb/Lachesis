import Kernels.FA4SplitContext.History
import Kernels.MoeDispatch.Prefix

/-! # Parameter layout for each of the three decoded bodies -/

namespace Lachesis.FA4SplitContext
open Front Exec
export Dispatch (issues_at paramBytes)

def argVar (d : KDecoded) (i : Nat) := (d.params[i]?).getD default

variable {c : Call} {S : Launches} {A B C : Launched}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem layout : ∀ d ∈ programs, (d.params.map (·.name)).Nodup ∧
    ∀ p ∈ d.params, ∀ v ∈ d.params, v.name = p.name ∨
      v.base + v.size ≤ p.base ∨ p.base + p.size ≤ v.base := by
  decide +kernel

namespace History
variable (H : History c S A B C)
include H

theorem param_names (κ : Fin S.launches.length) :
    (S.launches[κ].d.params.map (·.name)).Nodup :=
  (layout _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1).1

theorem param_bytes (t : S.Thread) {p : Var} {o n : Nat}
    (hp : p ∈ S.launches[t.1].d.params) (hn : 0 < n)
    (hal : p.align % n = 0) (ho : o % n = 0) (he : o + n ≤ p.size) :
    (S.prog.env t).bytes (.sp .param) n n (p.base + o) =
      some (paramBytes (S := S) t.1 p o n) := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨hnames,hd⟩ := layout _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1
  have sep : ∀ v ∈ S.launches[κ].d.params, v ≠ p → Apart v.base v.size p.base p.size := by
    intro v hv ne
    exact (hd p hp v hv).resolve_left (fun eq => ne (List.inj_on_of_nodup_map hnames hv hp eq))
  have h := KDecoded.field_bytes hp sep hn hal ho he
  have b := (S.launches[κ].ℓ.kenv S.launches[κ].d c u).bytes _ _ _ _ h
  have eq : (S.prog.env ⟨κ,c,u⟩).bytes =
      ((S.launches[κ].ℓ.env S.launches[κ].d c u).map (fun l => (some κ.val, l)) none).bytes := by
    simp only [Launches.prog]
    split <;> rfl
  rw [eq, Rename.bytes, b, Option.map_some, List.map_map]
  rfl

end History
end Lachesis.FA4SplitContext
