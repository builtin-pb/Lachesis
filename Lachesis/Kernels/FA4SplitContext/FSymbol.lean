import Kernels.FA4SplitContext.FLive

/-! # Symbolic assignments for the live register proof

For the element addresses it suffices to check each defining instruction
once with a free lane index, leaving the integer operation unevaluated.
-/
namespace Lachesis.FA4SplitContext.Tile.Live
open Front Flow

noncomputable def Symbolic (T : List Live) (x : Nat) (d : Live) : Prop :=
  let pc := d.lo - 1
  match lineAt pc with
  | (none,.alu o k args) =>
    let vs := (vals 0 (bank T pc x) args).getD []
    k = d.reg ∧ args.length = o.arity ∧
      vals 0 (bank T pc x) args = some vs ∧ o.unspec vs = none ∧ o.apply vs = d.value x
  | _ => False

theorem symbolic {T : List Live} {x : Nat} {d : Live} (h : Symbolic T x d) :
    birth T x d := by
  unfold birth
  split
  · rfl
  unfold Symbolic at h
  dsimp only at h ⊢
  split at h
  · rename_i o k args e
    rw [e]
    dsimp only
    obtain ⟨key,arity,got,det,val⟩ := h
    rw [key,arity,got]
    simp [det,val]
  contradiction

theorem extend {T rest : List Live} {d : Live} {x : Nat}
    (h : Symbolic T x d)
    (next : ∀ a ∈ rest, birth T x a) :
    ∀ a ∈ d::rest, birth T x a := by
  rintro a (h' : a ∈ d::rest)
  rcases List.mem_cons.mp h' with rfl|h'
  · exact symbolic h
  exact next a h'

end Lachesis.FA4SplitContext.Tile.Live
