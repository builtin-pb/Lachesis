import Kernels.AllReduce.Norm.CountWrite

/-! # The end of a norm

In a walk beginning at the grid wait, only the captain continues past the branch to collect the increments and replace the workspace words. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {c r n x u d s q z i j m : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)} {rs : Actions}

def afterGrid (j x u : Nat) : Nat := if x = 0 ∧ u = 0 then j+50 else j+26

def tail (κ : Fin S.launches.length) (j n x u d s q z : Nat) (v : Told) : Actions :=
  (j,⟨[[.asyncWait .grid]],[]⟩) ::
    if x = 0 ∧ u = 0 then
      collect (S := S) κ (j+25) n v ++ write κ.val (j+35) n d s q z ++ [(j+49,⟨[[.exit]],[]⟩)]
    else [(j+25,⟨[[.exit]],[]⟩)]

theorem finish (H : History S C) (hl : Launch C t.1.val c r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (lo : 75 ≤ n) (hi : n ≤ 2048) (hx : x < n) (hu : u < 896)
    (p : T.Walk i j Site.normGrid m (atGrid n x u (C.place (8+r)) d s q z) rs) :
    ∃ v, T.Walk i (afterGrid j x u) (S.prog.env t).code.length m []
      (rs ++ tail (S := S) t.1 j n x u d s q z v) := by
  have p := to_count h hi (by omega) hu p
  by_cases first : x = 0 ∧ u = 0
  · rw [ite_eq_left first] at p
    obtain ⟨v,p⟩ := acquire H hl h lo hi p
    have p := (rewrite H hl h p).exit h rfl rfl
    refine ⟨v,?_⟩
    simp only [afterGrid,tail,ite_eq_left first,List.append_assoc] at p ⊢
    exact p
  · rw [ite_eq_right first] at p
    have p := p.exit h rfl rfl
    refine ⟨.all,?_⟩
    simp only [afterGrid,tail,ite_eq_right first,List.append_assoc] at p ⊢
    exact p

end Lachesis.AllReduce.Norm
#print axioms Lachesis.AllReduce.Norm.finish
