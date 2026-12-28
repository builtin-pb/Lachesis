import Kernels.FA4SplitContext.CorrOverlaySites
import Kernels.FA4SplitContext.CombinePoint

/-! # The elected lane carried both waits through the release fence -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {x u v : Nat} {j : H.E}

/-- The issuing record at a final signal, counting both preceding drains
in the seven positions selected by the matrix schedule. -/
def Posted (H : History c S p f a) (x u : Nat) (j : H.E) :=
  ∃ (t : S.Thread) (i b : Nat) (ι : Nat → Nat),
    t.1.val=1 ∧ t.2.1.val=x ∧ H.X.ev j = .own t (t,i) 0 (.issue .commit) ∧
    Schedule c p f t b ι ∧ t.2.2.val/32=12 ∧
    ∃ z n, ∃ P : Combine.Path H t (Matrix.working c p f t b) z n,
      Combine.Checked P (Matrix.working c p f t b).length ∧ Combine.Point P i (ι (5+u))

theorem Posted.order (post : Posted H x u j) (hv : v<2) :
    ∃ (t : S.Thread) (i : Nat) (q r : H.E) (h d : Nat) (y : Val),
      t.1.val=1 ∧ t.2.1.val=x ∧ H.X.ev j = .own t (t,i) 0 (.issue .commit) ∧
      H.X.ev q = .own t (t,h) 1 (.acc ⟨shared x (8*v) 8,
        .read (.strong .acquire .cta) (.wait (.parity false)) y⟩) ∧
      H.X.po q r ∧ H.X.ev r = .own t (t,d) 0 (.fence (.thread .release .cta)) ∧
      H.X.po r j := by
  obtain ⟨t,i,b,ι,ht,rfl,ev,⟨mono,get⟩,_,_,_,P,_,pos⟩ := post
  obtain ⟨pc,wait⟩ : ∃ pc, (sites t.2.1.val)[v]? =
      some (observe pc (shared t.2.1.val (8*v) 8) false) := by
    rcases show v=0 ∨ v=1 by omega with rfl|rfl
    · exact ⟨1608,rfl⟩
    exact ⟨1702,rfl⟩
  have fence : (sites t.2.1.val)[2]? =
      some (fenceAt 2062 (.thread .release .cta)) := rfl
  obtain ⟨lt,_,hq,⟨_,y,rfl⟩,_⟩ := pos.prior (mono (by omega : v < 5+u)) (get _ _ wait)
  obtain ⟨lt',_,hr,shape,_⟩ := pos.prior (mono (by omega : 2 < 5+u)) (get _ _ fence)
  cases shape
  have first := H.visible_before ev lt hq
  have second := H.visible_before ev lt' hr
  obtain ⟨q,eq⟩ := first (k:=1) (j:=0) (x:=.acc ⟨shared t.2.1.val (8*v) 8,
    .read (.strong .acquire .cta) (.wait (.parity false)) y⟩) rfl
  obtain ⟨r,er⟩ := second (k:=0) (j:=0) (x:=.fence (.thread .release .cta)) rfl
  exact ⟨t,i,q,r,_,_,_,ht,rfl,ev,eq,H.po eq er (.inl (P.along.strict (mono hv))),er,
    H.po er ev (.inl lt')⟩

end Lachesis.FA4SplitContext.Corr.Fix.Overlay

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Posted.order
