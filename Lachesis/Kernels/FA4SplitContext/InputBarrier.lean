import Kernels.FA4SplitContext.InputBarrierEvent
import Kernels.FA4SplitContext.InputBarrierZero
import Kernels.FA4SplitContext.MatrixSafe
import Kernels.FA4SplitContext.SoftBell

/-! # The complete CTA barrier file in the forward launch

Zero synchronizes the CTA, one the transpose, two the matrix gate.
Each later active ID names one of four warp pairs in one of two halves. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a}

private theorem pair {id : BarId} (lo : 3 ≤ id.val) (hi : id.val<11) :
    ∃ u<2, ∃ g, id=Soft.Link.id u g := by
  by_cases small : id.val<7
  · refine ⟨0,by decide,⟨id.val-3,by omega⟩,Fin.ext ?_⟩
    change id.val=id.val-3+3
    omega
  refine ⟨1,by decide,⟨id.val-7,by omega⟩,Fin.ext ?_⟩
  change id.val=id.val-7+7
  omega

theorem bar (F : Frame H) (C : Soft.Certified H) (K : Corr.Fix.Certified H)
    (x : Nat) (id : BarId) :
    H.X.Protected (some 1,.bar x id) (S.prog.Complete H.runs) := by
  have space : H.X.space (some 1,.bar x id)=.res := by
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  by_cases use : ∃ e, ¬H.X.IsInit e ∧ H.X.In e (some 1,.bar x id)
  · obtain ⟨e,ni,hit⟩ := use
    obtain ⟨t,ht,hx,small,_⟩ := Named.actor F ni hit
    by_cases h0 : id=0
    · subst id
      have done := Named.zero (done:=S.prog.Complete H.runs) F ht
      rwa [History.bar,ht,hx] at done
    by_cases h1 : id=1
    · subst id; exact Matrix.protect_transpose F K x
    by_cases h2 : id=2
    · subst id; exact Matrix.Gate.protect F x
    have lo : 3 ≤ id.val := by
      have n0 : id.val≠0 := fun h => h0 (Fin.ext h)
      have n1 : id.val≠1 := fun h => h1 (Fin.ext h)
      have n2 : id.val≠2 := fun h => h2 (Fin.ext h)
      omega
    obtain ⟨u,hu,g,rfl⟩ := pair lo small
    exact Matrix.protect_barrier (x:=some g) (Soft.Link.exchange_rules F C K x hu) space
      (fun ni hit => Soft.Link.confined F C K (x:=x) (g:=g) hu ni hit)
  have none {e} (ni : ¬H.X.IsInit e) (hl : H.X.In e (some 1,.bar x id)) : False :=
    use ⟨_,ni,hl⟩
  exact .resource space (fun _ ni hl => (none ni hl).elim)
    (fun _ _ ni _ hl _ => (none ni hl).elim)
    (fun ni hl => (none ni hl).elim)
    (fun _ _ _ ni hl _ => (none ni hl).elim)

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.bar
