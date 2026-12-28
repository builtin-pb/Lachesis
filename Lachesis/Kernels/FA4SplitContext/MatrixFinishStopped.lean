import Kernels.FA4SplitContext.MatrixFinish

/-! # If the warp is still waiting, identify a producer outside the release protocol -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish

theorem Cohort.full (A : Cohort σ t.2.1.val n) (ht : t.1.val=1)
    (other : ∀ u : S.Thread, u.1.val=1 → u.2.1.val=t.2.1.val → u.2.2.val<384 → Retired σ.H u) :
    (Gate.phases σ.H).Filled t.2.1.val 1 := by
  intro d hd
  change d<416 at hd
  obtain ⟨u,hu,hx,tid⟩ := W15.at_lane σ.H ht (l:=d) (by omega)
  have present : Retired σ.H u := by
    rcases lt_or_ge d 384 with soft|mma
    · exact other u hu hx (by omega)
    exact A.arr hu hx (by omega)
  rw [←hx,←tid]
  exact present

theorem stopped (rnd : σ.Round 1) (C : Soft.Certified σ.H) (R : Corr.Fix.Certified σ.H)
    (ht : t.1.val=1) (hw : t.2.2.val/32=12) (wait : σ.Waiting t b) :
    (∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val<384 ∧
      ¬ Retired σ.H u ∧ ∃ e, σ.Waiting u e) ∨
    (∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=12 ∧
      ((c.tickets c.batch ≤ u.2.1.val ∧ Parity σ u (resting c p u)) ∨
      ∃ d, d<c.batch ∧ c.tickets d ≤ u.2.1.val ∧ u.2.1.val < c.tickets (d+1) ∧
        Parity σ u (working c p f u d))) := by
  by_contra bad
  obtain ⟨n,fam⟩ := family σ.frame (W15.election_stall σ) t.2.1.val
  have A : Cohort σ t.2.1.val n := by
    refine settled fam rnd (allocated rnd C R ht) ?_
    intro u hu hx wh xs route parity
    apply bad
    refine .inr ⟨u,hu,hx,wh,?_⟩
    rcases route.plan with ⟨idle,rfl⟩|⟨d,hd,lo,hi,rfl⟩
    · exact .inl ⟨idle,parity⟩
    exact .inr ⟨d,hd,lo,hi,parity⟩
  have done : (Gate.phases σ.H).Filled t.2.1.val 1 := by
    refine A.full ht ?_
    intro u hu hx wh
    rcases rnd.peers u hu with fin|slow
    · exact consumer σ.frame C R hu wh fin
    by_contra gap
    exact bad (.inl ⟨u,hu,hx,wh,gap,slow⟩)
  exact σ.waiting wait (A.finished done ht rfl hw)

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Finish.stopped
