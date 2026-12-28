import Kernels.FA4SplitContext.PrepareBarIndex
import Kernels.FA4SplitContext.CorrBarrierLaw

/-! # Barrier one transmits every scalar store to the reading warp
A return need not be from the first state past the requested phase.
The rule for completed phases includes the exact seat required here. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Prepare Exec Exec.Ring2
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x i j s : Nat}

theorem Recordings.sync (R : Recordings H)
    (left : At H x t s i) (right : At H x u s j) (pt : H.Present t) (pu : H.Present u) :
    ∃ a b v y p, H.X.ev a = .own t (t,i) 2 (inc x v) ∧
      H.X.ev b = .own u (u,j) 3 (.acc ⟨[loc x],.read (.strong .acquire .cta) (.wait (.past p)) y⟩) ∧
      H.X.Sync a b := by
  obtain ⟨v,_,ha,_⟩ := left.raw
  obtain ⟨z,y,hz,hb⟩ := right.raw
  obtain ⟨a,ev⟩ := pt ha
  obtain ⟨d,en⟩ := pu hz
  obtain ⟨b,ev'⟩ := pu hb
  have arrived : (phases H).arr x s (t.2.2.val%128) a := ⟨t,i,v,left,rfl,ev⟩
  have waited : (phases H).wait x (s+1) b := ⟨u,s,j,d,z,y,right,rfl,en,ev'⟩
  have rules := R.rules
  have seen := ((rules.good H.ok b).wait waited).reached
  obtain ⟨c,hc,_,ordered⟩ := seen s (Nat.lt_succ_self s) _ (rules.bounds arrived)
  have same := rules.unique hc arrived
  subst c
  have sameCta : H.X.ctaOf a=H.X.ctaOf b := by
    rw [ctaOf_own ev,ctaOf_own ev',H.cta_location,H.cta_location,left.launch,right.launch,left.cta,right.cta]
  have strong := MorallyStrong.of_cta ev ev' sameCta rfl rfl
  exact ⟨a,b,v,y,z.phase,ev,ev',(ordered strong).2
    (by rw [rel,acc?,ev]; rfl) (by rw [acq,acc?,ev']; rfl)⟩

theorem Recordings.joined (R : Recordings H)
    (ht : t.1.val=1) (hu : u.1.val=1)
    (wt : t.2.2.val/128=2) (wu : u.2.2.val/128=2)
    (cta : t.2.1.val=u.2.1.val) (stage : s<2) (pt : H.Present t) (pu : H.Present u)
    (a : Did H t i (marker t s)) (b : Did H u j (marker u s)) :
    ∃ a b x y p, H.X.ev a = .own t (t,i) 2 (.acc ⟨[(S.prog.env t).bar 1],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (128,none) 0 128 1) none x⟩) ∧
      H.X.ev b = .own u (u,j) 3 (.acc ⟨[(S.prog.env u).bar 1],
        .read (.strong .acquire .cta) (.wait (.past p)) y⟩) ∧ H.X.Sync a b := by
  have left : At H t.2.1.val t s i := ⟨ht,wt,rfl,stage,a.barrier⟩
  have right : At H t.2.1.val u s j := ⟨hu,wu,cta.symm,stage,b.barrier⟩
  rw [left.word,right.word]
  exact R.sync left right pt pu

end Lachesis.FA4SplitContext.Corr.Fix.Transpose

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.Recordings.joined
