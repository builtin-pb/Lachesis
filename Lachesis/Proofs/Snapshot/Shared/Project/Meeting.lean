import Proofs.Snapshot.Shared.Project.Gap

/-!
# Local offers suffice at a common frontier

A lane may have issued arbitrary later effects. If it supplied
anything at this ordinal, it had to reach this frontier. Its own
offer here pins the input of every listener by `Prog.Met`.
-/

namespace Lachesis.Project
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {p q m c u w i j : Nat}

def Together (x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)) (u w p m c : Nat) : Prop :=
  ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1.val = u → t.2.val / 32 = w →
    ∃ i, Frontier (x t) i p m c

theorem Together.first (start : ∀ t, (x t).st 0 = ((ℓ.prog d).env t).start) :
    Together x u w 0 0 0 := fun t _ _ => ⟨0,Frontier.first (start t) rfl⟩

theorem Together.skip (f : Together x u w p m c) (g : gap p q d.body) :
    Together x u w q m c := by
  intro t ht hw
  obtain ⟨_,b⟩ := f t ht hw
  obtain ⟨j,_,r⟩ := b.gapTo g
  exact ⟨j,r⟩

/-- Check all present inputs before transferring the result of the
meeting to the lane. In particular a partial warp may reach this
conclusion without supplying some of the other lanes. -/
theorem Together.check {A : Nat → Prop}
    {Q : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Prop}
    (f : Together x u w p m c) (met : (ℓ.prog d).Met runs)
    (offer : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1.val = u → t.2.val / 32 = w →
      ∀ i, Frontier (x t) i p m c → i < (runs t).length →
        ∃ v ins, ownAt runs t i 0 0 = some (.meet (.meet u w m) ⟨p,v⟩ ins) ∧ A v ∧
          (MeetOk ((x t).st i) ins →
            (∀ l o, ins l = some o → A o.arg) → Q t i))
    (ht : t.1.val = u) (hw : t.2.val / 32 = w) (b : Frontier (x t) i p m c)
    (lt : i < (runs t).length) : Q t i := by
  obtain ⟨_,ins,ev,_,respond⟩ := offer t ht hw i b lt
  have all (l o) (h : ins l = some o) : o.site = p ∧ A o.arg := by
    have iff := met _ _ _ _ _ _ _ ev
    obtain ⟨y,j,k,z,r,supply,rfl⟩ := (iff l o).mp h
    have entry := meetIn_of_ownAt supply
    obtain ⟨m',_,_,loc⟩ := (later_meets (x y).runBy).2 _ _ _ entry
    obtain ⟨hu,hy,hm⟩ := Loc.meet.inj loc
    obtain ⟨k',g⟩ := f y hu.symm hy.symm
    have live : k' < (runs y).length := by
      apply g.live (o := o) (ins := r)
      · change MeetIn (runs y) (.meet y.1.val (y.2.val/32) m) o r
        rwa [← hu,← hy]
      exact fun _ _ eq => (Loc.meet.inj eq).2.2
    obtain ⟨a,r',site,good,_⟩ := offer y hu.symm hy.symm k' g live
    have eq := (iff _ ⟨p,a⟩).mpr ⟨y,k',0,0,r',site,rfl⟩
    rw [Option.some.inj (h.symm.trans eq)]
    exact ⟨rfl,good⟩
  refine respond ?_ (fun l o h => (all l o h).2)
  unfold MeetOk Offers.all
  apply List.all_eq_true.mpr
  intro l _
  cases h : ins l with
  | none => rfl
  | some o => simp [(all l o h).1,(b.active lt).1]

end Lachesis.Project
