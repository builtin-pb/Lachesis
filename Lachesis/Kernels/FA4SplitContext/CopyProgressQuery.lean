import Kernels.FA4SplitContext.CopyProgressQAnswer
import Kernels.FA4SplitContext.CopyProgressQCount
import Kernels.FA4SplitContext.CopyProgressStart

/-! # Q is available to both the matrix lane and the final loader test -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v l : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {M : Reader σ.H B l} {u i : Nat} {b : σ.E}

theorem q_answer (rnd : σ.Round 1) (U : σ.H.Units) (ready : Ready σ R M)
    (ht : v.1.val=1) (eq : v.2.1.val=t.2.1.val) (hu : u<2)
    (wait : σ.Waiting v b)
    (test : Soft.Testing σ v b i (shared v.2.1.val (8*u) 8) false) : False := by
  have clear := through_queries rnd U ready (initial rnd U M)
  obtain ⟨four,one⟩ := q_lower rnd U clear hu
  obtain ⟨s,j,sites⟩ := Query.positions c p f t B.b
  let D := traffic σ.H t.2.1.val (8*u)
  have all (e : σ.H.E) (he : e ∈ D) :
      Query.Early R.path s u e ∨ Query.Later R.path j u e :=
    Query.entries R.lane U R.ok sites hu he
  have used := Matrix.Progress.sample wait test
  rw [eq] at used
  obtain ⟨z,obj,loc⟩ := fresh R (by unfold Low.slot;omega) (by interval_cases u <;> rfl) used
  have arr : ∀ w ∈ D, σ.H.X.Reads w ∧ σ.H.X.Writes w ∧ ¬σ.H.X.IsInit w ∧
      σ.H.X.SameFp w z ∧ Query.Payment σ.H w := by
    intro w hw
    obtain ⟨rd,wr,fp⟩ := (traffic_iff.mp hw).reading
    refine ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,fp,loc],?_⟩
    rcases all w hw with (h|⟨_,_,h⟩)|⟨h,_⟩ <;> exact h.1
  change σ.H.X.MbObj D z _ at obj
  rw [←eq] at loc
  have blocked := rnd.blocked v ht b wait
  by_cases done : ∀ e ∈ D, Query.Early R.path s u e
  · obtain ⟨hi,lo⟩ := Query.bounds done
    exact immediate (da:=Query.count σ.H) (dt:=Query.delta σ.H)
      blocked test loc obj arr (fun _ _ => rfl) (le_antisymm hi four) (le_antisymm lo one)
  push Not at done
  obtain ⟨w,hw,late⟩ := done
  obtain ⟨charge,d,n,raw,ev,po⟩ := (all w hw).resolve_left late
  have first : ∀ a ∈ D.erase w, Query.Early R.path s u a := by
    intro a ha
    obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
    exact (all a ha).resolve_right fun h => ne (h.1.unique charge)
  obtain ⟨hi,lo⟩ := Query.bounds first
  have price : Query.count σ.H w=1 := charge.2.1
  have same : σ.H.X.SameFp d z := fun l => by rw [In,In,W15.shared_fp ev,loc,eq]
  rw [←Finset.insert_erase hw] at obj arr
  exact rearmed (da:=Query.count σ.H) (dt:=Query.delta σ.H)
    blocked test loc obj arr (fun _ _ => rfl) hi lo price (by rw [Query.delta,price];rfl) ev same po

theorem query (rnd : σ.Round 1) (U : σ.H.Units) (ready : Ready σ R M)
    (ht : v.1.val=1) (eq : v.2.1.val=l.2.1.val) (_warp : v.2.2.val/32=12) (hu : u<2)
    (wait : σ.Waiting v b)
    (test : Soft.Testing σ v b i (shared v.2.1.val (8*u) 8) false) : False :=
  q_answer rnd U ready ht (eq.trans (M.owner.symm.trans R.owner)) hu wait test

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.query
