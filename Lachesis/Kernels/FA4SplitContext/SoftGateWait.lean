import Kernels.FA4SplitContext.Stall
import Kernels.FA4SplitContext.MatrixGateLaw
import Kernels.FA4SplitContext.SoftLapse
import Kernels.FA4SplitContext.CorrBarrier

/-! # A lane blocked in the opening allocation barrier needs an absent arrival -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow Prepare Exec Ring2
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {σ : Stall c S p f a} {b : σ.E} {r : Record}
  {v j : Val} {i l m n pc : Nat}

theorem incomplete (F : Frame σ.H) (ht : t.1.val=1)
    (wait : σ.X.WaitsAt σ.D b) (blocked : σ.X.Blocked σ.D σ.G b)
    (raw : Hit σ.H t i m)
    (ev : σ.X.ev b = .own t (t,i) 3 (checkPhase t.2.1.val j v))
    (sent : ownAt σ.H.runs t i 2 0 = some (inc t.2.1.val j)) :
    ¬ (phases σ.H).Filled t.2.1.val m := by
  obtain ⟨w,hw⟩ := σ.before_wait wait ev (.inr ⟨rfl,by decide⟩) sent
  have here := located F ht hw raw
  have ar : (phases σ.H).arr t.2.1.val m t.2.2.val w := ⟨t,i,j,here,rfl,hw⟩
  have rule := rules F
  obtain ⟨z,word⟩ := rule.word _ ⟨w,.inl ⟨_,_,ar⟩⟩
  have hit : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    refine Iff.trans ?_ (word.arr _ ⟨_,_,ar⟩ l)
    change l ∈ σ.X.fp b ↔ l ∈ σ.G.fp w
    rw [fp_own ev,fp_own hw]
    rfl
  have phase := ((rule.good σ.H.ok w).arr ar).phase
  have phaseVal : j.phase=m := by
    change (σ.G.rv w).phase=m at phase
    simp only [Exec.rv,Exec.acc?,hw] at phase
    exact phase
  rw [← phaseVal]
  unfold checkPhase at ev
  exact rule.token_halt σ.H.ok word blocked hit rfl ev

theorem opening_lacks (F : Frame σ.H) (ht : t.1.val=1)
    (wait : σ.X.WaitsAt σ.D b) (blocked : σ.X.Blocked σ.D σ.G b)
    (zero : rank (t.2.2.val/32) (region pc)=0)
    (hs : (Prepare.named (S.prog.env t) pc 2 416 true).shape m r)
    (hr : (σ.H.runs t)[i]? = some r)
    (ev : σ.X.ev b = .own t (t,i) 3 (.acc ⟨[(S.prog.env t).bar 2],
      .read (.strong .acquire .cta) (.wait (.past n)) v⟩))
    (hit : (r.own[3]?).bind (·[l]?)=some (Ev.acc ⟨[(S.prog.env t).bar 2],
      .read (.strong .acquire .cta) (.wait (.past n)) v⟩)) :
    ¬ (phases σ.H).Filled t.2.1.val 0 := by
  obtain ⟨s,u,rfl,_,rfl|⟨rfl,_⟩⟩ := hs
  · have raw : Hit σ.H t i 0 := ⟨s,u,true,hr,zero,fun _ => rfl⟩
    have eq : (S.prog.env t).bar 2 = loc t.2.1.val := by rw [History.bar,ht]; rfl
    have sent : ownAt σ.H.runs t i 2 0 = some (inc t.2.1.val (u.own 2)) := by
      rw [ownAt,hr,eq]; rfl
    cases l <;> cases hit
    rw [eq] at ev
    exact incomplete F ht wait blocked raw ev sent
  cases hit

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.opening_lacks
