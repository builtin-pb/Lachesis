import Kernels.FA4SplitContext.SoftEntrance
import Kernels.FA4SplitContext.MatrixSafe

/-! # Progress at either named barrier

The warp arrival is visible even when that warp still lacks a peer.
At the phase test the lane has also posted its own CTA contribution. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {σ : Stall c S p f a} {b : σ.E} {r : Record}
  {pc i k l m n u : Nat} {o : Access Location Empty .thread}

namespace Finish

theorem named_wait {id : BarId} (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b)
    (hr : (σ.H.runs t)[i]?=some r)
    (hs : (Prepare.named (S.prog.env t) pc id n true).shape m r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (block : o.op.blocks) :
    W15.Joined σ.H t m ∧ (Soft.Missing σ.H t m ∨
      ∃ (s : State) (u : Told) (a : σ.H.E), s.pc=pc ∧
        (σ.H.runs t)[i]?=some ⟨syncEvs (S.prog.env t) s full id.val false u ++
          barEvs ((S.prog.env t).bar id) (n,none) 0 n 1 true (u.own 2) (u.own 3),[]⟩ ∧
        σ.H.X.ev a=.own t (t,i) 2
          (.acc ⟨[(S.prog.env t).bar id],.rmw (.strong (.relaxed,.release) .cta)
            (.bar (n,none) 0 n 1) none (u.own 2)⟩) ∧
        σ.X.ev b=.own t (t,i) 3
          (.acc ⟨[(S.prog.env t).bar id],.read (.strong .acquire .cta)
            (.wait (.past (u.own 2).phase)) (u.own 3)⟩)) := by
  obtain ⟨s,v,rfl,rfl,rfl|⟨rfl,_⟩⟩ := hs
  · have raw : ownAt σ.H.runs t i 2 0 = some
        (.acc ⟨[(S.prog.env t).bar id],.rmw (.strong (.relaxed,.release) .cta)
            (.bar (n,none) 0 n 1) none (v.own 2)⟩) := by rw [ownAt,hr];rfl
    have sent : ownAt σ.H.runs t i 0 1 = some
        (.acc ⟨[(S.prog.env t).meet full s.meets],.rmw .weak .rendezvousArrive none (v.own 0)⟩) :=
      by rw [ownAt,hr]; rfl
    rcases k with _|_|_|_|k <;> rcases l with _|_|l <;> simp [syncEvs,barEvs,meetEv] at hit
    all_goals subst o
    all_goals first | contradiction | skip
    · obtain ⟨a,ha⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) sent
      exact ⟨⟨a,_,_,_,_,ha⟩,.inl (Soft.peer_missing ht (rnd.blocked t ht b wait) ev)⟩
    obtain ⟨a,ha⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) sent
    obtain ⟨w,hw⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) raw
    exact ⟨⟨a,_,_,_,_,ha⟩,.inr ⟨s,v,w,rfl,hr,hw,ev⟩⟩
  rcases k with _|_|k <;> rcases l with _|l <;> simp [StepOut.fail,meetEv] at hit

end Finish

open Corr.Fix Corr.Fix.Transpose in
theorem transpose_wait (C : Corr.Fix.Certified σ.H) (rnd : σ.Round 1)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2) (wait : σ.Waiting t b)
    (hr : (σ.H.runs t)[i]?=some r) (hs : (marker t u).shape m r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (block : o.op.blocks) :
    W15.Joined σ.H t m ∧ (Soft.Missing σ.H t m ∨
      (∃ w, (Transpose.phases σ.H).arr t.2.1.val u (t.2.2.val%128) w) ∧
      ¬ (Transpose.phases σ.H).Filled t.2.1.val u) := by
  obtain ⟨seen,miss|⟨s,d,w,pc,rec_,arr,test⟩⟩ := Finish.named_wait rnd ht wait hr hs ev hit block
  · exact ⟨seen,.inl miss⟩
  have site : Transpose.At σ.H t.2.1.val t u i := ⟨ht,hw,rfl,hu,s,d,pc,rec_⟩
  rw [site.word] at arr test
  have ar : (Transpose.phases σ.H).arr t.2.1.val u (t.2.2.val%128) w := ⟨t,i,_,site,rfl,arr⟩
  refine ⟨seen,.inr ⟨⟨w,ar⟩,?_⟩⟩
  have rule := (Transpose.recordings σ.frame C).rules
  obtain ⟨z,word⟩ := rule.word _ ⟨w,.inl ⟨_,_,ar⟩⟩
  have same : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    refine Iff.trans ?_ (word.arr _ ⟨_,_,ar⟩ l)
    change l ∈ σ.X.fp b ↔ l ∈ σ.H.X.fp w
    rw [fp_own test,fp_own arr]
    rfl
  have phase := ((rule.good σ.H.ok w).arr ar).phase
  have value : (d.own 2).phase=u := by
    rw [Exec.rv,Exec.acc?,arr] at phase
    exact phase
  rw [←value]
  exact rule.token_halt σ.H.ok word (rnd.blocked t ht b wait) same rfl test

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.transpose_wait
