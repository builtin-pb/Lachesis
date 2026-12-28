import Kernels.FA4SplitContext.CorrReads
import Kernels.FA4SplitContext.SoftHalt

/-! # The two meetings before the opening CTA barrier

The softmax and correction lanes use the same three actions after
startup. A successful barrier and a pending barrier both include the
warp post and the counted arrival. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile Exec
open Matrix.Gate (phases inc Hit)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {xs : List (Entry Location)} {i j k m n pc l : Nat} {r : Record}
  {o : Access Location Empty .thread}

def Entered (H : History c S p f a) (t : S.Thread) :=
  ∃ e, (phases H).arr t.2.1.val 0 t.2.2.val e

def EntryStatus (H : History c S p f a) (t : S.Thread) (m : Nat) :=
  W15.Joined H t m ∧ (Missing H t m ∨
    W15.Joined H t (m+1) ∧ (Missing H t (m+1) ∨ Entered H t))

theorem entered_at {w : H.E} {s : State} {u : Told}
    (F : Frame H) (ht : t.1.val=1)
    (zero : Matrix.Gate.rank (t.2.2.val/32) (Matrix.Gate.region s.pc)=0)
    (hr : (H.runs t)[i]?=some (Matrix.Gate.mark (S.prog.env t) s u true))
    (ev : H.X.ev w = .own t (t,i) 2 (inc t.2.1.val (u.own 2))) :
    Entered H t := by
  have raw : Hit H t i 0 := ⟨s,u,true,hr,zero,fun _ => rfl⟩
  exact ⟨w,t,i,_,Matrix.Gate.located F ht ev raw,rfl,ev⟩

theorem enter_visible (F : Frame H) (ht : t.1.val=1)
    (zero : Matrix.Gate.rank (t.2.2.val/32) (Matrix.Gate.region pc)=0)
    (hr : (H.runs t)[i]?=some r)
    (hs : (Prepare.named (S.prog.env t) pc 2 416 true).shape m r)
    (ok : (Prepare.named (S.prog.env t) pc 2 416 true).reply r)
    (vis : H.Visible t i r) :
    W15.Joined H t m ∧ Entered H t := by
  obtain ⟨s,u,rfl,rfl,rfl⟩ := Prepare.named_done hs ok
  obtain ⟨a,ha⟩ := vis (k:=0) (j:=1) rfl
  obtain ⟨w,hw⟩ := vis (k:=2) (j:=0) rfl
  have eq : (S.prog.env t).bar 2 = Matrix.Gate.loc t.2.1.val := by rw [History.bar,ht]; rfl
  refine ⟨⟨a,_,_,_,_,ha⟩,entered_at (w:=w) (s:=s) (u:=u) F ht zero hr ?_⟩
  change H.X.ev w = .own t (t,i) 2 (.acc ⟨[(S.prog.env t).bar 2],
    .rmw (.strong (.relaxed,.release) .cta) (.bar (416,none) 0 416 1) none (u.own 2)⟩) at hw
  rw [eq] at hw
  exact hw

theorem enter_wait (F : Frame σ.H) (ht : t.1.val=1)
    (zero : Matrix.Gate.rank (t.2.2.val/32) (Matrix.Gate.region pc)=0)
    (wait : σ.Waiting t b) (blocked : σ.X.Blocked σ.D σ.G b)
    (hr : (σ.H.runs t)[i]?=some r)
    (hs : (Prepare.named (S.prog.env t) pc 2 416 true).shape m r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (block : o.op.blocks) :
    W15.Joined σ.H t m ∧ (Missing σ.H t m ∨ Entered σ.H t) := by
  obtain ⟨s,u,rfl,rfl,rfl|⟨rfl,_⟩⟩ := hs
  · have bar : (S.prog.env t).bar 2 = Matrix.Gate.loc t.2.1.val := by rw [History.bar,ht]; rfl
    have raw : ownAt σ.H.runs t i 2 0 = some (inc t.2.1.val (u.own 2)) := by
      rw [ownAt,hr,bar]; rfl
    have send : Sent (S.prog.env t) s.meets (Matrix.Gate.mark (S.prog.env t) s u true) 0 :=
      ⟨_,_,rfl⟩
    have warp : ownAt σ.H.runs t i 0 1 = some
        (.acc ⟨[(S.prog.env t).meet full s.meets],.rmw .weak .rendezvousArrive none (u.own 0)⟩) := by
      rw [ownAt,hr]; rfl
    rcases k with _|_|_|_|k <;> rcases l with _|_|l <;>
      simp [syncEvs,barEvs,meetEv] at hit
    all_goals subst o
    all_goals first | contradiction | skip
    · exact ⟨posted wait send hr ev,.inl (peer_missing ht blocked ev)⟩
    obtain ⟨w,hw⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) raw
    obtain ⟨a,ha⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) warp
    exact ⟨⟨a,_,_,_,_,ha⟩,.inr (entered_at (s:=s) (u:=u) F ht zero hr hw)⟩
  rcases k with _|_|k <;> rcases l with _|l <;> simp [StepOut.fail,meetEv] at hit

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.enter_wait
