import Kernels.FA4SplitContext.MatrixProgressBank
import Kernels.FA4SplitContext.CorrOverlayComplete

/-! # Testing the latest visible phase at the stall -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec Classical
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
variable {odd : Bool} {b : σ.E} {o : Nat} {fp : List Location}

theorem Pending.test {pc : Nat} (h : Pending σ t xs j) (get : xs[j]?=some (observe pc fp odd)) :
    ∃ n z, ∃ P : Combine.Path σ.H t xs z n, ∃ i b, σ.Waiting t b ∧
      Combine.Point P i j ∧ Soft.Testing σ t b i fp odd := by
  obtain ⟨_,_,_,_,P,i,b,wait,pt,x,hit,r,hs,hr,k,l,q,ev,mem,block⟩ := h
  have eq := Option.some.inj (hit.symm.trans get)
  subst x
  exact ⟨_,_,P,i,b,wait,pt,W15.parity_wait hs hr ev mem block⟩

theorem Reached.observe {pc : Nat} (R : Reached σ group xs' lo)
    (get : ∀ ⦃t⦄, group t → (xs' t)[lo t]?=some (Tile.observe pc (shared t.2.1.val o 8) odd))
    (yes : ∀ ⦃t⦄, group t → ∀ ⦃i b⦄, σ.Waiting t b →
      Soft.Testing σ t b i (shared t.2.1.val o 8) odd → False) :
    Reached σ group xs' (fun t => lo t+1) := by
  refine R.next (cmd:=fun t => Tile.observe pc (shared t.2.1.val o 8) odd)
    (n:=0) get (fun _ _ => rfl) ?_
  intro t ht h
  obtain ⟨_,_,_,_,_,wait,_,test⟩ := h.test (get ht)
  exact yes ht wait test

theorem answered {A : Finset σ.H.E} {z : σ.H.E} {cap : MbCount}
    (blocked : σ.X.Blocked σ.D σ.G b)
    (test : Soft.Testing σ t b i (shared t.2.1.val o 8) odd)
    (word : σ.H.X.MbWord A z cap) (loc : σ.H.X.fp z = shared t.2.1.val o 8)
    (done : Cond.eval (.parity odd) (.mbar (MbState.after cap.1 A.card)) = some true) : False := by
  obtain ⟨v,y,ev,sample⟩ := test
  have fp : σ.X.fp b = shared t.2.1.val o 8 := by
    rw [fp_own ev];simp only [Ev.fp,shared,List.map_map];rfl
  have solved : σ.X.AnswersLast σ.G b := by
    refine ⟨.mbar (MbState.after cap.1 A.card),rfl,?_,?_,?_⟩
    · obtain ⟨l,hz⟩ := word.byte
      obtain ⟨w,ww,hit,last⟩ := (word.last σ.ok hz).1
      exact ⟨w,l,by rw [In,fp,←loc];exact hz,ww,hit,last⟩
    · intro u l here wr hit last
      have hz : σ.H.X.In z l := by rw [In,loc];rwa [In,fp] at here
      exact (word.last σ.ok hz).2 _ wr hit last
    simp [acc?,ev,Op.withVal,Op.answers,done]
  exact solved.not_blocked blocked

theorem sample (wait : σ.Waiting t b) (test : Soft.Testing σ t b i (shared t.2.1.val o 8) odd) :
    ∃ e, σ.H.X.fp e = shared t.2.1.val o 8 ∧ σ.H.X.Reads e ∧ σ.H.X.obj e := by
  obtain ⟨v,y,ev,raw⟩ := test
  obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (j:=0) (.inr ⟨rfl,by decide⟩) raw
  let q : σ.H.E := e
  have he' : σ.H.X.ev q = .own t (t,i) 0
      (.acc ⟨shared t.2.1.val o 8,.read (.strong .relaxed .cta) (.test (.parity odd)) y⟩) := he
  refine ⟨q,W15.shared_fp he',?_,?_⟩
  · rw [Exec.Reads,acc?,he'];rfl
  rw [Exec.obj,acc?,he'];rfl

open Corr.Fix.Overlay

theorem Bank.mature (A : Bank σ t B) (hu : h<2)
    (paid : ∃ e, Signal σ.H t.2.1.val h e) (lane : Lane t.2.1.val 2 u)
    (wait : σ.Waiting u b) (test : Soft.Testing σ u b i (shared u.2.1.val (160+8*h) 8) false) :
    False := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  have live := Soft.live_of_owner σ.H (A.owner.trans lane.cta.symm)
  obtain ⟨Y,z,word,loc,bound,_⟩ := occupied σ.frame D G R live hu (sample wait test)
  rw [←lane.cta] at paid
  obtain ⟨e,_,d,_,_,_,_,_,_,ev⟩ := paid
  have fp : σ.H.X.fp e=σ.H.X.fp z := by rw [loc,fp_unit ev];simp only [Access.signal,shared,List.map_map];rfl
  have rd : σ.H.X.Reads e := by rw [Exec.Reads,acc?,ev];rfl
  have wr : σ.H.X.Writes e := by rw [Exec.Writes,acc?,ev];rfl
  obtain ⟨l,hl⟩ := word.byte
  have mem : e ∈ Y := by
    rcases word.writes e wr ⟨l,by rw [In,fp];exact hl,hl⟩ with init|eq|m
    · exact (rd.not_init init).elim
    · exact (word.not_reads_init (eq ▸ rd)).elim
    exact m
  have pos := Finset.card_pos.mpr (show Y.Nonempty from ⟨e,mem⟩)
  apply answered (A.round.blocked u lane.launch b wait) test word loc
  rw [show Y.card=1 by omega];rfl

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
