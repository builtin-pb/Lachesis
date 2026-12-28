import Kernels.FA4SplitContext.MatrixFinishStage

/-! # What can hold a lane of warp 12 after the opening barrier -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish
open Soft (Pulse Prefix)

def Peer (H : History c S p f a) (t : S.Thread) (n : Nat) :=
  ∃ m, 8≤ m ∧ m< n ∧ Ahead H t (m+1) ∧ Soft.Missing H t m ∧ (n≤ m+1 → Retired H t)

def Parity (σ : Stall c S p f a) (t : S.Thread) (xs : List (Entry Location)) :=
  ∃ fuel z, ∃ P : Combine.Path σ.H t xs z fuel, ∃ i j pc fp odd b,
    xs[j]?=some (Tile.observe pc fp odd) ∧ Combine.Point P i j ∧ Prefix σ.H t xs j ∧
    σ.Waiting t b ∧ Soft.Testing σ t b i fp odd

def Closing (H : History c S p f a) (t : S.Thread) (n : Nat) :=
  Ahead H t (n-1) ∧ Retired H t ∧ ¬(Gate.phases H).Filled t.2.1.val 1

theorem Ahead.now (h : Ahead H t m) (own : W15.Joined H t m) : Ahead H t (m+1) := by
  intro n lo lt
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|less
  · exact own
  exact h n lo less

theorem beyond_gate (F : Frame H) (ht : t.1.val=1)
    (pre : Prefix H t (cmds c t xs) j)
    (late : gateIndex c t xs < j) : Retired H t := by
  obtain ⟨_,_,_,_,_,_,hr,hs,ok,vis⟩ := pre.entry late at_gate
  exact seen F ht (pc:=2160) rfl hr hs ok vis

theorem gate_wait (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b)
    (hr : (σ.H.runs t)[i]?=some r)
    (hs : (gate t).shape m r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (held : o.op.blocks) :
    W15.Joined σ.H t m ∧ (Soft.Missing σ.H t m ∨ Retired σ.H t ∧
      ¬(Gate.phases σ.H).Filled t.2.1.val 1) := by
  obtain ⟨met,miss|⟨s,v,a,pc,rec_,arr,test⟩⟩ := named_wait rnd ht wait hr hs ev hit held
  · exact ⟨met,.inl miss⟩
  have raw : Gate.Hit σ.H t i 1 := ⟨s,v,true,rec_,by rw [pc];rfl,by simp⟩
  have bar : (S.prog.env t).bar 2 = Gate.loc t.2.1.val := by rw [History.bar,ht];rfl
  rw [bar] at arr test
  have inc : ownAt σ.H.runs t i 2 0 = some (Gate.inc t.2.1.val (v.own 2)) := by
    rw [ownAt,rec_,bar];rfl
  exact ⟨met,.inr ⟨⟨a,t,i,_,Gate.located σ.frame ht arr raw,rfl,arr⟩,
    Gate.incomplete σ.frame ht wait.1 (rnd.blocked t ht b wait) raw test inc⟩⟩

theorem halt (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (full : (Gate.phases σ.H).Filled t.2.1.val 0)
    (course : Route σ.H t xs n) (wait : σ.Waiting t b) :
    Peer σ.H t n ∨ Closing σ.H t n ∨ Parity σ t xs := by
  obtain ⟨_,⟨fuel,run⟩,total,mid,rfl,pulse⟩ := course
  obtain ⟨_,P,i,j,y,r,k,l,o,pt,get,after_,pre,hs,hr,ev,hit,held⟩ :=
    Soft.pending_record run rnd ht wait
  have lo := beyond rnd ht hw full wait hr get after_ hs ev hit held
  have ahead := progress pulse ht lo pre
  have low := (started_count σ.H (xs:=mid) ht).symm.trans_le (Soft.meetings_mono _ lo)
  have mark := gate_count (c:=c) (t:=t) (xs:=mid)
  rw [total] at mark
  have peer (one : y.meets=1) (seen : W15.Joined σ.H t (meetings ((cmds c t mid).take j)))
      (miss : Soft.Missing σ.H t (meetings ((cmds c t mid).take j))) : Peer σ.H t n := by
    have bound := W15.before_meet get (List.getElem?_eq_some_iff.mp get).1
    rw [List.take_length,total,one] at bound
    refine ⟨_,low,bound,ahead.now seen,miss,?_⟩
    intro near
    refine beyond_gate σ.frame ht pre ?_
    by_contra! no
    have := Soft.meetings_mono (cmds c t mid) no
    omega
  rcases past pulse lo get with reg|⟨rfl,rfl⟩
  · obtain ⟨st,hs',hb⟩ := Option.bind_eq_some_iff.mp hit
    have block := rnd.blocked t ht b wait
    cases reg.delay hs hs' _ (List.mem_of_getElem? hb) held with
    | peer sent one =>
      exact .inl (peer one (Soft.posted wait sent hr ev) (Soft.peer_missing ht block ev))
    | group site =>
      subst y
      exact (Gate.opening_lacks σ.frame ht wait.1 block rfl hs hr ev hit full).elim
    | test site =>
      subst y
      exact .inr (.inr ⟨_,_,P,_,_,_,_,_,_,get,pt,pre,wait,W15.parity_wait hs hr ev hit rfl⟩)
  obtain ⟨seen,miss|⟨arr,gap⟩⟩ := gate_wait rnd ht wait hr hs ev hit held
  · exact .inl (peer rfl seen miss)
  refine .inr (.inl ⟨?_,arr,gap⟩)
  rw [←mark,show ∀ q : Nat, q+2-1=q+1 by intro q;omega]
  exact ahead.now seen

theorem passed (ht : t.1.val=1) (course : Route σ.H t xs n) (exit : σ.Finished t) :
    Ahead σ.H t n ∧ Retired σ.H t := by
  obtain ⟨_,⟨_,run⟩,total,mid,rfl,pulse⟩ := course
  have pre := Soft.finished_prefix run exit
  have lt := (List.getElem?_eq_some_iff.mp (at_gate (c:=c) (t:=t) (xs:=mid))).1
  have enough : (beforeRead c t).length ≤ (cmds c t mid).length := by simp [cmds]
  have yes := progress pulse ht enough pre
  rw [List.take_length,total] at yes
  exact ⟨yes,beyond_gate σ.frame ht pre lt⟩

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Finish.halt
