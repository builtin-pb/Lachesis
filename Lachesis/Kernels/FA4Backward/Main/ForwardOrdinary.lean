import Kernels.FA4Backward.Main.ForwardExact

/-! # Counting normal warp arrivals when the execution is stalled

Besides the first arrival no instruction outside the allocator has a
second arrival at the meeting word. A tensor issue shifts both stages
by one. The cluster arrival is on a different word. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Exec Named Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1150000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record}
  {m pc x d : Nat} {p : Point} {a : Act} {v : Told}
  {ord test : Bool} {tail : List (List (Ev Place))}

def Ordinary (t : S.Thread) (m : Nat) (r : Record) : Prop :=
  ∃ d : Nat,
    (∀ i j s u, (r.own[i]?).bind (·[j]?) =
      some (Ev.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none u⟩) →
        i = d ∧ j = 1) ∧
    (r.fails = false → ∃ s u, (r.own[d+1]?).bind (·[0]?) =
      some (Ev.acc ⟨[(S.prog.env t).meet full m],
        .read s (.wait (.reached ((S.prog.env t).peers full))) u⟩))

namespace Ordinary

def Separate (t : S.Thread) (m : Nat) (tail : List (List (Ev Place))) :=
  ∀ s u, Ev.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none u⟩ ∉ tail.flatten

private theorem normal (h : Separate t m tail) :
    Ordinary t m ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=m} full x ord v ++ tail,[]⟩ := by
  refine ⟨0,?_,fun _ => ⟨_,_,rfl⟩⟩
  intro i j s u atJ
  rcases i with _|_|i
  · rcases j with _|_|j <;> simp [syncEvs,meetEv] at atJ ⊢
  · cases j <;> simp [syncEvs,meetEv] at atJ
  exact (h s u (Script.member (r:=⟨tail,[]⟩) (k:=i) (j:=j) atJ)).elim

private theorem failed (h : Ordinary t m r) : Ordinary t m r.fail := by
  obtain ⟨d,once,_⟩ := h
  refine ⟨d,?_,fun good => ?_⟩
  · intro i j s u atJ
    rcases fail_at.mp atJ with ok|⟨_,_,eq⟩
    · exact once _ _ _ _ ok
    cases eq
  exact (Bool.noConfusion (good.symm.trans (StepOut.fails_iff.mpr
    ⟨[.fail], List.mem_append_right _ (.head _),.head _⟩)))

private theorem absent :
    Ordinary t m (⟨[[meetEv (S.prog.env t) {pc:=pc,meets:=m} full x v.ins]],[]⟩ : Record).fail := by
  refine ⟨0,?_,fun bad => by cases bad⟩
  intro i j s u atJ
  rcases i with _|_|i <;> cases j <;> simp [StepOut.fail,meetEv] at atJ


private theorem joined (h : Separate t m tail) :
    Ordinary t m (Main.sync t m pc x ord v tail test) := by
  unfold Main.sync
  dsimp only
  split
  · exact normal h
  exact absent (v:=v)

private theorem shuffled {q : Fin 32} :
    Ordinary t m (shuffleRecord t m pc x q v) := by
  unfold shuffleRecord
  dsimp only
  have ok : Ordinary t m
      ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=m} full (x % 2^32) false v,[]⟩ :=
    normal (tail:=[]) (by simp [Separate])
  split
  · split
    · exact ok
    exact failed ok
  exact absent (v:=v)

private theorem issued {op : AsyncOp} {xs : List (Lachesis.Access Place Nat .unit)} :
    Ordinary t m (Reduce.issue t m pc x v op xs) := by
  let r := Main.sync t m pc (Reduce.address t x) false v [] (ArgOk (Reduce.address t x) v.ins)
  obtain ⟨d,once,wait⟩ : Ordinary t m r := joined (by simp [Separate])
  refine ⟨d+1,?_,?_⟩
  · intro i j s u atJ
    cases i with
    | zero => cases j <;> simp [Reduce.issue] at atJ
    | succ i =>
      have eq := once i j s u atJ
      exact ⟨congrArg Nat.succ eq.1,eq.2⟩
  intro good
  have ok : r.fails = false := by
    simpa [Reduce.issue,r,StepOut.fails] using good
  exact wait ok


theorem of_point (h : Active D t) (act : Named.Site t a)
    (hp : point a = some p) (hx : Named.line p ≠ 761)
    (sh : shape t a m r) : Ordinary t m r := by
  cases act with
  | plain | load => cases hp
  | take => cases hp; exact (hx rfl).elim
  | stop | give =>
    obtain ⟨⟨_,_,_,rfl⟩,_⟩ := sh
    apply joined
    simp only [Alloc.giveUp,Alloc.free]
    split_ifs <;> simp [Separate]
  | elect | tcWait | warpBarrier =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact joined (by simp [Separate])
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    exact shuffled
  | send | recv | first =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    apply joined
    simp [Separate,Main.send,Main.recv,regJoin,Cluster.round_word h,Cluster.word,shuffle_slot]
  | @bar pc b w =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    apply joined
    cases w <;> simp [Separate,counted,barEvs]
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact issued
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
    exact issued

end Ordinary
end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Ordinary.of_point
