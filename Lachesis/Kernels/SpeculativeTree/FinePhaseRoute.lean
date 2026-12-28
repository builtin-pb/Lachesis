import Kernels.SpeculativeTree.FinePhaseJoin

/-! # A preferred path through several phases of a final thread

The cut is at most the current end. If it has fallen strictly behind
the end then the record there, when issued, failed that phase's test.
No later phase can move the cut past such a record. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Flow

variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (H : History S ds n calls) (t : S.Thread)

structure Route (j : Nat) (allows : Nat → Record → Prop)
    extends Track (S.prog.env t) (fun _ => True) where
  cut : Nat
  before : cut ≤ j
  le : cut ≤ (H.runs t).length
  start : state 0 = (S.prog.env t).start
  agree : ∀ i, i < cut → (H.runs t)[i]? = some (recd i)
  running : ∀ i, i < cut → ¬Exited (S.prog.env t) (state i)
  suffix : ∃ z, Issues (S.prog.env t) (state cut) ((H.runs t).drop cut) z
  stops : Stopping (S.prog.env t) (S.prog.env t).start (H.runs t) →
    Stopping (S.prog.env t) (state cut) ((H.runs t).drop cut)
  boundary : cut < j → ∀ r, (H.runs t)[cut]? = some r →
    recd cut = r ∨ ∃ z, Valid (S.prog.env t) (state cut) r z
  short : cut < j → ∀ r, (H.runs t)[cut]? = some r →
    ¬Follows (S:=S) t.1 (allows cut) r

include H in
theorem ready : Nonempty (H.Route t 0 (fun _ _ => True)) := by
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  let T : Track (S.prog.env t) (fun _ => True) := ⟨P.state,P.recd,P.next,fun _ _ => trivial⟩
  refine ⟨⟨T,0,le_rfl,Nat.zero_le _,P.start,by simp,by simp,?_,?_,by simp,by simp⟩⟩
  change ∃ z, Issues _ (P.state 0) _ z
  rw [P.start,List.drop_zero]
  exact H.issued.1 t
  change _ → Stopping _ (P.state 0) _
  rw [P.start,List.drop_zero]
  exact id

namespace Route
variable {H : History S ds n calls} {t : S.Thread} {j k : Nat}
  {allows : Nat → Record → Prop} (P : H.Route t j allows) (allow : Record → Prop)

def rest := if P.cut = j then (H.runs t).drop j else []

abbrev NextPhase := Phase (S.prog.env t) (Follows (S:=S) t.1 allow) (P.state j) P.rest

theorem nextPhase : Nonempty (P.NextPhase allow) := by
  have h : ∃ z, Issues (S.prog.env t) (P.state j) P.rest z := by
    unfold rest
    split
    · rename_i h
      have s := P.suffix
      rwa [h] at s
    · exact ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := h
  exact Phase.choose _ hz

def extend (allows : Nat → Record → Prop) (j : Nat) (allow : Record → Prop) (i : Nat) :=
  if i < j then allows i else allow

variable {allow : Record → Prop} (Q : P.NextPhase allow)

private theorem joinedStart : (Phase.join P.toTrack j Q).state 0 = (S.prog.env t).start :=
  (Phase.state_left _ _ _ (Nat.zero_le j)).trans P.start

private theorem earlier (k : Nat) (h : P.cut < j) :
    ∃ R : H.Route t (j+k) (extend allows j allow), R.toTrack = Phase.join P.toTrack j Q := by
  refine ⟨⟨Phase.join P.toTrack j Q,P.cut,by omega,P.le,joinedStart P Q,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    rw [Phase.recd_left _ _ _ (hi.trans h)]
    exact P.agree i hi
  · intro i hi
    rw [Phase.state_left _ _ _ (hi.trans h).le]
    exact P.running i hi
  · rw [Phase.state_left _ _ _ h.le]
    exact P.suffix
  · rw [Phase.state_left _ _ _ h.le]
    exact P.stops
  · intro _ r hr
    rw [Phase.state_left _ _ _ h.le,Phase.recd_left _ _ _ h]
    exact P.boundary h r hr
  · intro _ r hr
    rw [extend,ite_eq_left h]
    exact P.short h r hr

private theorem current (k : Nat) (h : P.cut = j) :
    ∃ R : H.Route t (j+k) (extend allows j allow), R.toTrack = Phase.join P.toTrack j Q := by
  let i := min k Q.cut
  have le : i ≤ Q.cut := Nat.min_le_right _ _
  have lt : j+i < j+k → i = Q.cut := by unfold i; omega
  have hj : j ≤ (H.runs t).length := h ▸ P.le
  have hrest : P.rest = (H.runs t).drop j := ite_eq_left h
  have hget (a : Nat) : P.rest[a]? = (H.runs t)[j+a]? := by rw [hrest,List.getElem?_drop]
  have hdrop (a : Nat) : P.rest.drop a = (H.runs t).drop (j+a) := by rw [hrest,List.drop_drop]
  have hlength : P.rest.length = (H.runs t).length-j := by rw [hrest,List.length_drop]
  have earlier : ∀ a < i, (H.runs t)[j+a]? = some (Q.recd a) := by
    intro a ha
    have e := Q.agree a (ha.trans_le le)
    rwa [hget] at e
  have limit : j+i ≤ (H.runs t).length := by
    have bound := Q.le
    rw [hlength] at bound
    omega
  refine ⟨⟨Phase.join P.toTrack j Q,j+i,Nat.add_le_add_left (Nat.min_le_left _ _) _,
    limit,joinedStart P Q,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro a ha
    rcases lt_or_ge a j with ea|ea
    · rw [Phase.recd_left _ _ _ ea]
      exact P.agree a (by omega)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le ea
    rw [Phase.recd_right]
    exact earlier _ (by omega)
  · intro a ha
    rcases lt_or_ge a j with ea|ea
    · rw [Phase.state_left _ _ _ ea.le]
      exact P.running a (by omega)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le ea
    rw [Phase.state_right]
    exact Q.running _ (by omega)
  · rw [Phase.state_right]
    have e := Q.suffix i le
    rwa [hdrop] at e
  · intro done
    rw [Phase.state_right,←hdrop]
    refine Q.stops ?_ i le
    have stops := P.stops done
    rw [h] at stops
    rw [hrest]
    exact stops
  · intro hb r hr
    rw [Phase.recd_right,Phase.state_right,lt hb]
    apply Q.boundary r
    rwa [hget,←lt hb]
  · intro hb r hr
    rw [extend,ite_eq_right (by omega)]
    apply Q.short r
    rwa [hget,←lt hb]

theorem beginAt {pc m : Nat} {b : Regs} {xs : List (Nat × Record)}
    (B : P.toTrack.Walk 0 j pc m b xs) : Q.toTrack.Walk 0 0 pc m b [] :=
  ⟨.nil,by rw [Q.start]; exact B.here⟩

theorem join {pc m : Nat} {b : Regs} {xs ys : List (Nat × Record)}
    (B : P.toTrack.Path 0 j xs)
    (A : Q.toTrack.Walk 0 k pc m b ys) :
    ∃ R : H.Route t (j+k) (extend allows j allow),
      R.toTrack.Walk 0 (j+k) pc m b (xs ++ shift j ys) := by
  obtain ⟨R,h⟩ := P.before.lt_or_eq.elim (earlier P Q k) (current P Q k)
  refine ⟨R,?_⟩
  rw [h]
  exact Phase.walk P.toTrack j Q B A

end Route
end Lachesis.SpeculativeTree.History
