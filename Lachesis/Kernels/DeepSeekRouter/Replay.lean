import Kernels.DeepSeekRouter.Observed

/-! # Replaying a walk after the cluster has published its counts

Strengthen the requirements on replies. Keep the old states, including
every nondeterministic choice, up to the first newly unsupported reply.
The endpoint required for the local termination argument is preserved
on the remaining *issued* suffix. -/

namespace Lachesis.Router.History.Prefix
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
  {t : S.Thread} {test strong : Record → Prop} (P : H.Prefix t test)
  {i n : Nat} {z : State}

/-- The agreement needed to transfer a walk ending at n. -/
structure Keeps (U : H.Prefix t strong) (n : Nat) : Prop where
  bound : n ≤ U.cut
  upper : U.cut ≤ P.cut
  boundary : U.state U.cut = P.state U.cut
  smaller : U.cut < P.cut → test (P.recd U.cut) ∧ ¬strong (P.recd U.cut)
  atState : ∀ i ≤ n, U.state i = P.state i
  atRecord : ∀ i < n, U.recd i = P.recd i

theorem Keeps.walk {P : H.Prefix t test} {U : H.Prefix t strong} {rs : Actions}
    {pc m : Nat} {b : Regs} (h : P.Keeps U n)
    (w : P.toTrack.Walk 0 n pc m b rs) : U.toTrack.Walk 0 n pc m b rs := by
  refine ⟨?_,by rw [h.atState _ le_rfl]; exact w.here⟩
  have trans {j xs} (path : P.toTrack.Path 0 j xs) (le : j ≤ n) : U.toTrack.Path 0 j xs := by
    induction path with
    | nil => exact .nil
    | silent p live eq ih =>
      exact (ih (by omega)).silent (by rw [h.atState _ (by omega)]; exact live)
        ((h.atRecord _ (by omega)).trans eq)
    | act p live eq ih =>
      exact (ih (by omega)).act (by rw [h.atState _ (by omega)]; exact live)
        ((h.atRecord _ (by omega)).trans eq)
  exact trans w.path le_rfl

def Tail (z : State) := Issues (S.prog.env t) (P.state P.cut) ((H.runs t).drop P.cut) z

theorem tail_from (tail : P.Tail z) (hi : i ≤ P.cut) :
    Issues (S.prog.env t) (P.state i) ((H.runs t).drop i) z := by
  suffices aux : ∀ j, j ≤ P.cut →
      Issues (S.prog.env t) (P.state (P.cut-j)) ((H.runs t).drop (P.cut-j)) z by
    simpa only [Nat.sub_sub_self hi] using aux (P.cut-i) (by omega)
  intro j
  induction j with
  | zero => exact fun _ => tail
  | succ j ih =>
    intro hj
    have lt : P.cut-(j+1) < P.cut := by omega
    have h := lt.trans_le P.le
    rw [List.drop_eq_getElem_cons h,(List.getElem?_eq_some_iff.mp (P.agree _ lt)).2]
    refine ⟨_,P.next _ (P.running _ lt),?_⟩
    rw [show P.cut-(j+1)+1 = P.cut-j by omega]
    exact ih (by omega)

private theorem first (strong : Record → Prop) (le : n ≤ P.cut)
    (ok : ∀ i < n, test (P.recd i) → strong (P.recd i))
    (sub : ∀ r, strong r → test r) :
    ∃ j, n ≤ j ∧ j ≤ P.cut ∧
      (j < P.cut → test (P.recd j) ∧ ¬strong (P.recd j)) ∧ (∀ i < j, test (P.recd i) → strong (P.recd i)) ∧
      ∀ r, (H.runs t)[j]? = some r → ¬ Follows (S := S) t.1 strong r := by
  classical
  let bad := fun i => i < P.cut ∧ test (P.recd i) ∧ ¬strong (P.recd i)
  by_cases h : ∃ i, bad i
  · let j := Nat.find h
    obtain ⟨lt,yes,no⟩ := Nat.find_spec h
    refine ⟨j,le_of_not_gt (fun h => no (ok _ h yes)),lt.le,fun _ => ⟨yes,no⟩,?_,?_⟩
    · intro i hi hx
      by_contra absent
      exact Nat.find_min h hi ⟨hi.trans lt,hx,absent⟩
    · intro r hr hg
      obtain rfl := Option.some.inj (hr.symm.trans (P.agree _ lt))
      exact no hg.2.2
  refine ⟨P.cut,le,le_rfl,fun x => (lt_irrefl _ x).elim,?_,?_⟩
  · intro i hi hx
    by_contra no
    exact h ⟨i,hi,hx,no⟩
  · intro r hr hg
    exact P.short r hr ⟨hg.1,hg.2.1,sub _ hg.2.2⟩

/-- Restart from the same machine state at the first new cut, preferring
the determined responses from this point on. -/
theorem replay (strong : Record → Prop) (tail : P.Tail z) (le : n ≤ P.cut)
    (ok : ∀ i < n, test (P.recd i) → strong (P.recd i))
    (sub : ∀ r, strong r → test r) :
    ∃ U : H.Prefix t strong, P.Keeps U n ∧ U.Tail z := by
  obtain ⟨j,lo,hi,smaller,right,stop⟩ := P.first strong le ok sub
  have end_ := P.tail_from tail hi
  have step : ∀ r, (H.runs t)[j]? = some r → ∃ w, Next (S.prog.env t) (P.state j) r w := by
    intro r hr
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.drop_eq_getElem_cons lt,(List.getElem?_eq_some_iff.mp hr).2] at end_
    obtain ⟨w,v,_⟩ := end_
    exact ⟨w,v⟩
  let good := Follows (S := S) t.1 strong
  obtain ⟨T,start,_,match_,_⟩ := AllReduce.Track.extend (good := good)
    (rs := []) (s := P.state j) (z := P.state j) rfl (by simp) _ step
  let s (i : Nat) := if i < j then P.state i else T.state (i-j)
  let r (i : Nat) := if i < j then P.recd i else T.recd (i-j)
  have before (i) (h : i ≤ j) : s i = P.state i := by
    rcases h.lt_or_eq with lt|rfl
    · exact ite_eq_left lt
    simp [s,start]
  have next (i) (live : ¬ Exited (S.prog.env t) (s i)) :
      Next (S.prog.env t) (s i) (r i) (s (i+1)) := by
    by_cases lt : i < j
    · rw [before i lt.le,show r i = _ from ite_eq_left lt,before _ lt]
      exact P.next _ (P.running _ (lt.trans_le hi))
    simp only [s,r,ite_eq_right lt,ite_eq_right (show ¬i+1 < j by omega),show i+1-j=i-j+1 by omega] at live ⊢
    exact T.next _ live
  have prefer (i) (can : ∃ a b, Valid (S.prog.env t) (s i) a b ∧ good a) : good (r i) := by
    by_cases lt : i < j
    · obtain ⟨a,b,v,h⟩ := can
      rw [before i lt.le] at v
      have h := P.prefer i ⟨a,b,v,h.1,h.2.1,sub _ h.2.2⟩
      rw [show r i = P.recd i from ite_eq_left lt]
      exact ⟨h.1,h.2.1,right i lt h.2.2⟩
    simp only [s,r,ite_eq_right lt] at can ⊢
    exact T.prefer _ can
  let V : Track (S.prog.env t) good := ⟨s,r,next,prefer⟩
  have at_ : V.state j = P.state j := before j le_rfl
  have rest : Issues (S.prog.env t) (V.state j) ((H.runs t).drop j) z := by rwa [at_]
  have bound : ∀ r, (H.runs t)[j]? = some r →
      V.recd j = r ∨ ∃ w, Valid (S.prog.env t) (V.state j) r w := by
    intro a ha
    rw [at_]
    have eq : V.recd j = T.recd 0 := by simp [V,r]
    rw [eq]
    exact match_ _ ha
  have agrees (i) (lt : i < j) : (H.runs t)[i]? = some (V.recd i) := by
    rw [show V.recd i = P.recd i from ite_eq_left lt]
    exact P.agree i (lt.trans_le hi)
  have running (i) (lt : i < j) : ¬Exited (S.prog.env t) (V.state i) := by
    rw [show V.state i = P.state i from before i lt.le]
    exact P.running i (lt.trans_le hi)
  exact ⟨⟨V,j,hi.trans P.le,(before _ (Nat.zero_le _)).trans P.start,
    agrees,running,⟨_,rest⟩,bound,stop⟩,
    ⟨lo,hi,at_,smaller,fun i h => before i (h.trans lo),fun i h => ite_eq_left (h.trans_le lo)⟩,rest⟩

end Lachesis.Router.History.Prefix
#print axioms Lachesis.Router.History.Prefix.replay
