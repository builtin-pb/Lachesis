import Kernels.TopkMask.Entry
import Kernels.TopkMask.RangeRead
import Kernels.TopkMask.Bar

/-! # Locating an executed action in its thread's script

The prefix need only cover the admitted events. An arbitrary suffix
after a blocked instruction may contain a bad parameter read. Such a
read is never an event in the admitted prefix. On a graph of all the
issued records the bound therefore applies to the whole list. -/

namespace Lachesis.TopkMask.History
open Front Flow
variable {S : Launches} (H : History S) (t : S.Thread)

/-- Parameter agreement up to the last issued record. -/
def Params : Prop :=
  ∀ (i : Nat) r, (H.runs t)[i]? = some r → ¬Entry.refused t r

theorem params_of_execution (he : S.prog.Executes H.runs H.X) : H.Params t := by
  rintro i r hr ⟨j,p,v,hp,rfl,ne⟩
  exact ne (H.executed_param he hp hr)

private theorem before_bad {n k i : Nat} {x} {e : H.E} {r : Record}
    (he : H.X.ev e = .own t (t,n) k x)
    (hr : (H.runs t)[i]? = some r) (bad : Entry.refused t r) : n < i := by
  obtain ⟨j,p,v,hp,rfl,ne⟩ := bad
  rcases Nat.lt_trichotomy i n with h|rfl|h
  · exact (ne (H.earlier_param hp hr he h)).elim
  · obtain ⟨i',l,hq,atEv⟩ := H.own he
    have eq : i = i' := congrArg Prod.snd hq
    subst i'
    simp only [ownAt, hr, paramRecord, Option.bind_some] at atEv
    cases k <;> cases l <;> simp at atEv
    subst x
    exact (ne (H.param_load hp he)).elim
  · exact h

/-- A strictly increasing map from the actions in a script to actual
instruction positions. Its domain of agreement is [0,count). -/
structure Trail (route : Route) where
  answers : Replies
  count : Nat
  pos : Nat → Nat
  inc : StrictMono pos
  size : count ≤ (route 0 answers).length
  record : ∀ {j pc r}, j < count → (route 0 answers)[j]? = some (pc,r) →
    (H.runs t)[pos j]? = some r
  cover : ∀ {e i k x}, H.X.ev e = .own t (t,i) k x →
    ∃ j < count, ∃ pc r, ∃ l : Nat, (route 0 answers)[j]? = some (pc,r) ∧
      pos j = i ∧ (r.own[k]?).bind (·[l]?) = some x

variable {H t} {route : Route} {bound : Nat} {z : State}

private theorem aligned {pre post : List Record} {acts : List (Nat × Record)}
    {o : Replies} {suffix : List (Nat × Record)}
    (runs : H.runs t = pre ++ post)
    (inPre : ∀ {e i k x}, H.X.ev e = .own t (t,i) k x → i < pre.length)
    (a : Script.Align pre acts) (eq : route 0 o = acts ++ suffix) :
    ∃ T : H.Trail t route, T.count = acts.length ∧ T.answers = o := by
  obtain ⟨f, mono, get, inv⟩ := a.positions
  refine ⟨⟨o, acts.length, f, mono, by rw [eq, List.length_append]; omega, ?_, ?_⟩, rfl, rfl⟩
  · intro j pc r hj h
    rw [eq, List.getElem?_append_left hj] at h
    have hg := get j pc r h
    rw [runs, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1]
    exact hg
  · intro e i k x he
    have hi := inPre he
    obtain ⟨i', l, hq, hm⟩ := H.own he
    have ie : i = i' := congrArg Prod.snd hq
    subst i'
    rw [ownAt, runs, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at hm
    have hne : pre[i] ≠ ⟨[],[]⟩ := by
      intro hz
      rw [hz] at hm
      simp at hm
    obtain ⟨j, pc, hj, hf⟩ := inv i pre[i] (List.getElem?_eq_getElem hi) hne
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨j, lt, pc, pre[i], l, by rw [eq, List.getElem?_append_left lt, hj], hf, hm⟩

/-- For a stall take the final state in its given run. This avoids
any claim that the choice of that state is unique. -/
theorem locate (H : History S) (t : S.Thread)
    (sim : Sim (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) (Entry.refused t))
      bound (S.prog.env t).start route)
    (issued : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z) :
    ∃ T : H.Trail t route, H.Params t →
      (H.runs t).length ≤ bound ∧
      ((∀ r y, ¬Valid (S.prog.env t) z r y) →
        Exited (S.prog.env t) z ∧ T.count = (route 0 T.answers).length) := by
  obtain ⟨pre,post,tags,m,q,hr,hl,path,stop⟩ := walk sim (fun _ _ h => h.1) issued
  let o : Replies := fun _ => (Told.all,Pick.all)
  obtain ⟨acts,w,a,eq⟩ := Script.extend_path path o
  change route 0 w = acts ++ q m o at eq
  rcases stop with ⟨rfl,_,more⟩|⟨_,r,rs,tg,rfl,bad⟩
  · have hpre : H.runs t = pre := by simpa using hr
    have all : ∀ {e i k x}, H.X.ev e = .own t (t,i) k x → i < pre.length := by
      intro e i k x he
      obtain ⟨i',l,hq,hown⟩ := H.own he
      have ie : i = i' := congrArg Prod.snd hq
      subst i'
      rw [ownAt, hpre] at hown
      by_contra! hn
      rw [List.getElem?_eq_none hn] at hown
      contradiction
    obtain ⟨T,size,ans⟩ := aligned hr all a eq
    refine ⟨T, fun _ => ⟨by rw [hpre]; exact hl, fun no => ?_⟩⟩
    rcases more with ⟨r,y,hv⟩|done
    · exact (no r y hv).elim
    have endq : q m o = [] := by
      have h := done.2 m o
      exact h
    exact ⟨done.1, by rw [size, ans, eq, endq, List.append_nil]⟩
  · have hbad : Entry.refused t r := bad
    have hget : (H.runs t)[pre.length]? = some r := by simp [hr]
    obtain ⟨T,_,_⟩ := aligned hr (fun he => H.before_bad t he hget hbad) a eq
    exact ⟨T, fun hp => False.elim (hp _ _ hget hbad)⟩

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.locate
