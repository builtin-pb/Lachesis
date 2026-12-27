import Kernels.MoeDispatch.Prefix
import Kernels.MoeDispatch.Combine.Read

/-! # The first record requiring justification

An argument cannot disagree with the host. This leaves only refused
meetings and data loads selected for checking. If either occurs before
an observed event, its first stage must itself have been observed. -/

namespace Lachesis.Dispatch
open Front Exec

def Checks (allow : Record → Prop) : Prop :=
  ∀ r, ¬allow r → ∃ l v, r = oneRead l v

theorem checks_none : Checks (fun _ => True) := fun _ h => (h trivial).elim

namespace History.Prefix
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} (P : H.Prefix t allow)

def Accepts : Prop :=
  ∀ l x ins, (H.runs t)[P.cut]? = some (refused l x ins) →
    ¬∃ e, H.X.ev e = .own t (t,P.cut) 0 (.meet l x ins)

def Agrees : Prop :=
  ∀ l v, (H.runs t)[P.cut]? = some (oneRead l v) →
    ∀ e, H.X.ev e = .own t (t,P.cut) 0 (.acc ⟨l,.read .weak .ret v⟩) → allow (oneRead l v)

theorem agrees_none (P : H.Prefix t (fun _ => True)) : P.Agrees := fun _ _ _ _ _ => trivial

theorem refused_or_read (hc : Checks allow) {κ : Fin S.launches.length} {r}
    (bad : ¬ Follows (S := S) κ allow r) :
    (∃ l x ins, r = refused l x ins) ∨ ∃ l v, r = oneRead l v := by
  rw [Follows] at bad
  rcases not_and_or.mp bad with wrong|bad
  · unfold Supplied at wrong
    push Not at wrong
    obtain ⟨j,p,o,n,v,_,_,eq,_⟩ := wrong
    exact .inr ⟨paramBytes (S := S) κ p o n,v,eq⟩
  rcases not_and_or.mp bad with refusal|wrong
  · push Not at refusal
    exact .inl refusal
  exact .inr (hc r wrong)

theorem aligned (hc : Checks allow) (ha : P.Accepts) (hs : P.Agrees) : P.Aligned := by
  have safe (lt : P.cut < (H.runs t).length)
      (first : ∀ v, ownAt H.runs t P.cut 0 0 = some v → ∃ a, H.X.ev a = .own t (t,P.cut) 0 v) :
      False := by
    have here := List.getElem?_eq_getElem lt
    have bad := P.short _ here
    rcases refused_or_read hc bad with ⟨l,x,ins,eq⟩ | ⟨l,v,eq⟩
    · have hr := here.trans (congrArg some eq)
      exact ha l x ins hr (first _ (by rw [ownAt,hr]; rfl))
    · have hr := here.trans (congrArg some eq)
      obtain ⟨a,he⟩ := first (.acc ⟨l,.read .weak .ret v⟩) (by rw [ownAt,hr]; rfl)
      rw [eq] at bad
      refine bad ⟨?_,by simp [oneRead,refused],hs l v hr a he⟩
      intro idx p o n w hp _ h
      simp only [oneRead,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
        Access.mk.injEq,Op.read.injEq,and_true,true_and] at h
      obtain ⟨rfl,rfl⟩ := h
      exact H.param_load hp he
  constructor
  · intro present
    exact P.le.eq_or_lt.resolve_right fun lt => safe lt (fun _ h => present h)
  intro e i k x he
  obtain ⟨m,j,key,hm⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj key).2
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hm
  by_contra! le
  have lt := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  apply safe lt
  intro v hv
  by_cases before : P.cut < i ∨ P.cut = i ∧ 0 < k
  · exact H.earlier he before hv
  obtain rfl : i = P.cut := by omega
  obtain rfl : k = 0 := by omega
  have hv' : x = v := by
    rcases refused_or_read hc (P.short _ hr) with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
      cases j <;> simp [ownAt,hr,refused,oneRead] at hv hx <;> exact hx.symm.trans hv
  exact ⟨e,hv' ▸ he⟩

end History.Prefix
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Prefix.aligned
