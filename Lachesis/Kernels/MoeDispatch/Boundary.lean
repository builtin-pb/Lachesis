import Kernels.MoeDispatch.Prefix
import Kernels.MoeDispatch.Combine.Read
import Kernels.DeepSeekRouter.Cluster.Load

/-! # The first record requiring justification

A parameter read cannot disagree with the host. This holds word by
word, including the two reads at the same stage of a vector load.
The other checks concern only single reads and refused meetings. -/

namespace Lachesis.Dispatch
open Front Exec

variable {S : Launches} {κ : Fin S.launches.length}

def Checks (allow : Record → Prop) : Prop :=
  ∀ r, ¬allow r → ∃ l v, r = oneRead l v

theorem checks_none : Checks (fun _ => True) := fun _ h => (h trivial).elim

theorem Checks.guard {allow guard : Record → Prop} (h : Checks allow) :
    Checks (fun r => guard r → allow r) :=
  fun r bad => h r fun ok => bad fun _ => ok

theorem checks_pair : Checks (fun r => Router.PairSupplied (S:=S) κ r →
    Router.PairSupplied (S:=S) κ r) := fun _ h => (h id).elim

namespace History.Prefix
variable {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} (P : H.Prefix t allow)

def Accepts : Prop :=
  ∀ l x ins, (H.runs t)[P.cut]? = some (refused l x ins) →
    ¬∃ e, H.X.ev e = .own t (t,P.cut) 0 (.meet l x ins)

def Agrees : Prop :=
  ∀ l v, (H.runs t)[P.cut]? = some (oneRead l v) →
    ∀ e, H.X.ev e = .own t (t,P.cut) 0 (.acc ⟨l,.read .weak .ret v⟩) → allow (oneRead l v)

theorem agrees_none (P : H.Prefix t (fun _ => True)) : P.Agrees := fun _ _ _ _ _ => trivial

theorem agrees_pair (P : H.Prefix t (Router.PairSupplied (S:=S) t.1)) : P.Agrees := by
  intro l v _ _ _ _ _ _ _ _ _ _ _ h
  simp [oneRead,Router.pairRead] at h

theorem refused_or_read (hc : Checks allow) {r} (bad : ¬ Follows (S := S) κ allow r) :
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

theorem classify (hc : Checks (fun r => Router.PairSupplied (S:=S) κ r → allow r)) {r}
    (bad : ¬ Follows (S:=S) κ allow r) (both : Router.PairSupplied (S:=S) κ r) :
    (∃ l x ins, r = refused l x ins) ∨ ∃ l v, r = oneRead l v :=
  refused_or_read (κ:=κ) hc fun h => bad ⟨h.1,h.2.1,h.2.2 both⟩

theorem pairs {r : Record} (hr : (H.runs t)[P.cut]? = some r)
    (seen : ∀ j l v, ownAt H.runs t P.cut 0 j = some (.acc ⟨l,.read .weak .ret v⟩) →
      ∃ a, H.X.ev a = .own t (t,P.cut) 0 (.acc ⟨l,.read .weak .ret v⟩)) :
    Router.PairSupplied (S := S) t.1 r := by
  rintro j p o n v w hp _ rfl
  obtain ⟨_,a⟩ := seen 0 (paramBytes (S:=S) t.1 p o n) v (by rw [ownAt,hr]; rfl)
  obtain ⟨_,b⟩ := seen 1 (paramBytes (S:=S) t.1 p (o+n) n) w (by rw [ownAt,hr]; rfl)
  exact ⟨H.param_load hp a,H.param_load hp b⟩

theorem aligned (hc : Checks (fun r => Router.PairSupplied (S:=S) t.1 r → allow r)) (ha : P.Accepts) (hs : P.Agrees) : P.Aligned := by
  have safe (lt : P.cut < (H.runs t).length)
      (first : ∀ v, ownAt H.runs t P.cut 0 0 = some v → ∃ a, H.X.ev a = .own t (t,P.cut) 0 v)
      (pairs : ∀ r, (H.runs t)[P.cut]? = some r → Router.PairSupplied (S:=S) t.1 r) :
      False := by
    have here := List.getElem?_eq_getElem lt
    have bad := P.short _ here
    rcases classify hc bad (pairs _ here) with ⟨l,x,ins,eq⟩ | ⟨l,v,eq⟩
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
      (fun _ hr => P.pairs hr fun _ _ _ h => present h)
  intro e i k x he
  obtain ⟨m,j,key,hm⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj key).2
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hm
  by_contra! le
  have lt := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  by_cases before : P.cut < i ∨ P.cut = i ∧ 0 < k
  · exact safe lt (fun _ h => H.earlier he before h)
      (fun _ h => P.pairs h fun _ _ _ hy => H.earlier he before hy)
  obtain rfl : i = P.cut := by omega
  obtain rfl : k = 0 := by omega
  have both := P.pairs hr fun _ _ _ hy => H.read_stage he hy
  refine safe lt ?_ (by rintro _ h; rwa [Option.some.inj (h.symm.trans hr)])
  intro v hv
  have hv' : x = v := by
    rcases classify hc (P.short _ hr) both with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
      cases j <;> simp [ownAt,hr,refused,oneRead] at hv hx <;> exact hx.symm.trans hv
  exact ⟨e,hv' ▸ he⟩

end History.Prefix
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Prefix.aligned
