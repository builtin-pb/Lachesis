import Kernels.SparseAttention.HangReserve
import Kernels.SparseAttention.HangSupply
import Kernels.SparseAttention.BankTimes

/-! # A least pending wait would already have its answer

Only the mbarrier case needs the execution-specific proof that all
required contributors suffice to answer the wait. The itinerary
supplies every one of those contributors at an earlier rank. -/

namespace Lachesis.SparseAttention
open Front Stall Progress
variable {k : KLaunch} {d : KDecoded}

def Stall.Ready (S : Stall k d) : Prop :=
  ∀ {t i p a b o phase}, Waiting S t i p a b → S.H.AtTick t i (.wait o phase) →
    (∀ seat, Required k S.runs t.1 o (phase-1) seat → phase ≠ 0 →
      ∃ u j, u.1 = t.1 ∧ S.H.Here u j ∧ S.H.AtTick u j (.arrive o (phase-1) seat)) → False

theorem no_hang (h : Setup k d) (ready : ∀ S : Stall k d, S.Ready) : ¬(k.prog d).Hangs := by
  intro hangs
  obtain ⟨S⟩ := Stall.of_hangs h hangs
  obtain ⟨t,⟨n,kind⟩,z⟩ := least S
  cases kind with
  | named => exact z.no_named
  | reserve => exact z.no_reserve
  | warp =>
    obtain ⟨i,p,a,b,w,v⟩ := z.stuck
    obtain ⟨r,hr,e⟩ := v.effect
    obtain ⟨j,hj⟩ := blocks_at w hr
    obtain ⟨_,_,_,_,_,f⟩ := Ordinary.arrives e
    obtain ⟨_,_,eq⟩ := (f p j a hj).2
    exact z.no_reached rfl w eq (.inl rfl)
  | tick op =>
    obtain ⟨i,_,_,_,w,v⟩ := z.stuck
    cases op with
    | arrive =>
      obtain ⟨r,hr,e⟩ := v.effect
      obtain ⟨_,hj⟩ := blocks_at w hr
      exact Dry.off e hj
    | wait o phase =>
      refine ready S w (v.tick (.wait o phase) rfl) ?_
      intro seat req ne
      obtain ⟨_,hz,p⟩ := pulse z.mem
      obtain ⟨u,a,job,hc,lt,mem,credit⟩ := p.supplied (H := S.H) hz seat req ne
      have earlier := z.earlier hc (credit.mem (H := S.H) (by rw [hc]; exact mem)) lt
      obtain ⟨j,here,u'⟩ := earlier
      exact ⟨u,j,hc,here,u'.tick _ rfl⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.no_hang
