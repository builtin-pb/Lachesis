import Kernels.AllReduce.Slot.Push
import Kernels.AllReduce.TransferShard
import Kernels.AllReduce.TransferApart

/-! # No other instruction of the push touches a tensor or a dynamic row -/

namespace Lachesis.AllReduce.History.Buffers
open Front Push

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {t : S.Thread} {i : ℕ} {rc : Record}

private theorem Only.apart (only : B.Only t i rc) : apartTensors t rc := by
  refine ⟨?_,by simp [only.1]⟩
  intro stage hs a ha
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp ha
  have use := only.2 (k:=k) (d:=d) (x:=.acc a) (by rw [hk]; exact hd)
  cases use with
  | store _ hr _ _ at_ eq _ _ =>
    cases eq
    refine ⟨?_,.inl trivial⟩
    cases at_ <;> apply offTensors.heapBytes <;> omega
  | read hr _ _ eq kind =>
    cases eq
    constructor
    · apply offTensors.heapBytes <;> omega
    · rcases kind with rfl|rfl|rfl <;> simp [elementary,ordinary,Poll.marker,cmp_plain,Cond.eval_cmp]
  | clear _ _ rank _ _ _ _ _ eq =>
    cases eq
    refine ⟨?_,.inl trivial⟩
    apply offTensors.heapBytes <;> omega

theorem apart (B : Buffers A) (hp : t.1.val%16 < 8)
    (live : ∃ y k x, H.X.ev y = .own t (t,i) k x) (skip : i ≠ atShard (S:=S) C t) :
    apartTensors t ((A.path t).recd i) := by
  by_cases body : (i,(A.path t).recd i) ∈ (B.plan t hp).payload
  · exact (B.only_push hp live body).apart
  obtain ⟨y,k,x,hy⟩ := live
  have mem := ((A.path t).observed (A.aligned t) hy (B.plan t hp).walk).1
  unfold before at mem
  simp only [List.mem_append] at mem
  generalize (A.path t).recd i = rc at mem body ⊢
  simp only [Plan.payload,List.mem_append,not_or] at body
  rcases mem with ((((((((((ha|hg)|hr)|ht)|hs)|send)|tr)|cl)|s)|cl')|ex)
  · unfold admission at ha
    split at ha <;> simp at ha
    rw [ha.2]; simp [apartTensors]
  · simp [grid] at hg
    rcases hg with ⟨_,rfl⟩|⟨_,rfl⟩
    · (apply apartTensors.param; omega)
    · simp [apartTensors]
  · unfold release at hr
    split at hr <;> simp at hr
    rw [hr.2]; simp [apartTensors]
  · simp only [turnReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals first
      | (apply apartTensors.param; omega)
      | exact apartTensors.read (offTensors.heapVec (a:=8) (by decide) (by decide))
  · simp only [shardReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
    rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩|⟨eq,_⟩
    · (apply apartTensors.param; omega)
    · (apply apartTensors.param; omega)
    · exact (skip eq).elim
  · exact (body.1.1.1 send).elim
  · rw [(Prod.mk.inj (List.mem_singleton.mp tr)).2]; simp [apartTensors]
  · exact (body.1.1.2 cl).elim
  · exact (body.1.2 s).elim
  · exact (body.2 cl').elim
  · rw [(Prod.mk.inj (List.mem_singleton.mp ex)).2]; simp [apartTensors]

end Lachesis.AllReduce.History.Buffers
