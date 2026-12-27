import Kernels.AllReduce.TransferApart
import Kernels.AllReduce.Norm.Events

/-! # Separating the warp instructions and counter from the tensor rows -/

namespace Lachesis.AllReduce.apartTensors
open Front Lachesis.AllReduce.Norm
variable {S : Launches} {C : Calls} {t : S.Thread} {rc : Record} {u : Told}
    {i j m a b x d s q z n κ : ℕ} {R : ℕ → ℕ} {f g : ℕ → Told} {v : VectorRead}

theorem exchange :
    apartTensors t (Norm.exchange (S:=S) t m b x u) := by
  unfold Norm.exchange
  split <;> simp [apartTensors,rendezvous,StepOut.fail,offTensors,ancillary,History.meet,elementary]

theorem barrier :
    apartTensors t (Norm.barrier (S:=S) t m u) := by
  simp only [Norm.barrier,barEvs]
  split_ifs <;> simp [apartTensors,rendezvous,offTensors,ancillary,History.meet,History.bar,elementary]

theorem arrivals {v : Val} (h : (i,rc) ∈ Norm.arrivals (S:=S) t j u v) :
    apartTensors t rc := by
  rcases List.mem_append.mp h with barrier|inc
  · rw [(Prod.mk.inj (List.mem_singleton.mp barrier)).2]
    exact apartTensors.barrier
  split at inc
  · rw [(Prod.mk.inj (List.mem_singleton.mp inc)).2]
    simp [apartTensors,countAdd,heapBytes,ordinary]
  · contradiction

private theorem shuffle (h : (i,rc) ∈ Norm.shuffle (S:=S) t j m a b R f) :
    apartTensors t rc := by
  simp only [Norm.shuffle,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact exchange

theorem warp (h : (i,rc) ∈ Norm.warp (S:=S) t j R f g u v) :
    apartTensors t rc := by
  simp only [Norm.warp,List.mem_append] at h
  rcases h with ((((wait|pass)|subtotal)|bar)|fetch)|pass
  · rw [(Prod.mk.inj (List.mem_singleton.mp wait)).2]; simp [apartTensors]
  · exact shuffle pass
  · unfold sharing at subtotal
    split at subtotal
    · rw [(Prod.mk.inj (List.mem_singleton.mp subtotal)).2]
      exact write offTensors.warpVec
    · contradiction
  · rw [(Prod.mk.inj (List.mem_singleton.mp bar)).2]
    exact barrier
  · unfold reading at fetch
    split at fetch
    · rw [(Prod.mk.inj (List.mem_singleton.mp fetch)).2]
      exact read offTensors.warpVec
    · contradiction
  · exact shuffle pass

theorem tail
    (h : (i,rc) ∈ Norm.tail (S:=S) t.1 j n x a d s q z u) :
    apartTensors t rc := by
  rcases List.mem_cons.mp h with ht|ht
  · rw [(Prod.mk.inj ht).2]; simp [apartTensors]
  split at ht
  · simp only [List.mem_append] at ht
    rcases ht with (collect|wr)|ex
    · simp only [Norm.collect,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at collect
      rcases collect with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      · apply param; omega
      · apply param; omega
      · simp [apartTensors,countRead,offTensors,ancillary,heapBytes,elementary,ordinary,cmp_plain,Cond.eval_cmp]
      · simp [apartTensors]
    · simp only [Norm.write,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at wr
      rcases wr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
        exact write (offTensors.heapVec (a:=8) (by decide) (by decide))
    · rw [(Prod.mk.inj (List.mem_singleton.mp ex)).2]; simp [apartTensors]
  · rw [(Prod.mk.inj (List.mem_singleton.mp ht)).2]; simp [apartTensors]

end Lachesis.AllReduce.apartTensors
