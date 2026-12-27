import Kernels.SparseAttention.BankWord
import Kernels.SparseAttention.BankReuse
import Proofs.Kit.Cut

/-! # Applying the phase protocol to a CTA's pipeline bank -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
  {i j m n o p s : Nat} {e a q z : H.E} {v : Val} {b : MbCount} {c : Fin k.nctas}

theorem Clock.word (C : Clock H) (active : (plan H c).Active w) : ∃ z, (plan H c).Word H.X w z := by
  obtain ⟨e,⟨_,_,t,i,_,hc,h⟩|⟨_,t,i,v,hc,site,he⟩⟩ := active
  · obtain ⟨_,_,z,_,hu,f,_⟩ := h.begun (w := w) C
    rw [← hc,← hu]
    exact ⟨z,f.word C⟩
  · obtain ⟨_,_,z,_,hu,f,_⟩ := ready (w := w) C site rfl he
      (by simp [tcgen05,he,CLC.waited]) (proxy_own he (by simp [CLC.waited]))
    rw [← hc,← hu]
    exact ⟨z,f.word C⟩

theorem Clock.rules (C : Clock H) (c : Fin k.nctas) :
    (plan H c).Rules H.X := by
  classical
  refine ⟨H.graph.finite_noninitial,plan_valid H c,plan_next H c,
    fun _ => C.word,?_,?_,?_,?_,?_,fun h => C.reuse h,fun h _ => C.floor h⟩
  · rintro w n p a ⟨t,i,_,rfl,h⟩
    exact h.index.bound
  · rintro w n p a b ⟨t,i,_,hc,h⟩ ⟨u,j,_,hu,g⟩
    exact h.unique C w.2.1 g (hc.trans hu.symm)
  · rintro w n p m r a ⟨_,_,_,_,h⟩ ⟨_,_,_,_,g⟩
    exact h.same C w.2.1 g
  · rintro w n p a ⟨t,i,_,rfl,h⟩
    exact h.pay.update
  · rintro w n q ⟨t,i,v,_,_,he⟩
    exact .inl ⟨rfl,_,_,_,_,_,_,v,he⟩

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Clock.rules
