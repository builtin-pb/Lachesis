import Kernels.SparseAttention.MemoryFences
import Kernels.SparseAttention.MemoryReceipt
import Kernels.SparseAttention.BankSync

/-! # Relaying acquired data through a release fence and a commit

Completion orders the operations tracked by the commit. A different
edge is needed to carry a prior wait in the issuer. Here the release
fence heads a release pattern observed by that same consumer. -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i j o p l : Nat} {x a q f : H.E} {v w : Val}

theorem observed (O : Order H) (hc : t.1 = s.1) (cell : Bank.Cell o)
    (site : H.AtTick t i (.arrive o p 0)) (wait : H.AtTick s j (.wait o (p+1)))
    (head : H.X.ev x = .own t (t,i) 0 (.issue .commit))
    (ev : H.X.ev a = .unit x (.signal (mb t.1 o) (.mb 1 0) w))
    (eq : H.X.ev q = .own s (s,j) 1 (CLC.waited s.1 o (p+1) v)) : H.X.Obs a q := by
  obtain ⟨_,_,tag,_⟩ := O.clock.tag site
  let addr : Bank.Address := ⟨o,cell,tag.word.2.2⟩
  have hw : (Bank.plan H t.1).wait addr (p+1) q := ⟨s,j,v,hc.symm,wait,eq⟩
  obtain ⟨b,hb⟩ := O.clock.label site cell
  obtain ⟨y,⟨u,n,seat,hu,h⟩,_,obs⟩ :=
    ((O.rules t.1).good H.ok q).wait hw |>.reached p (by omega) b hb.bound
  have hr := h.index
  rw [hu] at hr
  obtain rfl : 0 = seat := hb.raw hr
  obtain ⟨rfl,rfl⟩ := O.clock.by_seat site h.site cell hu.symm
  have paid : Bank.Pays H t i o a (.mb 1 0) := .signal head ev
  have one := paid.one O.clock site cell h.pay (by rfl) (by simp)
  subst y
  exact (obs (h.strong hc eq)).1

theorem relay (O : Order H) (hc : t.1 = s.1) (cell : Bank.Cell o)
    (site : H.AtTick t i (.arrive o p 0)) (wait : H.AtTick s j (.wait o (p+1)))
    (head : H.X.ev x = .own t (t,i) 0 (.issue .commit))
    (ev : H.X.ev a = .unit x (.signal (mb t.1 o) (.mb 1 0) w))
    (eq : H.X.ev q = .own s (s,j) 1 (CLC.waited s.1 o (p+1) v))
    (fence : H.X.ev f = .own t (t,l) 0 (.fence (.thread .release .cta))) (lt : l < i) :
    H.X.BasePath f q := by
  have obs := observed O hc cell site wait head ev eq
  have rel : H.X.RelPattern f a := by
    refine ⟨by rw [rel,fence];rfl,.inr ⟨by rw [strong,scope?,ev,acc?,ev];rfl,
      .inr ⟨by simp [Writes,acc?,fence],x,by rw [issueOf,ev],
        by rw [asyncOp,head];nofun,H.po fence head (.inl lt)⟩⟩⟩
  have ac : H.X.AcqPattern q q := by
    refine ⟨?_,by rw [acq,acc?,eq];rfl,.inl rfl⟩
    simp [HeadsAcquire,acc?,eq,CLC.waited,Op.readOp,Op.query,Op.blocks]
  have same : H.X.ctaOf f = H.X.ctaOf q := by rw [H.graph.own_cta fence,H.graph.own_cta eq];exact congrArg Fin.val hc
  have ms : H.X.MorallyStrong f q := by
    refine ⟨.inr ⟨.of_cta same (by rw [strong,scope?,fence];rfl),
      .of_cta same.symm (by rw [strong,scope?,eq,acc?,eq];rfl)⟩,
      by rw [proxy_own fence,proxy_own eq (by simp [CLC.waited])],?_⟩
    simp [IsMemOp,Reads,Writes,acc?,fence]
  have sync : H.X.Sync f q :=
    ⟨.inr ⟨a,q,rel,obs,ac⟩,ms,by rintro rfl;cases fence.symm.trans eq⟩
  exact sync.base (by rintro ⟨_,_,_,_,h⟩;cases fence.symm.trans h) (not_restrictedFence_acc eq)

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.relay
