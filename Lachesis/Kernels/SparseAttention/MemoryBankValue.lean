import Kernels.SparseAttention.BankRules
import Kernels.SparseAttention.MemoryActual
import Proofs.Kit.ByLocation

/-! # Valid accesses to the pipeline words

A parity test may be present without its matching successful wait.
Its validity follows from the same word as the arrival protocol, even
when the word has seen no updates. A written barrier state owes no
Tensor Memory allocation or permit. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
    {i j m n o p s c : Nat} {e f : H.E}

theorem Clock.in_bounds (C : Clock H) (cell : Cell p) (ni : ¬ H.X.IsInit e)
    (mem : H.X.IsMemOp e) (hit : H.X.In e (sm c p)) : c < k.nctas := by
  obtain ⟨t,i,r,hr,occ⟩ := Memory.locate mem ni
  have touch : Touch r (sm c p) := by
    cases occ with
    | own he hs =>
      obtain ⟨_,hs,hx⟩ := Option.bind_eq_some_iff.mp hs
      exact .inl ⟨_,List.mem_of_getElem? hs,_,List.mem_of_getElem? hx,
        by simpa [Exec.In,Exec.fp,he,Ev.fp] using hit⟩
    | unit he _ hs eq =>
      obtain ⟨_,hs,hx⟩ := Option.bind_eq_some_iff.mp hs
      exact .inr ⟨_,List.mem_of_getElem? hs,_,List.mem_of_getElem? hx,
        by rw [← eq.fp.1]; simpa [Exec.In,Exec.fp,he] using hit⟩
  have label : c = t.1.val := by
    rcases C.hit occ.past hr cell touch with ⟨⟨_,_⟩,rfl⟩|⟨_,_,tag⟩
    · simp [Touch,History.fresh,mb,CLC.mem_word] at touch
      exact touch.1
    · exact (CLC.mem_word.mp (tag.hit cell touch)).1
  exact label ▸ t.1.isLt

theorem Contact.origin (a : Contact H t i o e) : H.X.originCta e = t.1.val := by
  cases a with
  | init f => rw [originCta,f.ev]; exact H.graph.own_cta f.ev
  | test _ he | wait _ he => rw [originCta,he]; exact H.graph.own_cta he
  | seat h =>
    cases h.pay with
    | own he _ => rw [originCta,he]; exact H.graph.own_cta he
    | signal hi he => rw [originCta,he]; exact H.graph.own_cta hi

theorem Contact.sound (C : Clock H) (a : Contact H t i w.val e) :
    (∀ op ∈ H.X.acc? e, op.2.defined) ∧ (H.X.wv e).owed = false := by
  cases a with
  | init f => simp [Exec.acc?,wv,f.ev,Op.mapR,Op.defined,Val.owed]
  | test site he =>
    have rd : H.X.Reads e := by simp [Reads,Exec.acc?,he,CLC.tested,Op.reads]
    have test := Contact.test site he
    obtain ⟨u,j,z,b,hu,init,_⟩ := test.begun (w := w) C rd
    have fp : H.X.SameFp e z := fun _ => by
      rw [Exec.In,Exec.In,test.fp,(Contact.init init).fp,hu]
    exact ⟨(C.rules u.1).test_defined H.ok (init.word (w := w) C) rfl fp he,
      by simp [wv,Exec.acc?,he,CLC.tested,Val.owed]⟩
  | @wait n v site he =>
    have acq : Exec.Ring2.Acquire H.X e (.parity (n%2 == 0)) := ⟨_,_,_,_,_,_,_,he⟩
    exact ⟨(acq.returns H.ok).defined,by simp [wv,Exec.acc?,he,CLC.waited,Val.owed]⟩
  | @seat m s p h =>
    have present : (plan H t.1).arr w m p e := ⟨t,i,s,rfl,h⟩
    have valid := ((C.rules t.1).good H.ok e).arr present
    obtain ⟨_,_,history⟩ := valid.history
    refine ⟨valid.defined,?_⟩
    rw [history.value]
    rfl

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Contact.sound
