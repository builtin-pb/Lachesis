import Kernels.SparseAttention.SafetyEmpty
import Kernels.SparseAttention.ReplyLife
import Kernels.SparseAttention.StartPath
import Kernels.SparseAttention.Walked
import Proofs.Kit.Launch

/-! # Checking local obligations when padding may be unwritten

Use the location proof at the read to justify each source. As in
Proofs.Kit.ByLocation the strong-access case also needs a footprint:
some fences have a scope without performing a memory access. -/

namespace Lachesis.SparseAttention.History
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {l : Loc} {e : H.E}

private theorem strong_mem (hs : H.X.strong e) (hl : H.X.In e l) :
    ¬H.X.IsInit e ∧ H.X.IsMemOp e := by
  suffices ∃ op, op ∈ H.X.acc? e by
    obtain ⟨op,h⟩ := this
    exact Exec.acc_mem h
  cases he : H.X.ev e with
  | init => simp [strong,scope?,acc?,he] at hs
  | unit => simp [acc?,he]
  | own t r k x =>
    cases x <;> simp [In,fp_own he,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢

theorem checks (he : (k.prog d).Executes H.runs H.X)
    (cells : ∀ {e l}, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l →
      Secure H l ((k.prog d).Complete H.runs)) :
    Numbers H ∧ ¬H.X.Race ∧ (∀ e, ¬H.X.ReadsLeftover e) ∧ ¬H.X.Invalid ∧
      ((k.prog d).Complete H.runs → ¬H.X.OutsideLifetime ∧ ¬H.X.Leak) := by
  classical
  have ha := H.ok
  have sources : ∀ l, Sources H l := by
    intro l r w ho rf
    obtain ⟨_,hr,_,hl⟩ := ha.wf.rf_wf _ _ _ rf
    exact (cells hr.not_init (.inl hr) hl).feed ho rf
  have hf : Numbers H := by
    intro r hr ho
    apply (ha.wf.rv_wf r hr).number
    exact fun w l hw => (sources l ho hw).1
  refine ⟨hf,?_,?_,?_,?_⟩
  · rintro ⟨l,a,b,hw,hm,hi,hi',hl,hl',hu,hat,hab,hba,hs⟩
    rcases (cells hi (.inr hw) hl).order (Exec.ne_of_conflict hw hi hu hat) hw hm hi hi' hl hl' hu with h|h|h|h
    exacts [hat h,hab h,hba h,hs h]
  · rintro r ⟨ho,w,l,rf,old,local_⟩
    exact (sources l ho rf).2 local_ old
  · rintro (⟨e,op,hacc,hn⟩ | ⟨a,b,hco,hn,ho,hw⟩ | ⟨e,l,hs,hl,hlocal⟩)
    · obtain ⟨hi,hm⟩ := Exec.acc_mem hacc
      suffices op.2.defined by exact Bool.false_ne_true (hn.symm.trans this)
      by_cases h : H.X.fp e = []
      · obtain ⟨⟨ho,_,hd⟩,-⟩ := Safety.empty he hf hi hm h
        exact hd _ hacc (fun hr => hf hr ho)
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
      exact (cells hi hm hl).defined hf hi hm hl op hacc
    · obtain ⟨hwa,hwb,l,hl,hl'⟩ := ha.wf.co_wf a b hco
      have hne : a ≠ b := by rintro rfl; exact ha.wf.co_irrefl a hco
      have hi : ¬H.X.IsInit b := fun h =>
        ha.co_cycle hco (ha.wf.co_init b a h hwa ⟨l,hl',hl⟩ hne.symm)
      exact (cells hi (.inr hwb) hl').overwrite hco hn ho ⟨hwb,hw⟩ hi hl hl'
    obtain ⟨hi,hm⟩ := strong_mem hs hl
    exact (cells hi hm hl).nonlocal hf hi hm hl hs hlocal
  intro done
  constructor
  · rintro ⟨e,l,hr,hn⟩
    apply hn
    rcases hr with hr|hr
    · exact (cells hr.not_init hr.1 hr.2.1).lifetime done hr
    exact H.started.clock.within he (paths he done) hr
  rintro ⟨a,ho,hlast⟩
  have hw := Exec.writes_of_owed ho
  suffices (H.X.wv a).owed = false by exact Bool.false_ne_true (this.symm.trans ho)
  by_cases hi : H.X.IsInit a
  · obtain ⟨l,v,hev⟩ := hi
    rw [Exec.wv,hev,he.initial_value hev]
    exact k.init_owed d l
  by_cases h : H.X.fp a = []
  · exact (Safety.empty he hf hi (.inr hw) h).2 hw
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
  exact (cells hi (.inr hw) hl).owed hf done hw hi hl hlast

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.checks
