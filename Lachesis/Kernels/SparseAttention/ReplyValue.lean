import Kernels.SparseAttention.ReplyContact

namespace Lachesis.SparseAttention.CLC.Clock
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
  {C : Clock H H.start} {o c i j p n : Nat} {e f : H.E} {b : Bool}

theorem OnWord.origin (h : C.OnWord b t i e) : H.X.originCta e = t.1.val := by
  rcases h with h|⟨_,_,s⟩|⟨_,_,_,he|he⟩
  · rw [originCta,h.ev]; exact H.graph.own_cta h.ev
  · cases s with
    | pledge _ _ he | note _ _ he => rw [originCta,he];exact H.graph.own_cta he
    | signal _ _ hs he => rw [originCta,he];exact H.graph.own_cta hs
  all_goals rw [originCta,he];exact H.graph.own_cta he

theorem OnWord.fp (h : C.OnWord b t i e) : H.X.fp e = mb t.1 (offset b) := by
  rcases h with h|⟨_,_,s⟩|⟨_,_,_,he|he⟩
  · exact h.fp
  · exact s.fp
  all_goals simp [Exec.fp,he,tested,waited,Ev.fp]

theorem OnWord.obj (h : C.OnWord b t i e) (rd : H.X.Reads e) : H.X.obj e := by
  rcases h with h|⟨_,_,s⟩|⟨_,_,_,he|he⟩
  · simp [Reads,Exec.acc?,h.ev,Op.reads] at rd
  · exact s.obj
  all_goals simp [Exec.obj,Exec.acc?,he,tested,waited,Op.obj,Cond.obj]


theorem OnWord.init (h : C.OnWord b t i e) (no : ¬H.X.Reads e) : C.Fresh t i e b := by
  rcases h with h|⟨_,_,s⟩|⟨_,_,_,he|he⟩
  · exact h
  · cases s with
    | pledge _ _ he | note _ _ he | signal _ _ _ he =>
      exact (no (by simp [Reads,Exec.acc?,he,arrival,Access.signal,Op.reads])).elim
  all_goals exact (no (by simp [Reads,Exec.acc?,he,tested,waited,Op.reads])).elim

theorem OnWord.first (x : C.OnWord b t i e) (y : C.OnWord b u j f)
    (hc : t.1.val = u.1.val) (no : ¬H.X.Reads e) (ne : e ≠ f) : H.X.Cause e f := by
  have hz := x.init no
  by_cases rd : H.X.Reads f
  · have h := (hz.word rfl).first f trivial rd (.inl (y.obj rd))
      (fun l => by rw [Exec.In,Exec.In,y.fp,x.fp,hc]) rd.not_init
    rcases h with ⟨_,_,h⟩|h
    · rw [hz.ev] at h;cases h
    exact h
  exact (ne (hz.unique (y.init rd) hc)).elim

theorem OnWord.sound (h : C.OnWord b t i e) :
    (∀ op ∈ H.X.acc? e, op.2.defined) ∧ (H.X.wv e).owed = false := by
  rcases h with h|⟨n,p,s⟩|⟨n,v,hd,he|he⟩
  · simp [Exec.acc?,wv,h.ev,Op.mapR,Op.defined,Val.owed]

  · have ar : (C.plan t.1).arr b n p e := ⟨_,_,rfl,s⟩
    have good := ((C.rules t.1).good H.ok e).arr ar
    obtain ⟨_,_,history⟩ := good.history
    refine ⟨good.defined,?_⟩
    rw [history.value]
    cases b <;> rfl
  · obtain ⟨u,j,z,hc,hl,hr,hz,_⟩ := C.path hd.site.le he (by simp [tcgen05,he,tested]) b
    have init : C.Fresh u j z b := ⟨hl,hr,hz⟩
    have same : H.X.SameFp e z := fun _ => by
      rw [Exec.In,Exec.In,init.fp,hc]
      simp [Exec.fp,he,tested,Ev.fp]
    exact ⟨(C.rules u.1).test_defined (fun _ => trivial) H.ok (init.word rfl)
      (by cases b <;> rfl) same he,by simp [wv,Exec.acc?,he,tested,Val.owed]⟩
  · have acq : Ring.Acquire H.X e (.parity (n%2 == 0)) := ⟨_,_,_,_,_,_,he⟩
    exact ⟨(acq.returns H.ok).defined,by simp [wv,Exec.acc?,he,waited,Val.owed]⟩

end Lachesis.SparseAttention.CLC.Clock

