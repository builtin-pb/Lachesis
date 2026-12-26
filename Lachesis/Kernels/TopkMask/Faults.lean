import Kernels.TopkMask.Cells

/-! # Defined operations, lifetime and end-of-launch obligations -/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches} (H : History S) {a : H.E} {l : Option Nat × Loc}

theorem defined {op : Σ p, Op H.E p} (ha : op ∈ H.X.acc? a) : op.2.defined = true := by
  obtain ⟨hi,hm⟩ := acc_mem ha
  obtain ⟨t,i,k,x,he⟩ := H.mem hi hm
  obtain ⟨z,_,hs,_,hx⟩ := H.shape he
  rcases hs hx with ⟨win,sc,_⟩|⟨_,_,meet⟩
  · exact (H.scalar_value hi he win sc).1 _ ha
  · exact meet.defined he hx (H.barWord t) ha

theorem ordinary_space (hi : ¬H.X.IsInit a) (hm : H.X.IsMemOp a) (hl : H.X.In a l) :
    H.X.space l ≠ .local ∧ H.X.space l ≠ .tmem ∧
    (H.X.space l = .shared → H.X.originCta a = H.X.home l) := by
  by_cases res : H.X.space l = .res
  · simp [res]
  obtain ⟨t,i,k,x,he,w,_⟩ := H.scalar hi hm hl res
  rcases (H.byte_of he w hl).space with g|p|⟨s,c⟩
  · simp [g]
  · simp [p]
  · refine ⟨by simp [s],by simp [s],fun _ => ?_⟩
    have e := H.graph.own_cta he
    unfold originCta
    rw [he,c]
    exact e

theorem no_blind {b : H.E} (co : H.X.co a b) (obj : (H.X.wv a).obj) : H.X.Reads b := by
  obtain ⟨wa,wb,l,la,lb⟩ := H.ok.wf.co_wf a b co
  have ne : a ≠ b := by rintro rfl; exact H.ok.wf.co_irrefl _ co
  have ib : ¬ H.X.IsInit b := fun hi =>
    H.ok.co_cycle co (H.ok.wf.co_init _ _ hi wa ⟨l,lb,la⟩ ne.symm)
  by_cases res : H.X.space l = .res
  · exact Resources.reads H.resources res ib wb lb
  by_cases ia : H.X.IsInit a
  · obtain ⟨_,_,_,_,he,w,_⟩ := H.scalar ib (.inr wb) lb res
    have h := H.init_at (H.byte_of he w lb) ia la
    exact (Bool.false_ne_true (h.symm.trans obj)).elim
  obtain ⟨_,_,_,_,he,w,o⟩ := H.scalar ia (.inr wa) la res
  obtain ⟨_,hv⟩ := (H.scalar_value ia he w o).2
  rw [hv] at obj
  cases obj

theorem valid : ¬H.X.Invalid := by
  rintro (⟨e,a,h,n⟩|⟨_,_,co,_,ho,n⟩|⟨e,l,hs,hl,loc⟩)
  · exact Bool.false_ne_true (n.symm.trans (H.defined h))
  · exact n (H.no_blind co ho)
  · have mem : ∃ op, op ∈ H.X.acc? e := by
      cases he : H.X.ev e with
      | init => simp [strong,scope?,acc?,he] at hs
      | unit => simp [acc?,he]
      | own t r k x =>
        cases x <;> simp [In,fp_own he,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢
    obtain ⟨_,ho⟩ := mem
    obtain ⟨hi,hm⟩ := acc_mem ho
    exact (H.ordinary_space hi hm hl).1 loc

theorem no_leftover : ¬H.X.ReadsLeftover a := by
  rintro ⟨_,w,l,h,_,hs⟩
  obtain ⟨_,hr,_,hl⟩ := H.ok.wf.rf_wf _ _ _ h
  obtain ⟨a,b,_⟩ := H.ordinary_space hr.not_init (.inl hr) hl
  exact hs.elim a b

theorem lifetime : ¬H.X.OutsideLifetime := by
  rintro ⟨y,l,h|⟨_,i,r,issued,_⟩,_⟩
  · obtain ⟨_,no,home⟩ := H.ordinary_space h.not_init h.1 h.2.1
    exact h.2.2.2 (home (h.2.2.1.resolve_right no))
  · obtain ⟨_,_,_,hn,_⟩ := H.graph
    rcases Prog.name_cases hn H.noUnits y with ⟨_,_,eq⟩|⟨_,_,_,_,_,_,_,eq⟩ <;>
      simp [issueOf,eq] at issued

theorem no_leak : ¬H.X.Leak := by
  rintro ⟨e,ho,_⟩
  have hw := writes_of_owed ho
  by_cases hi : H.X.IsInit e
  · obtain ⟨l,v,he⟩ := hi
    rw [wv,he,H.graph.initial_value he,initial_clear] at ho
    cases ho
  obtain ⟨t,i,k,x,he⟩ := H.mem hi (.inr hw)
  obtain ⟨z,_,hs,_,hx⟩ := H.shape he
  rcases hs hx with ⟨win,sc,_⟩|⟨_,_,meet⟩
  · obtain ⟨_,eq⟩ := (H.scalar_value hi he win sc).2
    rw [eq] at ho
    cases ho
  · exact Bool.false_ne_true ((meet.not_owed he hx (H.barWord t) hw).symm.trans ho)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.valid
#print axioms Lachesis.TopkMask.History.no_leak
