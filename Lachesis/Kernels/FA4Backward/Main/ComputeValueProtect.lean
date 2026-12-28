import Kernels.FA4Backward.Main.ComputeValueBounds

/-! # Protection at one tensor word follows from ordering, cover and the allocator -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {e a b r w : H.E} {l : Place}

theorem Payload.plain (h : Payload H e) : ¬Opens H e ∧ ¬Closes H e := by
  obtain ⟨⟨o,_⟩,_⟩ := h
  exact ⟨fun f => Bool.false_ne_true (o.symm.trans f.facts.2.2.2.1),
    fun f => Bool.false_ne_true (o.symm.trans f.facts.2.2.2.1)⟩

variable (D : Setup S) (ev : Endpoints H) (cell : CellPlace l)

include ev cell in
private theorem data (v : Visit H e l) (plain : H.X.obj e = false) : Payload H e := by
  rcases ev.classify cell v with g|p|f
  · exact (Bool.false_ne_true (plain.symm.trans g.facts.2.2.2.1)).elim
  · exact p
  exact (Bool.false_ne_true (plain.symm.trans f.facts.2.2.2.1)).elim

def Supplied (H : History S) (l : Place) : Prop :=
  ∀ ⦃e⦄, Visit H e l → Payload H e → H.X.Reads e →
    ∃ w, Visit H w l ∧ Payload H w ∧ H.X.Writes w ∧ H.X.BaseCause w e

def Ordered (H : History S) (l : Place) : Prop :=
  ∀ ⦃a b⦄, Visit H a l → Visit H b l → Payload H a → Payload H b →
    H.X.Writes a → a ≠ b → (H.X.SameUnit a b → (H.X.operand? b).any (· != .acc)) →
    H.X.BaseCause a b ∨ H.X.BaseCause b a

def Payloads (H : History S) (l : Place) :=
  ∀ ⦃e⦄, Visit H e l → Payload H e → Touch H e l

include ev cell in
theorem Endpoints.cover (places : Payloads H l) (source : Supplied H l) : H.X.FedAt l := by
  intro r w rd ni obj read wr hit
  have vr : Visit H r l := ⟨ni,.inl rd,read⟩
  have raw := data ev cell vr obj
  obtain ⟨x,vx,xp,wx,cause⟩ := source vr raw rd
  have ne : x ≠ r := by rintro rfl; exact xp.2.2 rd wx
  have ca := (places vx xp).cause (places vr raw) ne cause
  by_cases init : H.X.IsInit w
  · have different : w ≠ x := by rintro rfl; exact vx.1 init
    exact .inr (.inr ⟨x,wx,vx.2.2,
      H.ok.wf.co_init _ _ init wx ⟨_,hit,vx.2.2⟩ different,ne,ca⟩)
  rcases ev.classify cell ⟨init,.inr wr,hit⟩ with g|num|f
  · have different : w ≠ x := by rintro rfl; exact xp.plain.1 g
    have co := H.ok.co_of_cause wr wx ⟨_,hit,vx.2.2⟩ different
      (ev.first cell g hit vx different)
    exact .inr (.inr ⟨x,wx,vx.2.2,co,ne,ca⟩)
  · exact .inl (num.2.1 wr)
  exact .inr (.inl (ev.last cell f hit vr (by rintro rfl; exact raw.plain.2 f)))

include D ev cell in
theorem Endpoints.protect (places : Payloads H l) (source : Supplied H l)
    (order : Ordered H l) {done : Prop}
    (lifetime : done → ∀ {e}, H.X.Remote e l → H.X.InLifetime (H.X.home l) e) :
    H.X.Protected l done := by
  refine ⟨?_,ev.cover cell places source,?_,?_,?_,lifetime,?_⟩
  · intro a b ne wr mem na nb hit here self
    have va : Visit H a l := ⟨na,.inr wr,hit⟩
    have vb : Visit H b l := ⟨nb,mem,here⟩
    right
    rcases ev.classify cell va with g|p|f
    · exact .inl (ev.first cell g hit vb ne)
    · rcases ev.classify cell vb with g|q|f
      · exact .inr (.inl (ev.first cell g here va ne.symm))
      · exact (order va vb p q wr ne self).imp
          ((places va p).cause (places vb q) ne)
          fun r => .inl ((places vb q).cause (places va p) ne.symm r)
      exact .inl (ev.last cell f here va ne)
    exact .inr (.inl (ev.last cell f hit vb ne.symm))
  · intro fed e ni me hit op atOp
    rcases ev.classify cell ⟨ni,me,hit⟩ with g|p|f
    · exact (ev.alloc_data (D:=D) cell hit g).2 op atOp
    · exact p.1.2.2 op atOp (fun rd => fed.value H.ok rd p.1.1)
    exact (ev.free_data (D:=D) cell hit f).2 op atOp
  · intro a b co next ob wr nb hit here
    have vb : Visit H b l := ⟨nb,.inr wr.1,here⟩
    have pb : Payload H b := by
      rcases ev.classify cell vb with g|p|f
      · exact (wr.2 g.facts.2.1).elim
      · exact p
      exact (wr.2 f.facts.2.1).elim
    by_cases init : H.X.IsInit a
    · obtain ⟨w,g,inside,prior⟩ := ev.opened cell vb pb.plain.1
      have ng : a ≠ w := by rintro rfl; exact g.facts.1 init
      have ng' : w ≠ b := by rintro rfl; exact pb.plain.1 g
      exact next w (H.ok.wf.co_init _ _ init g.facts.2.2.1 ⟨_,hit,inside⟩ ng)
        (H.ok.co_of_cause g.facts.2.2.1 wr.1 ⟨_,inside,here⟩ ng' prior)
    have wa := (H.ok.wf.co_wf _ _ co).1
    rcases ev.classify cell ⟨init,.inr wa,hit⟩ with g|p|f
    · rw [(ev.alloc_data (D:=D) cell hit g).1] at ob; cases ob
    · obtain ⟨_,eq⟩ := p.2.1 wa
      rw [eq] at ob; cases ob
    have ne : b ≠ a := by rintro rfl; exact H.ok.wf.co_irrefl _ co
    exact H.ok.co_cycle co (H.ok.co_of_cause wr.1 wa ⟨_,here,hit⟩ ne
      (ev.last cell f hit vb ne))
  · intro _ e ni me hit strong
    rcases ev.classify cell ⟨ni,me,hit⟩ with g|p|f
    · exact (g.facts.2.2.2.2 strong).elim
    · exact (p.1.2.1 strong).elim
    exact (f.facts.2.2.2.2 strong).elim
  intro _ _ w wr ni hit _
  rcases ev.classify cell ⟨ni,.inr wr,hit⟩ with g|p|f
  · rw [(ev.alloc_data (D:=D) cell hit g).1]; rfl
  · obtain ⟨_,eq⟩ := p.2.1 wr
    rw [eq]; rfl
  rw [(ev.free_data (D:=D) cell hit f).1]; rfl

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Endpoints.protect
