import Kernels.SparseAttention.ReplyContact
import Kernels.SparseAttention.CancelOrder
import Kernels.SparseAttention.SharedPayload

/-! # The shared cancellation reply has a single writer in each round -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
  {C : Clock H H.start} {o c i j p n : Nat} {e f : H.E} {b : Bool}

variable {x y m : Nat} {s w z : H.E} {v : Val}

theorem Request.previous_write (h : C.Request t i n x s)
    (h' : C.Request u j m y z) (lt : n < m) (hc : t.1.val = c) (hc' : u.1.val = c)
    (hw : Written H.X c x s w) (hf : Written H.X c y z f) (ne : w ≠ f) :
    H.X.Cause w f := by
  obtain ⟨a,l,x',s',e,g,ha,hx,he,path,_⟩ := h'.prior_signal lt
  obtain ⟨rfl,_⟩ := h.eq hx (hc.trans (ha.trans hc').symm)
  rw [hc'] at he
  exact hw.before_write (local_of_execution H.graph c) he hf ne path

theorem Request.read_order (h : C.Request t i n x s)
    (hc : t.1.val = u.1.val) (hw : Written H.X u.1 x s w)
    (rd : H.X.ev e = .own u (u,j) 0 (loaded u.1 v)) :
    H.X.Cause w e ∨ H.X.Cause e w := by
  obtain ⟨m,hit,hu⟩ := C.read_hit rd
  rcases lt_or_ge m n with lt|le
  · obtain ⟨f,g,hf,ct,pre,post⟩ := h.fenced lt hc hu hit rd
    exact .inr (hw.after_read (local_of_execution H.graph u.1) rd hf ct pre post)

  obtain ⟨a,l,x',s',e',g,ha,hx,he,path,_⟩ := waited_for (n := n) hit.toSite
    (by have := hit.last (by decide); omega) rd (by simp [tcgen05,rd,loaded])
  obtain ⟨rfl,_⟩ := h.eq hx (hc.trans ha.symm)
  exact .inl (hw.before_read he rd path)

theorem reader (C : Clock H H.start) (hr : H.X.Reads e) (hp : 230688 ≤ p ∧ p < 230704)
    (hl : H.X.In e (sm c p)) :
    ∃ t i v, t.1.val = c ∧ H.X.ev e = .own t (t,i) 0 (loaded t.1 v) := by
  obtain ⟨t,i,h⟩ := C.touched hr.not_init (.inl hr) (.inr hp) hl
  have no {b : Bool} (he : H.X.fp e = mb t.1 (offset b)) : False := by
    rw [Exec.In,he,mb,mem_word] at hl
    cases b <;> simp only [offset] at hl <;> omega
  cases h with
  | init h => exact (no h.fp).elim
  | seat h => exact (no h.fp).elim
  | @look b _ _ _ he | @wait b _ _ _ he =>
    exact (no (b := b) (by simp [Exec.fp,he,tested,waited,Ev.fp])).elim
  | put _ _ _ he => simp [Reads,Exec.acc?,he,asked,Op.reads] at hr
  | tell _ _ he =>
    simp [Exec.In,Exec.fp,he,loaded,Ev.fp,mem_word] at hl
    exact ⟨_,_,_,hl.1.symm,he⟩


theorem array (C : Clock H H.start) (hp : 230688 ≤ p ∧ p < 230704) :
    ¬H.X.RaceAt (sm c p) := by
  rintro ⟨w,f,hw,hm,ni,nj,ha,hb,hu,at_,ab,ba,_⟩
  have ne := ne_of_conflict hw ni hu at_
  obtain ⟨t,i,n,x,s,hc,h,hx⟩ := C.writer hw ni hp ha
  rcases hm with rd|wr
  · obtain ⟨u,j,v,hc',he⟩ := C.reader rd hp hb
    rw [← hc'] at hx
    exact (h.read_order (hc.trans hc'.symm) hx he).elim ab ba
  obtain ⟨u,j,m,y,z,hc',h',hy⟩ := C.writer wr nj hp hb
  rcases lt_trichotomy n m with lt|rfl|lt
  · exact ab (h.previous_write h' lt hc hc' hx hy ne)
  · obtain ⟨rfl,rfl⟩ := h.eq h' (hc.trans hc'.symm)
    rw [← hc] at hx hy
    exact ne (h.once hx hy)
  · exact ba (h'.previous_write h lt hc' hc hy hx ne.symm)


theorem payload (C : Clock H H.start) (hp : 230688 ≤ p ∧ p < 230704)
    (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (hl : H.X.In e (sm c p)) :
    Memory.Payload H c e := by
  rcases hm with rd|wr
  · obtain ⟨t,i,v,hc,he⟩ := C.reader rd hp hl
    have no : ¬H.X.Writes e := by simp [Writes,Exec.acc?,he,loaded,Op.writes]
    refine ⟨Exec.Data.read he,?_,fun h => (no h).elim,fun _ h => (no h).elim⟩
    rw [originCta,he,← hc]
    exact H.graph.own_cta he
  obtain ⟨t,i,n,x,s,hc,h,hx⟩ := C.writer wr ni hp hl
  refine ⟨Exec.Data.unit_write hx.write,?_,?_,?_⟩
  · rw [originCta,hx.write,← hc]
    exact H.graph.own_cta h.issue
  all_goals simp [wv,Exec.acc?,hx.write,Val.obj,Val.owed]

end Lachesis.SparseAttention.CLC.Clock
#print axioms Lachesis.SparseAttention.CLC.Clock.array

