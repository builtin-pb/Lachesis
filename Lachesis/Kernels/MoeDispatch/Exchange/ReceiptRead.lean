import Kernels.MoeDispatch.Exchange.Versions
import Kernels.AllReduce.Ring.Initial

/-! # Which count the sanitize and stage grids read

Both consumers are after dispatch on their own rank. A local dispatch
exit entails a post from the sender, and therefore the count write.
All older copies and clears have been overwritten. -/

namespace Lachesis.Dispatch.Exchange.Receipts
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} (R : Receipts D F) {x j s r b : Nat}
    {e w : H.E} {n : Nat → Nat} {l : Location}
include R

private theorem observe (hr : r < 8) (hs : s < 8)
    (post : Copy D j s r w) (g : Taken H j r e) (rd : H.X.Reads e)
    (wr : H.X.Writes w) (nw : ¬ H.X.IsInit w) (hit : H.X.In w l)
    (hl : l ∈ globalBytes r (At.received (C.before+j) s) 4) :
    H.X.In e l → H.X.rf w l e := by
  intro he
  have h : Version D s r (C.before+j) w (2*j+1) := .copy rfl post
  obtain ⟨ne,ca⟩ := h.before_read R hr hs rfl g le_rfl
  obtain ⟨f,rf⟩ := H.ok.wf.rf_total _ _ rd he
  obtain ⟨wf,_,hf,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have nf : ¬H.X.IsInit f := fun init => H.ok.no_read_init rf init wr hit nw ne ca
  obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp hl
  obtain ⟨c,hc⟩ := R.version hr hs hb wf nf hf
  rcases lt_trichotomy c (2*j+1) with lt|eq|gt
  · obtain ⟨diff,edge⟩ := hc.earlier R hr hs h lt
    exact (H.ok.no_read_overwritten rf wr hit diff.symm ne ca
      (H.ok.co_of_cause wf wr ⟨_,hf,hit⟩ diff edge)).elim
  · rwa [h.once R hr hs hc eq.symm]
  exact (H.ok.not_cause_rf rf (hc.after_read R hr hs g gt)).elim

theorem counts (hr : r < 8) (bound : ∀ s < 8, n s ≤ C.slots j)
    (value : ∀ s < 8, CountValue D j s r (n s)) : CountReads H j r n := by
  refine ⟨bound,?_⟩
  intro t e i k s v idx hs ev
  have hj : j < C.count := by have := H.contract.bound t.1; unfold launch at idx; omega
  have dim := H.contract.valid.step j hj
  have small := (bound s hs).trans (dim.2.1.trans H.contract.valid.room)
  have th : H.X.thOf e = some t := by simp [thOf,ev]
  have g : Taken H j r e :=
    ⟨t,th,idx,by simp [Plain,tcgen05,issueOf,ev],proxy_own ev⟩
  have end_ : ∀ u : S.Thread, u.1.val = launch j 1 r → ∃ q k w, H.X.ev w = .own u q k .exit := by
    intro u hu
    unfold launch at hu idx
    exact H.stream_exit th (by omega) (by omega) (.inr (by omega))
  obtain ⟨w,post⟩ := R.forwarded hj hr hs end_
  obtain ⟨u,_,_,_,store,exact_⟩ := post.store R.clock hs hr
  rw [exact_ _ (value s hs)] at store
  have fw := H.heap_own store (H.buffers_at u.1 hr).memory
  have fe := H.heap_own ev (H.buffers_at t.1 hr).memory
  have wr : H.X.Writes w := by simp [Writes,acc?,store,Op.writes]
  have rd : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
  have val : H.X.wv w = .num (n s) := by rw [wv,acc?,store]; rfl
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,ev]; rfl
  rw [← rv,← val]
  refine H.ok.rv_eq rd ?_ (fw.trans fe.symm) (.inr ⟨_,8,val,?_,?_⟩)
  · intro l hl
    have hit : H.X.In w l := by rwa [In,fw,← fe]
    exact R.observe hr hs post g rd wr (not_init_own store) hit (by rwa [← fe]) hl
  · rw [fe]; exact AllReduce.globalBytes.eight H.graph
  rw [fe,AllReduce.globalBytes.length]
  omega

end Lachesis.Dispatch.Exchange.Receipts
#print axioms Lachesis.Dispatch.Exchange.Receipts.counts
