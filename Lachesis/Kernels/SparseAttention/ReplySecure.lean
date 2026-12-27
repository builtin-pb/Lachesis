import Kernels.SparseAttention.ReplyValue

/-! # Safety of all bytes of the two scheduler barriers -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
  {C : Clock H H.start} {o c i j p n : Nat} {e f : H.E} {b : Bool}

theorem protected_word (C : Clock H H.start) {done : Prop}
    (hp : offset b ≤ o ∧ o < offset b+8) : Secure H (sm c o) done := by
  obtain ⟨_,_,_,_,_,_,_,space,home,_⟩ := H.graph
  refine ⟨?_,Sources.of_fed ?_,?_,?_,?_,?_,?_⟩
  · intro a z ne hw hm ni nj ha hz _
    obtain ⟨_,_,hc,x⟩ := C.on_barrier ni (.inr hw) hp ha
    obtain ⟨_,_,hc',y⟩ := C.on_barrier nj hm hp hz
    by_cases ar : H.X.Reads a
    · by_cases zr : H.X.Reads z
      · exact .inl (.inr ⟨x.obj ar,y.obj zr,fun l => by rw [Exec.In,Exec.In,x.fp,y.fp,hc,hc']⟩)
      exact .inr (.inr (.inl (y.first x (hc'.trans hc.symm) zr ne.symm)))
    exact .inr (.inl (x.first y (hc.trans hc'.symm) ar ne))
  · intro r _ rd ni plain hr _ _
    obtain ⟨_,_,_,x⟩ := C.on_barrier ni (.inl rd) hp hr
    cases plain.symm.trans (x.obj rd)
  · intro _ a ni hm ha
    obtain ⟨_,_,_,x⟩ := C.on_barrier ni hm hp ha
    exact x.sound.1

  · intro a z co _ ob wo ni ha hz
    by_cases init : H.X.IsInit a
    · obtain ⟨l,v,he⟩ := init
      obtain rfl : sm c o = l := by simpa [Exec.In,Exec.fp,he] using ha
      obtain ⟨_,hx⟩ := H.initial (sm c o)
      rw [wv,H.graph.init_unique he hx,hx] at ob
      cases ob
    have hw := (H.ok.wf.co_wf _ _ co).1
    obtain ⟨_,_,hc,x⟩ := C.on_barrier init (.inr hw) hp ha
    obtain ⟨_,_,hc',y⟩ := C.on_barrier ni (.inr wo.1) hp hz
    have ne : z ≠ a := by rintro rfl; exact H.ok.wf.co_irrefl _ co
    exact H.ok.co_cycle co (H.ok.co_of_cause wo.1 hw ⟨_,hz,ha⟩ ne
      (y.first x (hc'.trans hc.symm) wo.2 ne))
  · intro _ _ _ _ _ _
    rw [space]
    nofun
  · intro _ a remote
    obtain ⟨_,_,hc,x⟩ := C.on_barrier remote.not_init remote.1 hp remote.2.1
    exact (remote.2.2.2 (by rw [x.origin,hc,home]; rfl)).elim
  · intro _ _ a hw ni ha _
    obtain ⟨_,_,_,x⟩ := C.on_barrier ni (.inr hw) hp ha
    exact x.sound.2

end Lachesis.SparseAttention.CLC.Clock
#print axioms Lachesis.SparseAttention.CLC.Clock.protected_word

