import Kernels.MoeDispatch.Expert.Access
import Kernels.MoeDispatch.Expert.Value
import Kernels.MoeDispatch.Launch.Delivered
import Kernels.MoeDispatch.Launch.Lanes
import Kernels.MoeDispatch.Launch.Writer

/-! # A staging word has exactly one store

The host allocates staging per call and rank. The expert grid enumerates
all vectors of the staging tensor once. For the one word containing a
specified byte, even the component of that vector instruction is fixed.
-/

namespace Lachesis.Dispatch.Expert
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C}
    {j r z : Nat} {e f : H.E}

/-- The two location facts needed about writes of other grids. -/
structure Private (H : History S C) : Prop where
  supplied : ∀ {j r}, j < C.count → r < 8 → ∀ ⦃w z⦄, H.X.Writes w →
    H.X.In w (byte (localMem j r 4) z) → H.X.IsInit w
  staging : ∀ {j r}, j < C.count → r < 8 → ∀ ⦃w z⦄, H.X.Writes w → ¬H.X.IsInit w →
    H.X.In w (byte (localMem j r 5) z) →
    ∃ t : S.Thread, ∃ i k, t.1.val = launch j 3 r ∧ Access H t i k w

namespace Private
variable (W : Private H) (hj : j < C.count) (hr : r < 8)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte (localMem j r 5) z))
include W hj hr wr ni hit

private theorem writer :
    ∃ t : S.Thread, t.1.val = launch j 3 r ∧
      H.Writer t (after (entry t.1.val) (C.slots j) (256*t.2.1.val+t.2.2.val)+5)
        9 (16*(256*t.2.1.val+t.2.2.val)) z e := by
  obtain ⟨t,i,k,it,h⟩ := W.staging hj hr wr ni hit
  have tk : t.1.val/8%6 = 3 := by unfold launch at it; omega
  have ct : t.1.val/48 = j := by unfold launch at it; omega
  have rt : t.1.val%8 = r := by unfold launch at it; omega
  subst j r
  cases h with
  | input _ _ _ _ _ _ _ ev | source _ _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at wr
  | send pa p b hb hi hk ev =>
    subst i k
    by_cases dir : C.direct (t.1.val/48) (t.1.val%8) = true
    · rw [ite_eq_left dir,ite_eq_left dir] at ev
      rw [In,H.heap_own ev (H.buffers_at t.1 hr).memory] at hit
      obtain ⟨_,_,eq⟩ := AllReduce.globalBytes.mem.mp hit
      simp only [byte,Prod.mk.injEq,Loc.heap.injEq,localMem] at eq
      omega
    have region := H.tensor_at t.1 (p := 5) (i := 1) (by rw [tk]; simp [Calls.tensors,dir])
    have step := p.output_write
    rw [ite_eq_right dir,ite_eq_right dir] at ev step
    rw [In,H.heap_own ev region.memory] at hit
    obtain ⟨d,hd,eq⟩ := AllReduce.globalBytes.mem.mp hit
    simp only [byte,Prod.mk.injEq,Loc.heap.injEq] at eq
    exact ⟨t,it,⟨_,_,_,pa,step⟩,b,hb,d,hd,_,eq.2.2,ev⟩

theorem once (wf : H.X.Writes f) (nf : ¬H.X.IsInit f) (hf : H.X.In f (byte (localMem j r 5) z)) :
    e = f := by
  obtain ⟨t,it,wt⟩ := W.writer hj hr wr ni hit
  obtain ⟨u,iu,wu⟩ := W.writer hj hr wf nf hf
  have ht := wt.span
  have hu := wu.span
  have tk : t.1.val/8%6 = 3 := by unfold launch at it; omega
  have uk : u.1.val/8%6 = 3 := by unfold launch at iu; omega
  obtain rfl := flat_ext (it.trans iu.symm) (H.expert_dims t tk).2 (H.expert_dims u uk).2
    (by omega)
  exact wt.once wu

theorem read {t : S.Thread} {i k fp v} (idx : t.1.val = launch j 4 r)
    (ev : H.X.ev f = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩)) (past : H.PastGrid f) :
    H.X.Cause e f := by
  obtain ⟨u,iu,wu⟩ := W.writer hj hr wr ni hit
  obtain ⟨_,_,_,_,_,_,he⟩ := wu.store
  unfold launch at idx iu
  exact H.grid_cause (u := u) (t := t) (by simp [thOf,he]) (by simp [thOf,ev]) past
    (by omega) (by omega) (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev) (H.own_launch ev)

end Private
end Lachesis.Dispatch.Expert

#print axioms Lachesis.Dispatch.Expert.Private.read
