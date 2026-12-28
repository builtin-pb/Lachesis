import Kernels.MoeDispatch.Stage.Order
import Kernels.MoeDispatch.Stage.Return
import Kernels.MoeDispatch.Launch.Latest

/-! # Each combine load reads the return store of its own call

This is a statement about an arbitrary observed pulling instruction.
In particular it applies before the pulling block has exited.
-/

namespace Lachesis.Dispatch.RowWrites
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H}
    {j q r s a w i k : Nat} {n : Nat → Nat} {e : H.E} {t : S.Thread} {v : Val}
    (R : RowWrites F) (U : Fences F) (K : Exchange.Clock H) (W : Expert.Private H)
    (plansE : ∀ t : S.Thread, t.1.val/8%6 = 3 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (plansT : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (counts : CountReads H j q n)
    (hj : j < C.count) (hq : q < 8) (hr : r < 8)
    (hs : s < n r) (ha : a < 896) (hw : w < 4)
    (idx : t.1.val = launch j 5 r)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val q
      (At.contributions C.capacity + returnRow C j r s + 16*a + w*4) 4,.read .weak .ret v⟩))
    (heard : Heard F (2*j+1) q r e)
include R U K W plansE plansT counts hj hq hr hs ha hw idx ev heard

theorem returned : ∀ b < 4,
    let off := returnRow C j r s + 16*a + w*4 + b
    let addr := At.contributions C.capacity+off
    ∃ f, ¬H.X.IsInit f ∧ H.X.launchAt f = launch j (if C.direct j q then 3 else 4) q ∧
      puts H.X f q addr (C.data (localMem j q 4) off).val ∧
      H.X.rf f (byte q addr) e ∧ H.X.Cause f e := by
  intro b hb
  obtain ⟨f,ni,at_,put⟩ := Stage.return_store U K W plansE plansT counts hj hq hr hs ha hw hb heard
  let off := returnRow C j r s + 16*a + w*4 + b
  let z := At.contributions C.capacity+off
  have low : At.contributions C.capacity ≤ z := Nat.le_add_right _ _
  have high : z < At.size C.capacity := by
    have cap := (H.contract.valid.step j hj).2.1
    have row := (ticket_row hr (hs.trans_le (counts.bound _ hr))).1
    unfold z off At.size returnRow rowBytes
    omega
  have mem : H.X.In f (byte q z) := by
    obtain ⟨_,_,at_,_⟩ := put
    exact List.mem_of_getElem? at_
  have now : H.X.launchAt f/48 = j := by unfold launch at at_; split at at_ <;> omega
  obtain ⟨ne,cause⟩ := (R.output_read hq low high put.1 ni mem U plansT hr idx ev heard).1 now.le
  refine ⟨f,ni,at_,put,?_,cause⟩
  refine H.latest (by simp [Reads,acc?,ev,Op.reads]) ?_ put ni ne cause ?_
  · rw [In,H.heap_own ev (H.buffers_at t.1 hq).memory]
    exact AllReduce.globalBytes.mem.mpr ⟨b,hb,by simp [byte,Nat.add_assoc]⟩
  intro g wg ng hit
  rcases le_or_gt (H.X.launchAt g/48) j with le|lt
  · rcases R.output_le hq low high wg ng hit put.1 ni mem (le.trans now.ge) with eq|h
    · exact .inl eq
    exact .inr (.inl h)
  exact .inr (.inr ((R.output_read hq low high wg ng hit U plansT hr idx ev heard).2 lt))

theorem parts :
    ∃ y, v = .num y ∧ y < 2^32 ∧ ∀ b < 4,
      bits y (8*b) 8 = (C.data (localMem j q 4) (returnRow C j r s + 16*a + w*4 + b)).val := by
  have read : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
  have src (b) (hb : b < 4) (f)
      (rf : H.X.rf f (byte q (At.contributions C.capacity+returnRow C j r s+16*a+w*4+b)) e) :
      puts H.X f q (At.contributions C.capacity+returnRow C j r s+16*a+w*4+b)
        (C.data (localMem j q 4) (returnRow C j r s+16*a+w*4+b)).val := by
    obtain ⟨g,_,_,put,rg,_⟩ :=
      R.returned U K W plansE plansT counts hj hq hr hs ha hw idx ev heard b hb
    simp only [Nat.add_assoc] at put rg rf ⊢
    rwa [H.ok.wf.rf_unique _ _ _ _ rf rg]
  obtain ⟨y,reply,bound,val⟩ := H.parts read (H.heap_own ev (H.buffers_at t.1 hq).memory)
    (fun b => (C.data (localMem j q 4) (returnRow C j r s+16*a+w*4+b)).val) src
  exact ⟨y,by simpa [rv,acc?,ev,Op.rv?] using reply,bound,val⟩

end Lachesis.Dispatch.RowWrites
#print axioms Lachesis.Dispatch.RowWrites.returned
#print axioms Lachesis.Dispatch.RowWrites.parts
