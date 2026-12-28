import Kernels.FA4Backward.Main.ComputeValueWindows

/-! # Every tensor cell in a multiply is in A, C or D -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S} {e : H.E}
  {c r d j h a b i q n : Nat} {p : Product t} {v : Pick} {u : Told} {slot : Option Nat}

def Component (H : History S) (e : H.E) (x : Mma) (slot : Option Nat) (d : Nat) : Prop :=
  ((H.X.Writes e ∧ H.X.operand? e = none ∨
    H.X.Reads e ∧ x.accumulate = true ∧ H.X.operand? e = some .acc) ∧
      x.d ≤ d ∧ d < x.d + (if x.m = 128 then 64 else 128)) ∨
  (H.X.Reads e ∧ H.X.operand? e = some .tmem ∧ ∃ a, slot = some a ∧ a ≤ d ∧ d < a+8)

private theorem mma_work
    (hr : (H.runs t)[n]? = some (p.record u v))
    (here : AtIssue H t n e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    Product.Work H t n p.x.issue e := by
  rcases here.raw hr with ⟨s,m,y,hb,own⟩|⟨o,k,m,y,b,op,hb,own,_,ev,_⟩
  · cases s <;> rcases m with _|_|m <;> simp [Product.record] at hb
    all_goals
      subst y
      rw [In,fp_own own] at hit
      cases hit
  have hk : k < 2 := by
    rcases k with _|_|k
    · decide
    · decide
    simp [Product.record] at hb
  have eq : y = .issue p.x.issue := by interval_cases k <;> exact (Option.some.inj hb).symm
  subst y
  exact ⟨o,own,by rw [issueOf,ev]⟩

theorem mma (ht : Active D t)
    (hr : (H.runs t)[n]? = some (p.record u v))
    (here : AtIssue H t n e)
    (visit : Visit H e (some 1,.cell c r d)) (lay : PairedLayout p.x)
    (src : Packed p slot) :
    Product.Work H t n p.x.issue e ∧ Payload H e ∧ Whole H e ∧
      Touch H e (some 1,.cell c r d) ∧
      (∃ j < 2, block t+j = c) ∧ r < 128 ∧ Component H e p.x slot d := by
  have hit := visit.2.2
  have hw := mma_work hr here hit
  refine ⟨hw,?_⟩
  obtain ⟨_,_,_,named,_⟩ := H.graph
  obtain ⟨o,own,iso⟩ := hw
  rcases visit.2.1 with rd|wr
  · obtain ⟨j,hj,fp,op,z,_,inp,ev⟩ := Product.read_name named hr own iso rd
    have loc : (some 1,.cell c r d) ∈ fp := unit_hit hit ev
    refine ⟨payload_read ev,?_⟩
    rcases src inp loc with ⟨acc,rfl,rfl⟩|⟨a,ha,rfl,rfl⟩
    · obtain ⟨cta,row,ds⟩ := destination lay loc
      exact ⟨whole (dest_cells ht) (fun _ => by rw [In,fp_unit ev]),
        Touch.output ht ev (by simp [Op.operand?]) loc,⟨j,hj,cta⟩,row,
        .inl ⟨.inr ⟨rd,acc,by rw [Exec.operand?,acc?,ev]; rfl⟩,ds⟩⟩
    obtain ⟨cta,row,ds⟩ := packed_loc loc
    exact ⟨whole (packed_cells ht) (fun _ => by rw [In,fp_unit ev]),
      Touch.of_unit D ev (packed_cells ht) (by simp [Op.operand?]) loc,⟨j,hj,cta⟩,row,
      .inr ⟨rd,by rw [Exec.operand?,acc?,ev]; rfl,⟨a,ha,ds⟩⟩⟩
  obtain ⟨j,hj,z,_,_,ev⟩ := Product.write_name named hr own iso wr
  have loc := Product.write_hits hit ev
  obtain ⟨cta,row,ds⟩ := destination lay loc
  exact ⟨payload_write ev,whole (dest_cells ht) (fun _ => by rw [In,fp_unit ev]),
    Touch.output ht ev (by simp [Op.operand?]) loc,⟨j,hj,cta⟩,row,
    .inl ⟨.inl ⟨wr,by rw [Exec.operand?,acc?,ev]; rfl⟩,ds⟩⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.mma
