import Kernels.SparseAttention.OutputTraceBatch

/-! # All four batches of one completed output trace -/

namespace Lachesis.SparseAttention.Tree.Trace
open Front Output

variable {k : KLaunch} {t : Thread k} {r i m n a : Nat}
  {live : Bool} {xs : List Tree.Item} {q : Tree}

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.maxSteps 220

theorem output (tr : Trace m (Tree.output t r i live a q) xs n .done) :
    ∃ pre ys acc vs, xs = pre ++ ys ∧ pre.length = 5 + 4*period t live ∧
      Sites t r i a m live pre acc vs ∧ Trace (m+meets t live) q ys n .done := by
  obtain ⟨x0,xs,rfl,wait,tr⟩ := tr.uncons
  obtain ⟨x1,xs,rfl,proxy,tr⟩ := tr.uncons
  obtain ⟨x2,xs,rfl,after,tr⟩ := tr.uncons
  change Trace m (oBatch t r (i%3) 0 live a <| oBatch t r (i%3) 1 live a <|
    oBatch t r (i%3) 2 live a <| oBatch t r (i%3) 3 live a <| oCommit q) xs n .done at tr
  obtain ⟨p0,xs,a0,v0,rfl,h0,b0,tr⟩ := oSegment tr
  obtain ⟨p1,xs,a1,v1,rfl,h1,b1,tr⟩ := oSegment tr
  obtain ⟨p2,xs,a2,v2,rfl,h2,b2,tr⟩ := oSegment tr
  obtain ⟨p3,xs,a3,v3,rfl,h3,b3,tr⟩ := oSegment tr
  have mt : m+meetings t live+meetings t live+meetings t live+meetings t live =
      m+meets t live := by unfold meetings meets loads elects; omega
  rw [mt] at tr
  obtain ⟨x,ys,rfl,commit,tr⟩ := tr.uncons
  let b := [x0,x1,x2]
  let pre := b ++ p0 ++ p1 ++ p2 ++ p3
  let acc := fun j => [a0,a1,a2,a3].getD j (fun _ => 0)
  let vs := fun j => [v0,v1,v2,v3].getD j (fun _ => 0)
  simp only [extra,show (0:Nat) ≠ 3 by decide,show (1:Nat) ≠ 3 by decide,
    show (2:Nat) ≠ 3 by decide,↓reduceIte,Nat.add_zero] at h0 h1 h2 h3
  have len : pre.length = 4+4*period t live := by
    simp only [pre,b,List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨pre ++ [x],ys,acc,vs,?_,?_,?_,tr⟩
  · simp only [pre,b,List.append_assoc,List.cons_append,List.nil_append]
  · rw [List.length_append,len,List.length_singleton]; omega
  refine ⟨⟨x0,rfl,wait,trivial⟩,⟨x1,rfl,proxy,trivial⟩,⟨x2,rfl,after,trivial⟩,?_,?_
    ⟩
  · intro j hj
    interval_cases j
    · have h := b0.frame (off := 3+0*period t live) b (p1 ++ p2 ++ p3 ++ [x]) (by simp [b])
      rw [show m+0*meetings t live = m by omega]
      simpa only [pre,List.append_assoc] using! h
    · have h := b1.frame (off := 3+1*period t live) (b ++ p0) (p2 ++ p3 ++ [x])
        (by rw [List.length_append,h0,one_mul]; rfl)
      rw [one_mul]
      simpa only [pre,List.append_assoc,one_mul] using! h
    · have h := b2.frame (off := 3+2*period t live) (b ++ p0 ++ p1) (p3 ++ [x])
        (by simp only [List.length_append,b,List.length_cons,List.length_nil]; omega)
      rw [show m+2*meetings t live = m+meetings t live+meetings t live by omega]
      simpa only [pre,List.append_assoc] using! h
    · have h := b3.frame (off := 3+3*period t live) (b ++ p0 ++ p1 ++ p2) [x]
        (by simp only [List.length_append,b,List.length_cons,List.length_nil]; omega)
      rw [show m+3*meetings t live = m+meetings t live+meetings t live+meetings t live by omega]
      simpa only [pre,List.append_assoc] using! h
  · refine ⟨x,?_,commit,trivial⟩
    rw [← len,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl

end Lachesis.SparseAttention.Tree.Trace
#print axioms Lachesis.SparseAttention.Tree.Trace.output
