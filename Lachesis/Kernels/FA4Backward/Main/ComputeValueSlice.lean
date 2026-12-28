import Kernels.FA4Backward.Main.ComputeTurn

/-! # The five data intervals of a compute turn

The action lengths give the offsets. In particular a silent local
spill on one rank does not move the other rank's subsequent reads.
All indices are in chronological order. -/

namespace Lachesis.Backward.Main.Compute.Transfer
open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Transfer}
  {i k : Nat} {a b c : List Record}

def Slice (l : List Record) (k : Nat) (xs : List Record) : Prop :=
  ∀ {j z}, xs[j]? = some z → l[k+j]? = some z

private theorem Slice.keep (h : Slice a k c) : Slice (a++b) k c := by
  intro j z hit
  have eq := h hit
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).1,eq]

private theorem Slice.last (h : k = a.length) : Slice (a++b) k b := by
  intro j z hit
  rw [h,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hit]

theorem Valid.slices (h : r.Valid D t i) (m : Nat) :
    let l := (r.records t i m []).reverse
    let w := m+2+delayed i
    let n := (probabilities D t i).length
    Slice l 3 (readLog t m r.scores.fragment []).reverse ∧
    Slice l (5+(a1769 D t i).length) (r.scores.p.records t w []).reverse ∧
    Slice l (n+3) (({r.lo with ready := []} : Low).records t (w+7) []).reverse ∧
    Slice l (n+(lowActs t i).length) (r.hi.records t i (w+7+4) r.lo.a.s []).reverse ∧
    Slice l (n+(lowActs t i).length+(highActs t i).length+(returned D t).length)
      (stores t 132096 (other t r.lo.a.s r.hi.a.s)) := by
  intro l w n
  let x := (readLog t m r.scores.fragment []).reverse
  let p := (r.scores.p.records t w []).reverse
  let d := (({r.lo with ready := []} : Low).records t (w+7) []).reverse
  let u := (r.hi.records t i (w+7+4) r.lo.a.s []).reverse
  let v := stores t 132096 (other t r.lo.a.s r.hi.a.s)
  have eq : l = r.scores.ready ++ x ++ r.scores.release ++ p ++ r.scores.handoff ++
      r.lo.ready ++ d ++ u ++ r.retire ++ v ++ r.copy := by
    simp only [l,w,x,p,d,u,v,Transfer.records,High.records,log2654,log2505,Low.records,
      Delta.start,Scores.records,Prob.records,readLog]
    split_ifs <;> simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse,
      List.reverse_nil,List.append_assoc,List.append_nil,List.cons_append,List.nil_append]
  have ha : r.scores.ready.length = 3 := h.1.1
  have hb : r.scores.release.length = (a1769 D t i).length := h.1.2.1
  have hc : r.scores.handoff.length = (notify D t).length := h.1.2.2.2.2
  have he : r.lo.ready.length = 3 := h.2.1.1
  have hf : r.retire.length = (returned D t).length := h.2.2.2.1
  have hx : x.length = 2 := rfl
  have hp : p.length = 22 := rfl
  have hd : d.length+3 = (lowActs t i).length := rfl
  have hu : u.length = (highActs t i).length := by
    simp only [u,High.records,log2654,log2505,highActs,a2505,a2654,gate]
    split_ifs <;> rfl
  have hn : n = 5+(a1769 D t i).length+22+(notify D t).length := by
    simp only [n,probabilities,List.length_append]
    rfl
  rw [eq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · iterate 9 apply Slice.keep
    exact Slice.last ha.symm
  · iterate 7 apply Slice.keep
    apply Slice.last
    simp only [List.length_append]
    omega
  · iterate 4 apply Slice.keep
    apply Slice.last
    simp only [List.length_append]
    omega
  · iterate 3 apply Slice.keep
    apply Slice.last
    simp only [List.length_append]
    omega
  · apply Slice.keep
    apply Slice.last
    simp only [List.length_append]
    omega

end Lachesis.Backward.Main.Compute.Transfer
#print axioms Lachesis.Backward.Main.Compute.Transfer.Valid.slices
