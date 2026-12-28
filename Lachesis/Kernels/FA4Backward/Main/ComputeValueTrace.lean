import Kernels.FA4Backward.Main.ComputeValueSlice
import Kernels.FA4Backward.Main.ComputeValueStore

/-! # The records for one half of a compute turn

The two statistics are read with different vector widths at the
same packing of four heads. Keep the exact read replies and picks.
All record indices count forward from the first wait in the turn. -/

namespace Lachesis.Backward.Main.Compute.Transfer
open Front Setup Script
open AllReduce (readVec)
open Reduce (tcRead tcWrite)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Transfer}
  {i g j : Nat}

theorem Valid.readScore (h : r.Valid D t i) (m : Nat) (hg : g < 2) :
    ∃ (pc : Nat) (u : Told) (v : Pick),
      (r.records t i m []).reverse[3+g]? = some (tcRead t (m+g) pc (readCol t 0 g) u) ∧
      ∀ j < 32, r.score g j = Reduce.word u v j % 2^32 := by
  obtain ⟨atRead,_⟩ := h.slices m
  let p := r.scores.fragment
  rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
  · refine ⟨1713,p.u,p.v,atRead (j:=0) rfl,fun j hj => ?_⟩
    rw [score,Reduce.Fragment.raw,ite_eq_left (by omega),Nat.mul_zero,Nat.zero_add]
  · refine ⟨1730,p.u',p.v',atRead (j:=1) rfl,fun j hj => ?_⟩
    rw [score,Reduce.Fragment.raw,ite_eq_right (by omega),show 32*1+j-32 = j by omega]

theorem Valid.publish (h : r.Valid D t i) (m : Nat) (hg : g < 2) :
    let l := (r.records t i m []).reverse
    let a := 5+(a1769 D t i).length
    let reply := if g=0 then r.scores.p.a else r.scores.p.b
    (∀ k < 8, l[a+(13*g+k)]? =
      some (readVec (Stats.elements t false g k) .weak (reply.told k))) ∧
    ∃ pc u, l[a+(if g=0 then 12 else 21)]? =
      some (tcWrite t (m+2+delayed i+2+g) pc (writeCol t 0 g) u
        ((List.range 16).map (r.pWords g))) := by
  obtain ⟨_,atP,_⟩ := h.slices m
  rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
  · refine ⟨fun k hk => atP (j:=13*0+k) ?_,2200,r.scores.p.first,atP (j:=12) ?_⟩
    · interval_cases k <;> rfl
    · rw [← r.packedWords.1]
      rfl
  · refine ⟨fun k hk => atP (j:=13*1+k) ?_,2337,r.scores.p.second,atP (j:=21) ?_⟩
    · interval_cases k <;> rfl
    · rw [← r.packedWords.2.1]
      rfl

/-- Start of the block beginning with the dP read. -/
def dStart (D : Setup S) (t : S.Thread) (i g : Nat) :=
  (probabilities D t i).length + if g=0 then 3 else (lowActs t i).length

theorem Valid.differentiate (h : r.Valid D t i) (m : Nat) (hg : g < 2) :
    let l := (r.records t i m []).reverse
    let a := dStart D t i g
    let w := m+2+delayed i+7+4*g
    let d := r.delta g
    (∃ pc, l[a+0]? = some (tcRead t w pc (readCol t 1 g) d.read)) ∧
    (∀ k < 8, l[a+((if g=0 then 5 else 3)+k)]? = some (readVec (Stats.elements t true g k) .weak (d.dot.told k))) ∧
    ∃ pc, l[a+(if g=0 then 13 else 11)]? =
      some (tcWrite t (w+3) pc (writeCol t 1 g) d.write ((List.range 16).map (r.dWords g))) := by
  obtain ⟨_,_,lo,hi,_⟩ := h.slices m
  rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
  · refine ⟨⟨2371,lo (j:=0) rfl⟩,fun k hk => lo (j:=5+k) ?_,2480,lo (j:=13) ?_⟩
    · interval_cases k <;> rfl
    · rw [← r.packedWords.2.2.1]
      rfl
  · refine ⟨⟨2493,hi (j:=0) ?_⟩,fun k hk => hi (j:=3+k) ?_,2600,hi (j:=11) ?_⟩
    · simp only [High.records,log2654,log2505]
      split_ifs <;> rfl
    · simp only [High.records,log2654,log2505]
      split_ifs <;> interval_cases k <;> rfl
    · rw [← r.packedWords.2.2.2]
      simp only [High.records,log2654,log2505]
      split_ifs <;> rfl

theorem Valid.spill (h : r.Valid D t i) (m : Nat) (hg : g < 2) (hj : j < 4) :
    let l := (r.records t i m []).reverse
    let a := if g = block t%2 then (probabilities D t i).length+(lowActs t i).length+14
      else (probabilities D t i).length+(lowActs t i).length+(highActs t i).length+
        (returned D t).length
    let o := if g = block t%2 then 181248+16384*g else 132096
    l[a+j]? = (stores t o (r.dWords g))[j]? := by
  obtain ⟨_,_,_,hi,remote⟩ := h.slices m
  dsimp only
  rw [stores,List.getElem?_map,List.getElem?_range hj,Option.map_some]
  by_cases own : g = block t%2
  · rw [ite_eq_left own,ite_eq_left own,Nat.add_assoc]
    rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
    · refine hi (j:=14+j) ?_
      simp only [High.records,log2654,log2505,ite_eq_left (by omega : block t%2 ≠ 1),
        ite_eq_right (by omega : ¬block t%2 ≠ 0)]
      interval_cases j <;> rfl
    · refine hi (j:=14+j) ?_
      simp only [High.records,log2654,log2505,ite_eq_left (by omega : block t%2 ≠ 0),
        ite_eq_right (by omega : ¬block t%2 ≠ 1)]
      interval_cases j <;> rfl
  · rw [ite_eq_right own,ite_eq_right own]
    refine remote (j:=j) ?_
    rw [r.exchange,show 1-block t%2 = g by omega,stores,List.getElem?_map,
      List.getElem?_range hj,Option.map_some]

end Lachesis.Backward.Main.Compute.Transfer
#print axioms Lachesis.Backward.Main.Compute.Transfer.Valid.readScore
#print axioms Lachesis.Backward.Main.Compute.Transfer.Valid.publish
#print axioms Lachesis.Backward.Main.Compute.Transfer.Valid.differentiate
#print axioms Lachesis.Backward.Main.Compute.Transfer.Valid.spill
