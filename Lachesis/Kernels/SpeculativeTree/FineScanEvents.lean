import Kernels.SpeculativeTree.FineScanTrace

/-! # What each lane does in shared memory and which value it offers -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open FinalShared (dynName read write)
variable {S : Launches} {t : S.Thread} {x : Batch} {c i j : Nat} {r : Record}

theorem mem_series {m pc stride : Nat} {f : Nat → Nat → Nat} {d : Nat → Told} :
    (i,r) ∈ series t j m pc stride f d ↔
    ∃ k < 5, i = j+stride*k ∧
      r = Dispatch.ballot (S:=S) t (m+k) (pc+stride*k) (f k (t.2.2.val%32)) (d k) := by
  simp only [series,List.mem_map,List.mem_range,Prod.mk.injEq]
  exact exists_congr fun _ => by tauto

theorem LaneScan.mem {d : LaneScan} :
    let f := laneInput x t c
    let l := t.2.2.val%32
    let w := t.2.2.val/32
    (i,r) ∈ d.events x t c j ↔
    (∃ k < 5, i = j+3+5*k ∧
      r = Dispatch.ballot (S:=S) t (9+k) (442+5*k) (up f k l) (d.rise k)) ∨
    (i = j+28 ∧ r = Dispatch.ballot (S:=S) t 14 467 (up f 5 l) d.idx) ∨
    (∃ k < 5, i = j+32+5*k ∧
      r = Dispatch.ballot (S:=S) t (15+k) (471+5*k) (down f k l) (d.fall k)) ∨
    (i = j+55 ∧ r = write (S:=S) t dynName (4*w) (warps x t.2.1.val c w)) ∨
    (i = j+56 ∧ r = Dispatch.barrier (S:=S) t 20 495 d.sync) := by
  simp only [events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,mem_series,or_assoc]

theorem WarpScan.mem {d : WarpScan} :
    let f := warps x t.2.1.val c
    let l := t.2.2.val%32
    let u := t.2.2.val
    (i,r) ∈ d.events x t c j ↔
    (u < 32 ∧ (
      (i = j+15 ∧ r = read (S:=S) t dynName (4*u) (.num (f u))) ∨
      (∃ k < 5, i = j+16+3*k ∧
        r = Dispatch.ballot (S:=S) t (21+k) (512+3*k) (up f k l) (d.rise k)) ∨
      (∃ k < 5, i = j+32+4*k ∧
        r = Dispatch.ballot (S:=S) t (26+k) (528+4*k) (down f k l) (d.fall k)) ∨
      (i = j+51 ∧ r = write (S:=S) t dynName (4*u) (down f 5 u)))) ∨
    (i = j+(warpSteps t-1) ∧ r = Dispatch.barrier (S:=S) t (warpMeets t-1) 549 d.sync) := by
  by_cases e : t.2.2.val < 32 <;>
    simp only [events,e,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq,mem_series,or_assoc,false_and,true_and]

theorem mem_carry :
    let w := t.2.2.val/32
    (i,r) ∈ carryEvents x t c j ↔
    i = j ∧ r = read (S:=S) t dynName (4*w) (.num (down (warps x t.2.1.val c) 5 w)) := by
  simp only [carryEvents,List.mem_singleton,Prod.mk.injEq]

end Lachesis.SpeculativeTree.Fine
