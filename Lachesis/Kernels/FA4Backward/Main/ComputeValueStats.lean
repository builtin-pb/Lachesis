import Kernels.FA4Backward.Main.ComputeValueOwner
import Kernels.FA4Backward.Main.ComputeValueTrace

/-! # Which four bytes of each copied statistic a producer uses

The LSE transfer is four single words per vector. For the dot,
two adjacent columns of that same layout share one eight-byte
read. The selected word sits in the same position relative to
the 512-byte row copied from the preprocessing result. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script
open AllReduce (readVec)

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Transfer}

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem stat_word (t : S.Thread) (u : Told) (dot : Bool) (g a : Nat)
    {k : Nat} (hk : k < Stats.count dot) :
    ((readVec (Stats.elements t dot g a) .weak u).own[0]?).bind (·[k]?) =
      some (.acc ⟨sharedBytes (block t) (Stats.loc t dot g a + k*Stats.laneWidth dot)
        (Stats.laneWidth dot), .read .weak .ret (u.own k)⟩) := by
  simp [readVec,Stats.elements,List.getElem?_zipIdx,List.getElem?_range hk]

namespace Producer

def column (p : Producer D) := 32*Final.group p.t + 64*p.g + p.j

theorem column_lt (p : Producer D) : p.column < 128 := by
  have group := group_bound p.t
  have g := p.half
  have j := p.col
  unfold column
  omega

theorem parity (p : Producer D) : p.column%2 = p.j%2 := by unfold column; omega

theorem statistic_eq (p : Producer D) (x : Buffer) :
    let e := element D p.t p.i p.g p.j
    Load.source D p.t x (firstTile D p.t+p.i) + 4*p.column =
      statistic D.c x (Load.batch D p.t) e.h e.i := by
  intro e
  rw [Load.word,show p.column%4 = p.j%4 by unfold column; omega]
  rfl

theorem lse_record (p : Producer D) (h : r.Valid D p.t p.i) (m : Nat) :
    let n := 5+(a1769 D p.t p.i).length+(13*p.g+p.j/4)
    ∃ (v : Val) (choice : Nat),
      (((r.records p.t p.i m []).reverse[n]?).bind (fun z => z.own[0]?)).bind (·[p.j%4]?) =
        some (.acc ⟨sharedBytes (block p.t) (214016+4*p.column) 4,.read .weak .ret v⟩) ∧
      r.lse p.g p.j = v.loaded 4 choice := by
  have hj := p.col
  obtain ⟨hit,_⟩ := h.publish m p.half
  let a := if p.g=0 then r.scores.p.a else r.scores.p.b
  intro n
  refine ⟨(a.told (p.j/4)).own (p.j%4),(a.pick (p.j/4)).num (p.j%4),?_,rfl⟩
  unfold n
  have addr : Stats.loc p.t false p.g (p.j/4) + p.j%4*Stats.laneWidth false =
      214016+4*p.column := by
    simp only [Stats.loc,Stats.off,Stats.start,Stats.laneWidth,Bool.false_eq_true,↓reduceIte,column]
    omega
  rw [hit _ (by omega),Option.bind_some,
    stat_word _ _ _ _ _ (by change p.j%4 < 4; omega),addr]
  rfl

theorem dot_record (p : Producer D) (h : r.Valid D p.t p.i) (m : Nat) :
    let n := Transfer.dStart D p.t p.i p.g+((if p.g=0 then 5 else 3)+p.j/4)
    ∃ (v : Val) (choice : Nat),
      (((r.records p.t p.i m []).reverse[n]?).bind (fun z => z.own[0]?)).bind (·[p.j/2%2]?) =
        some (.acc ⟨sharedBytes (block p.t) (214528+8*(p.column/2)) 8,.read .weak .ret v⟩) ∧
      r.dot p.g p.j = bits (v.loaded 8 choice) (32*(p.column%2)) 32 := by
  have hj := p.col
  obtain ⟨_,hit,_⟩ := h.differentiate m p.half
  let a := (r.delta p.g).dot
  intro n
  refine ⟨(a.told (p.j/4)).own (p.j/2%2),(a.pick (p.j/4)).num (p.j/2%2),?_,?_⟩
  · unfold n
    have addr : Stats.loc p.t true p.g (p.j/4) + p.j/2%2*Stats.laneWidth true =
        214528+8*(p.column/2) := by
      simp only [Stats.loc,Stats.off,Stats.start,Stats.laneWidth,↓reduceIte,column]
      omega
    rw [hit _ (by omega),Option.bind_some,
      stat_word _ _ _ _ _ (by change p.j/2%2 < 2; omega),addr]
    rfl
  rw [p.parity,show p.j/4 = p.j/2/2 by omega]
  rfl

end Producer
end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Producer.lse_record
#print axioms Lachesis.Backward.Main.Compute.Producer.dot_record
