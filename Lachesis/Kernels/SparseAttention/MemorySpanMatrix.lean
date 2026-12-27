import Kernels.SparseAttention.MemorySpanTrace
import Kernels.SparseAttention.MmaProfileCommit

/-! # Exact issue indices for the issuer's three batches -/

namespace Lachesis.SparseAttention.Memory
open Front Lachesis.SparseAttention.Mma

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j u m n r p I : Nat} {w : Profile t (H.runs t) r p I}

def AtIssue (H : History k d) (t : Thread k) (n : Nat) (S : Cursor) :=
  ∃ a, S.mark = some a ∧ Span H t n a S.issues

variable (st : Tree.Stamped (H.AtTick t) w.items w.pos)
include st

theorem copy_index (hi : i < 18) :
    AtIssue H t (w.pos (copyAt i)) (queryPos p i) := by
  let rot := decide (i < 2)
  have start := Span.initial (Mma.tagged st (w.queryWait rot) rfl)
  have f := (start.fence w.placed (w.queryRelease rot)).fence w.placed (w.queryAfter rot)
  have steps : ∀ a < 18, Sequence (H.runs t) w.pos (copyAt a) := by
    intro a ha
    obtain ⟨_,_,hr,obs,_⟩ := (w.copy ha).record w.placed
    rw [obs.effect] at hr
    exact ⟨_,_,hr,rfl,rfl⟩
  by_cases lo : i < 2
  · simp only [rot,decide_eq_true lo,queryBarrier,Box.qbar,↓reduceIte] at f
    simp only [copyAt,queryPos,ite_eq_left lo]
    refine ⟨_,rfl,f.run w.placed (by rw [w.length]; unfold size; omega) ?_⟩
    intro a ha
    simpa only [copyAt,ite_eq_left (by omega : a < 2)] using steps a (by omega)
  simp only [rot,decide_eq_false lo,queryBarrier,Box.qbar,Bool.false_eq_true,↓reduceIte] at f
  rw [copyAt,queryPos,ite_eq_right lo,ite_eq_right lo,show 20+i = 22+(i-2) by omega]
  refine ⟨_,rfl,f.run w.placed (by rw [w.length]; unfold size; omega) ?_⟩
  intro a ha
  have h := steps (a+2) (by omega)
  rwa [copyAt,ite_eq_right (by omega : ¬a+2 < 2),show 20+(a+2)=22+a by omega] at h

theorem product_index (hj : j < tiles k r) (hu : u < 2) (hi : i < 4) :
    AtIssue H t (w.pos (pvAt (tiles k r) j u i)) (block 229552 (I+j+1) (2*i+u)) := by
  let V := valueAt (tiles k r) j
  have start := Span.initial (Mma.tagged st (w.valueWait hj) rfl)
  have f := (start.fence w.placed (w.valueRelease hj)).fence w.placed (w.valueAfter hj)
  have eq : pvAt (tiles k r) j u i = V+3+(2*i+u) := by unfold pvAt V;omega
  rw [eq]
  refine ⟨_,rfl,f.run w.placed ?_ ?_⟩
  · rw [w.length]
    unfold valueAt scoreAt size
    split_ifs <;> omega
  intro n hn
  obtain ⟨_,_,hr,obs,_⟩ := (w.pv hj (show n%2 < 2 by omega) (show n/2 < 4 by omega)).record w.placed
  rw [obs.effect,pvAt,show V+(3+2*(n/2)+n%2) = V+3+n by omega] at hr
  exact ⟨_,_,hr,rfl,rfl⟩

theorem score_index (hj : j < tiles k r) (hi : i < 18) :
    AtIssue H t (w.pos (qkAt j i)) (scorePos (I+j) i) := by
  have steps : ∀ a < 18, Sequence (H.runs t) w.pos (qkAt j a) := by
    intro a ha
    obtain ⟨_,_,hr,obs,_⟩ := (w.qk hj ha).record w.placed
    rw [obs.effect] at hr
    exact ⟨_,_,hr,rfl,rfl⟩
  by_cases lo : i < 2
  · have start := Span.initial (Mma.tagged st (w.rotaryWait hj) rfl)
    have f := ((start.fence w.placed (w.rotaryProxy hj)).fence w.placed
      (w.rotaryRelease hj)).fence w.placed (w.rotaryAfter hj)
    rw [qkAt,scorePos,ite_eq_left lo,ite_eq_left lo,← Nat.add_assoc]
    refine ⟨_,rfl,f.run w.placed ?_ ?_⟩
    · rw [w.length]
      unfold size scoreAt
      split <;> omega
    intro a ha
    have h := steps a (by omega)
    rwa [qkAt,ite_eq_left (by omega : a < 2),← Nat.add_assoc] at h
  have hu : (i-2)/8 < 2 := by omega
  have start := Span.initial (Mma.tagged st (w.gatherWait hj hu) rfl)
  have f := start.fence w.placed (w.gatherAfter hj hu)
  rw [qkAt,scorePos,ite_eq_right lo,ite_eq_right lo,← Nat.add_assoc,← Nat.add_assoc]
  refine ⟨_,rfl,f.run w.placed ?_ ?_⟩
  · rw [w.length]
    unfold gatherBarrier halfAt size scoreAt first
    split_ifs <;> omega
  intro a ha
  let b := 2+8*((i-2)/8)+a
  have h := steps b (by unfold b;omega)
  rwa [qkAt,ite_eq_right (by unfold b;omega : ¬ b < 2),
    show (b-2)/8=(i-2)/8 by unfold b;omega,
    show (b-2)%8=a by unfold b;omega,← Nat.add_assoc,← Nat.add_assoc] at h

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.copy_index
#print axioms Lachesis.SparseAttention.Memory.score_index
#print axioms Lachesis.SparseAttention.Memory.product_index
