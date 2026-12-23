import Proofs.Snapshot.Shared.Project.Calculate

/-!
# Crossing an opaque part of the control flow

A region has one forward exit. Its paths may branch, repeat, fail or
stop inside it. We need neither a path length nor a progress assumption
to know which registers a later visit will see. A position beyond the
given prefix means that the boundary has not been reached.
-/

namespace Lachesis.Project

open Flow

def intact (lo hi : Nat) (keep : List Nat) (code : List Line) : Bool :=
  decide (lo ≤ hi) && code.zipIdx.all fun ⟨(g,i),p⟩ =>
    if lo ≤ p ∧ p < hi then
      !(i matches .exit) && (Warp.succs p g i).all (fun q => decide (lo ≤ q ∧ q ≤ hi)) &&
      keep.all (fun d => !(Instr.dsts i).contains d)
    else true

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {i j k a b c : Nat} {ds : List Nat}

theorem intact.step {s z : State} {r : StepOut L}
    (ok : intact a b ds e.code) (lo : a ≤ s.pc) (hi : s.pc < b)
    (next : Issued e s r z) :
    (a ≤ z.pc ∧ z.pc ≤ b) ∧ ∀ d ∈ ds, z.regs d = s.regs d := by
  obtain ⟨g,o,site,follow,frame⟩ := next.frame
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 ((g,o),s.pc)
    (List.mk_mem_zipIdx_iff_getElem?.2 site)
  simp only [lo,hi,and_self,ite_true,Bool.and_eq_true] at h
  refine ⟨?_,fun d hd => frame _ (by simpa using List.all_eq_true.mp h.2 d hd)⟩
  rcases follow with eq | eq | ⟨_,rfl⟩ | edge
  · omega
  · omega
  · have bad := h.1.1
    contradiction
  exact of_decide_eq_true (List.all_eq_true.mp h.1.2 z.pc edge)

namespace Trace
variable {x : Trace e rs}

/-- All earlier states are in the open part. This records the
instruction coverage even if the prefix ends in the middle. -/
structure Passage (x : Trace e rs) (i j a b : Nat) : Prop where
  le : i ≤ j
  ordered : a ≤ b
  inside : ∀ ⦃k⦄, i ≤ k → k < j → k ≤ rs.length → a ≤ (x.st k).pc ∧ (x.st k).pc < b
  endAt : j ≤ rs.length → (x.st j).pc = b

omit [DecidableEq L] in
theorem Passage.bounds (w : x.Passage i j a b)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) :
    a ≤ (x.st k).pc ∧ (x.st k).pc ≤ b := by
  rcases hi.eq_or_lt with rfl | lt
  · rw [w.endAt live]; exact ⟨w.ordered,le_rfl⟩
  exact (w.inside lo lt live).imp_right Nat.le_of_lt

omit [DecidableEq L] in
theorem Passage.join (u : x.Passage i j a b) (v : x.Passage j k b c) :
    x.Passage i k a c := by
  refine ⟨u.le.trans v.le,u.ordered.trans v.ordered,?_,v.endAt⟩
  intro m lo hi le
  rcases lt_or_ge m j with lt | ge
  · obtain ⟨l,h⟩ := u.inside lo lt le
    exact ⟨l,h.trans_le v.ordered⟩
  obtain ⟨l,h⟩ := v.inside ge hi le
  exact ⟨u.ordered.trans l,h⟩

omit [DecidableEq L] in
theorem Passage.single (pc : i ≤ rs.length → (x.st i).pc = a)
    (step : i+1 ≤ rs.length → (x.st (i+1)).pc = a+1) :
    x.Passage i (i+1) a (a+1) := by
  refine ⟨by omega,by omega,?_,step⟩
  intro j lo hi le
  obtain rfl : j = i := by omega
  rw [pc le]
  omega

theorem cross {i : Nat} (x : Trace e rs) (ok : intact a b ds e.code)
    (beginAt : i ≤ rs.length → a ≤ (x.st i).pc ∧ (x.st i).pc ≤ b) :
    ∃ j, x.Passage i j a b ∧ (j ≤ rs.length → ∀ d ∈ ds, (x.st j).regs d = (x.st i).regs d) := by
  have ab := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  by_cases live : i ≤ rs.length
  · obtain ⟨lo,hi⟩ := beginAt live
    rcases hi.eq_or_lt with eq | lt
    · exact ⟨i,⟨le_rfl,ab,by intros; omega,fun _ => eq⟩,by intros; rfl⟩
    by_cases last : i = rs.length
    · exact ⟨i+1,⟨by omega,ab,by intro j hj h _; rw [show j = i by omega]; exact ⟨lo,lt⟩,
        by intros; omega⟩,by intros; omega⟩
    obtain ⟨pos,carry⟩ := intact.step ok lo lt (x.step (List.getElem?_eq_getElem (show i < rs.length by omega)))
    obtain ⟨j,travel,fields⟩ := cross (i := i+1) x ok (fun _ => pos)
    refine ⟨j,⟨by have := travel.le; omega,ab,?_,travel.endAt⟩,
      fun v d hd => (fields v d hd).trans (carry d hd)⟩
    intro k l u v
    rcases l.eq_or_lt with rfl | l
    · exact ⟨lo,lt⟩
    exact travel.inside l u v
  exact ⟨i,⟨le_rfl,ab,by intros; omega,by intros; omega⟩,by intros; omega⟩
termination_by rs.length-i
decreasing_by omega

end Trace
end Lachesis.Project
