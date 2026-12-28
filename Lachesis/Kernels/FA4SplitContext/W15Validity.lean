import Kernels.FA4SplitContext.W15Quota

/-! # Both mailbox words stay in their initial phase through the last update

The new phase can be observed at the drain, but no update reads it.
Validity of the queries depends only on reading a barrier state.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Classical
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x : Nat} {empty : Bool} {e w z : H.E}

def Queries (H : History c S p f a) :=
  ∀ x < c.grid, ∀ empty e, Sampled H x empty e → ∃ a ∈ H.X.acc? e, a.2.query

theorem Arrived.fp (h : Arrived H x empty e) :
    H.X.fp e = Tile.shared x (offset empty) 8 := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := h
  exact shared_fp ev

theorem Sampled.fp (h : Sampled H x empty e) :
    H.X.fp e = Tile.shared x (offset empty) 8 := by
  obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := h
  exact shared_fp ev

theorem Arrived.defined (G : Setup H) (hx : x < c.grid) (h : Arrived H x empty e) :
    ∀ a ∈ H.X.acc? e, a.2.defined = true := by
  obtain ⟨z,fresh,_⟩ := G.ready x hx empty e (.inl h)
  have value := (rank_state H.ok (mailbox G hx fresh) e (mem_arrivals.mpr h)).1
  obtain ⟨_,_,v,_,_,_,ev⟩ := h
  have eq := (show H.X.rv e = v by rw [rv,acc?,ev]; rfl).symm.trans value
  rw [eq] at ev
  simp only [acc?,ev,Option.mem_def,Option.some.injEq]
  rintro _ rfl
  change (Upd.mbStep 1 0 (.mbar (MbState.after (capacity empty).1 (H.X.rank (arrivals H x empty) e)))).isSome = true
  rw [MbState.after_succ (capacity empty).2.1]
  rfl

theorem Arrived.phase (F : Frame H) (D : Domains H) (G : Setup H) (R : Returns H)
    (hx : x < c.grid) (h : Arrived H x empty e) : (H.X.rv e).phase = 0 := by
  obtain ⟨z,fresh,_⟩ := G.ready x hx empty e (.inl h)
  have low := MbWord.rank_lt_card (mem_arrivals.mpr h) H.ok
  have le : (arrivals H x empty).card ≤ (capacity empty).1 := by
    cases empty
    · exact full_count F D G x
    exact (empty_count F D G R x).1
  rw [(rank_state H.ok (mailbox G hx fresh) e (mem_arrivals.mpr h)).1]
  exact Nat.div_eq_of_lt (low.trans_le le)

theorem Sampled.defined (G : Setup H) (Q : Queries H)
    (hx : x < c.grid) (h : Sampled H x empty e) :
    ∀ a ∈ H.X.acc? e, a.2.defined = true := by
  obtain ⟨z,fresh,_⟩ := G.ready x hx empty e (.inr h)
  obtain ⟨a,ha,pos⟩ := Q x hx empty e h
  have same : H.X.SameFp e z := fun _ => by rw [In,In,h.fp,fresh.fp]
  obtain ⟨_,_,_,_,u,v,_,_,ev⟩ := h
  have read : H.X.Reads e := by rw [Reads,acc?,ev]; rfl
  obtain ⟨N,value,_⟩ := mb_read H.ok (mailbox G hx fresh) read same (not_init_own ev)
  have eq := (show H.X.rv e = v by rw [rv,acc?,ev]; rfl).symm.trans value
  rw [eq] at ev
  simp only [acc?,ev,Option.mem_def,Option.some.injEq] at ha ⊢
  subst a
  rintro _ rfl
  cases u with
  | ret => contradiction
  | test d | wait d => cases d <;> first | contradiction | rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Arrived.phase
#print axioms Lachesis.FA4SplitContext.W15.Arrived.defined
#print axioms Lachesis.FA4SplitContext.W15.Sampled.defined
