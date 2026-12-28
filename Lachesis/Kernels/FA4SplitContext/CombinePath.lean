import Kernels.FA4SplitContext.CScanPerm
import Kernels.FA4SplitContext.CombineLive
import Kernels.FA4SplitContext.PrepareChosen

/-! # A complete simulation of a combine thread

The trace includes the stream-start wait. The extra CTAs issued for
padding have no asynchronous operations. For either path, exposing a
bad reply includes its own instruction in the shape guarantee.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {b j n : Nat} {z : State} {R : Replies}
  {es : List (Entry (Option Nat × Loc))} {x : Entry (Option Nat × Loc)}
  {r : StepOut (Option Nat × Loc)}

noncomputable def trace (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) (R : Replies) :=
  CScan.front t c p a b ++ R.suffix c p.ℓ t b (c.count b) (8*(t.2.1.val-2*c.q b))

abbrev Path (H : History c S p f a) (t : S.Thread) (es : List (Entry (Option Nat × Loc)))
    (z : State) (n : Nat) :=
  Segment (S.prog.env t) (S.prog.env t).start es (H.runs t) z n

theorem live (H : History c S p f a) (ht : t.1.val = 2) (hb : b < c.batch)
    (lo : 2*c.q b ≤ t.2.1.val) (hi : t.2.1.val < 2*c.q (b+1)) (R : Replies) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 790
      (S.prog.env t).start (trace t c p a b R) := by
  obtain ⟨lo',hi'⟩ := H.contract.count_bounds b
  exact CScan.live (n:=668) H ht hb lo hi
    (H.combine_suffix ht hb lo' hi' (block_span H.contract hb lo hi).2.2.1 R)

theorem path (H : History c S p f a) (ht : t.1.val = 2) (hb : b < c.batch)
    (lo : 2*c.q b ≤ t.2.1.val) (hi : t.2.1.val < 2*c.q (b+1)) (R : Replies) :
    ∃ z, Nonempty (Path H t (trace t c p a b R) z 790) := by
  obtain ⟨z,iss⟩ := H.issued.1 t
  exact ⟨z,segment (live H ht hb lo hi R) iss⟩

theorem idle (H : History c S p f a) (ht : t.1.val = 2) (ended : 2*c.queries ≤ t.2.1.val) :
    ∃ z, Nonempty (Path H t (CScan.back t c p a) z 86) := by
  obtain ⟨z,iss⟩ := H.issued.1 t
  exact ⟨z,segment (CScan.idle H ht ended) iss⟩

theorem permitted (H : History c S p f a) (ht : t.1.val = 2) (hb : b < c.batch)
    (lo : 2*c.q b ≤ t.2.1.val) (hi : t.2.1.val < 2*c.q (b+1)) (R : Replies) :
    ∀ x ∈ trace t c p a b R, Permitted (fun xs _ => FromPiece c p.ℓ xs) x :=
  List.forall_mem_append.mpr ⟨CScan.front_perm,H.live_copies ht hb lo hi R⟩

theorem shape_at (P : Path H t es z n) (le : j ≤ P.pre.length)
    (hit : (H.runs t)[j]? = some r) (event : r ≠ ⟨[],[]⟩) :
    ∃ i : Nat, ∃ x : Entry (Option Nat × Loc), es[i]? = some x ∧ x.shape (meetings (es.take i)) r := by
  rcases le.eq_or_lt with rfl|lt
  · have post : P.post ≠ [] := by
      intro eq
      simp [P.steps_eq,eq] at hit
    obtain ⟨x,q,hx,hq,shape,bad⟩ := P.cut post
    cases Option.some.inj (hq.symm.trans hit)
    refine ⟨_,_,hx,?_⟩
    simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length]
    simpa only [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] using shape
  have pre : P.pre[j]? = some r := by rwa [P.steps_eq,List.getElem?_append_left lt] at hit
  obtain ⟨i,x,hx,rfl⟩ := P.along.cover pre event
  obtain ⟨q,hq,_,shape,_⟩ := action P hx
  cases Option.some.inj (hq.symm.trans hit)
  have small := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨i,x,?_,?_⟩
  · rwa [P.script_eq,List.getElem?_append_left small]
  rwa [P.script_eq,List.take_append_of_le_length small.le]

theorem unit_at {Q : List (Option Nat × Loc) → List (Option Nat × Loc) → Prop}
    (P : Path H t es z n) (le : j ≤ P.pre.length)
    (perm : ∀ x ∈ es, Permitted Q x)
    (hit : (H.runs t)[j]? = some r) (unit : r.unit ≠ []) :
    ∃ src dst v, r = copiedBytes src dst v ∧ Q src dst := by
  obtain ⟨_,x,hx,shape⟩ := shape_at P le hit (by rintro rfl; exact unit rfl)
  exact perm x (List.mem_of_getElem? hx) shape unit

#print axioms Lachesis.FA4SplitContext.Combine.live
#print axioms Lachesis.FA4SplitContext.Combine.permitted
end Lachesis.FA4SplitContext.Combine
