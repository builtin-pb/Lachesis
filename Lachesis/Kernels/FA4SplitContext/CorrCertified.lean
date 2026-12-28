import Kernels.FA4SplitContext.CorrTape
import Kernels.FA4SplitContext.CorrReplay
import Kernels.FA4SplitContext.CombineRun

/-! # Lane scripts valid up to the last visible record
A visible exit permits use of the complete script. For the unused-slot
property we need the same decoding even on a shorter prefix. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Exec Prepare
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat} {es : List (Entry Location)}

def FitsRun (H : History c S p f a) (t : S.Thread) (es : List (Entry Location)) (n : Nat) :=
  ∃ st, ∃ P : Combine.Path H t es st n, Combine.Checked P es.length

structure Certified (H : History c S p f a) : Prop where
  idle : ∀ {t : S.Thread}, t.1.val = 1 → t.2.2.val/128 = 2 →
    c.tickets c.batch ≤ t.2.1.val → FitsRun H t (standby c p f t) 172
  active : ∀ {t : S.Thread}, t.1.val = 1 → t.2.2.val/128 = 2 →
    ∀ B : Block c, c.owner B.b (256*B.m) B.h B.s = t.2.1.val →
    FitsRun H t (Block.itinerary H B t) B.fuel

theorem FitsRun.complete (yes : FitsRun H t es n)
    (exit : ∃ q k e, H.X.ev e = .own t q k .exit) : Nonempty (Along 0 es (H.runs t)) := by
  obtain ⟨_,P,ok⟩ := yes
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨vis,end_⟩ := H.exit_last ev
  exact ok.complete vis (end_ (ok.issued vis).2.1.issues)

theorem Certified.replay (C : Certified H)
    (exits : ∀ t : S.Thread, t.1.val = 1 → t.2.2.val/128 = 2 →
      ∃ q k e, H.X.ev e = .own t q k .exit) : Replayed H where
  idle ht warp stop := (C.idle ht warp stop).complete (exits _ ht warp)
  active {t} ht warp B owner :=
    ⟨Block.factors H B t,Block.finals H B t,Block.packed H B t,
      (C.active ht warp B owner).complete (exits _ ht warp)⟩

theorem FitsRun.weak_store (yes : FitsRun H t es n) {w : H.E} {q k v : Nat} {fp : List Location}
    (ev : H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ (j : Nat) (x : Entry Location) (m : Nat) (r : Dispatch.Record) (i : Nat), es[j]? = some x ∧ x.shape m r ∧
      (r.own[k]?).bind (·[i]?) = some (.acc ⟨fp,.write .weak v⟩) ∧ ¬ StoreFree x := by
  obtain ⟨_,P,ok⟩ := yes
  obtain ⟨_,i,eq,at_⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨x,m,⟨j,hx,_⟩,_,shape⟩ :=
    mark P hr (by rintro rfl; simp at h) (ok.seen ev)
  refine ⟨j,x,m,r,i,hx,shape,h,?_⟩
  obtain ⟨row,hs,hi⟩ := Option.bind_eq_some_iff.mp h
  intro free
  exact free shape _ _ (List.mem_flatten.mpr
    ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hi⟩)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.FitsRun.weak_store
