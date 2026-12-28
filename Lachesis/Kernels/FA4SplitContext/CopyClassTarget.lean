import Kernels.FA4SplitContext.CopyClassWriter

/-! # Destination and optional padding within one copy
The same position in the script fixes both footprints even when different
histories supply different values to the read. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
open Strip (indirectRec direct indirect zeroed)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i j k o idx amt pc n col row h off sig b : Nat} {x : Buffer}
  {z e : H.E} {r : Record} {fp dst fill : List Location} {op : Op H.E .unit}

def Target (R : Runner H B t) (j idx : Nat) (dst fill : List Location) :=
  ∀ ⦃i z r⦄, R.Point i j → H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) →
    (H.runs t)[i]?=some r →
    (∃ s m a v w, r=tileRec s dst m fill a v w ∧ idx=2) ∨
    (∃ addr slot s m a v y w, r=indirectRec addr slot s dst m fill a v y w ∧ idx=3)

theorem straight_target (R : Runner H B t)
    (hit : (body c p f t B)[j]?=some (direct pc c p.ℓ t.2.1.val x n col row h off sig)) :
    R.Target j 2 (Strip.written t.2.1.val x n row off) (zeroed t.2.1.val x n row off) := by
  intro i z r pt _ hr
  obtain ⟨v,w,rfl⟩ := pt.shape (R.get hit) hr
  exact .inl ⟨_,_,_,v,w,rfl,rfl⟩

theorem mapped_target (R : Runner H B t) (U : H.Units)
    (lower : 1191 ≤ pc) (upper : pc<1303)
    (hit : (body c p f t B)[j]?=some (indirect pc c p.ℓ f.ℓ t.2.1.val
      (c.k (B.b+1)) col row h off sig)) :
    R.Target j 3 (Strip.written t.2.1.val .v (c.k (B.b+1)) row off)
      (zeroed t.2.1.val .v (c.k (B.b+1)) row off) := by
  intro i z r pt ev hr
  obtain ⟨_,_,_,_,_,rfl⟩ := indirect_record R.lane U R.ok pt (R.get hit) lower upper hr ev
  exact .inr ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩

set_option maxHeartbeats 1600000 in
theorem Target.tag (T : R.Target j idx dst fill) (pt : R.Point i j)
    (issue : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb)) (unit : H.X.ev e=.unit z ⟨fp,op⟩)
    (kind : (∃ d, op=.copy d) ∨ op=.write .weak 0)
    {name : H.E → Name S.Thread Location}
    (hn : ∀ a, S.prog.evAt H.runs (name a) = some ((H.X.ev a).mapE name)) :
    (fp=dst ∧ name e=.unit t i 0 (idx-1)) ∨ (fp=fill ∧ name e=.unit t i 0 (idx+1)) := by
  obtain ⟨_,p,eq,named,_⟩ := Prog.own_name hn issue
  cases eq
  obtain ⟨_,_,d,l,r',g,tag,get,hg,link,same⟩ := Prog.unit_name hn unit
  cases named.symm.trans link
  rcases T pt issue get with ⟨_,_,_,_,_,rfl,rfl⟩|⟨_,_,_,_,_,_,_,_,rfl,rfl⟩
  all_goals
    cases p
    swap
    · simp [tileRec,indirectRec] at hg
    have at_ : l<5 := by
      simp only [tileRec,indirectRec,List.getElem?_cons_zero,Option.bind_some] at hg
      have := (List.getElem?_eq_some_iff.mp hg).1
      split at this <;> simp at this <;> omega
    interval_cases l
    all_goals
      simp only [tileRec,indirectRec,List.getElem?_cons_zero,Option.bind_some,
        List.cons_append,List.nil_append,List.getElem?_cons_succ] at hg
      try split at hg
      all_goals simp at hg
      all_goals subst g
      all_goals rcases kind with ⟨_,rfl⟩|rfl
      all_goals simp only [Access.signal,Op.mapR,Access.mk.injEq] at same
      all_goals first
        | exact .inl ⟨same.1,tag⟩
        | exact .inr ⟨same.1,tag⟩
        | cases same.2

end Lachesis.FA4SplitContext.Tile.Loader.Runner
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Target.tag
