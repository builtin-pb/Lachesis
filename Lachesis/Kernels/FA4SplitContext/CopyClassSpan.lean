import Kernels.FA4SplitContext.CopyClassTarget
import Kernels.FA4SplitContext.CopyClassAddresses

/-! # Access classification and uniqueness for one loader position -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner
open Front Flow Prepare Exec
open Dispatch (Location)
open Corr.Fix (Block)
open Corr.Fix.Output (atByte)
open Strip (zeroed)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i j k idx n col row h off : Nat} {x : Buffer}
  {e : H.E} {dst fill : List Location}

structure Area (R : Runner H B t) (j off width : Nat) (e : H.E) : Prop where
  proxy : H.X.proxy e=.async
  cta : H.X.ctaOf e=(1,t.2.1.val)
  address : (∃ l, H.X.In e l) → H.X.address e=some 0
  inside : ∀ l, H.X.In e l → ∃ o, l=atByte t.2.1.val o ∧ off≤o ∧ o<off+width
  unique : ∀ {e'}, R.StripWrite j e' → H.X.Overlap e e' → e=e'

private theorem Target.events (T : R.Target j idx dst fill) (a : R.StripWrite j e)
    {name : H.E → Name S.Thread Location}
    (hn : ∀ a, S.prog.evAt H.runs (name a) = some ((H.X.ev a).mapE name)) :
    ∃ i z fp op, R.Point i j ∧ H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) ∧
      H.X.ev e=.unit z ⟨fp,op⟩ ∧ ((∃ d, op=.copy d) ∨ op=.write .weak 0) ∧
      ((fp=dst ∧ name e=.unit t i 0 (idx-1)) ∨ (fp=fill ∧ name e=.unit t i 0 (idx+1))) := by
  obtain ⟨i,z,fp,pt,issue,⟨d,unit⟩|unit⟩ := a
  · exact ⟨i,z,fp,_,pt,issue,unit,.inl ⟨d,rfl⟩,T.tag pt issue unit (.inl ⟨d,rfl⟩) hn⟩
  exact ⟨i,z,fp,_,pt,issue,unit,.inr rfl,T.tag pt issue unit (.inr rfl) hn⟩

theorem Target.area
    (T : R.Target j idx (Strip.written t.2.1.val x n row off) (zeroed t.2.1.val x n row off))
    (box : Strip.Region c x n col row h off) (a : R.StripWrite j e) :
    R.Area j off (128*Strip.rows x) e := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨i,z,fp,op,pt,issue,unit,kind,tag⟩ := T.events a hn
  have part := tag.imp And.left And.left
  obtain ⟨pr,cta,addr,inside⟩ := box.access R.lane.editor.1 issue unit kind part
  refine ⟨pr,cta,addr,inside,?_⟩
  rintro e' a' ⟨l,he,he'⟩
  obtain ⟨i',_,_,_,pt',_,unit',_,tag'⟩ := T.events a' hn
  have part' := tag'.imp And.left And.left
  rw [In,Strip.copy_fp unit part] at he
  rw [In,Strip.copy_fp unit' part'] at he'
  have same := Combine.Point.same_index pt pt'
  subst i'
  rcases tag with ⟨rfl,eq⟩|⟨rfl,eq⟩ <;> rcases tag' with ⟨rfl,eq'⟩|⟨rfl,eq'⟩
  · exact inj (eq.trans eq'.symm)
  · exact (Strip.no_double he he').elim
  · exact (Strip.no_double he' he).elim
  exact inj (eq.trans eq'.symm)

end Lachesis.FA4SplitContext.Tile.Loader.Runner
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Target.area
