import Kernels.FA4SplitContext.CorrChainAligned
import Kernels.FA4SplitContext.CorrChainSweep

/-! # Every conflicting pair above the probabilities
Different updates on one rectangle and different transfers of one lane
use the pipeline order. The two directions between warps use the score
and probability handoffs. Inside a single MMA only the accumulator read
overlaps the destination. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i j x u row col : Nat} {e r z w : H.E}
  {o v : Access Location H.E .unit} {y y' : Ev Location}

private theorem Update.pair (A : Update H x u e) (B : Update H x u r)
    (writes : H.X.Writes e)
    (diff : H.X.SameUnit e r → (H.X.operand? r).any (· != .acc)) :
    H.X.BaseCause e r ∨ H.X.BaseCause r e := by
  obtain ⟨s,i,P,⟨hs,hx,hw⟩,won,first,single,pa,left,ka,_⟩ := A
  obtain ⟨t,j,Q,⟨ht,hy,hv⟩,win,second,_,pb,right,kb,_⟩ := B
  have same := Overlay.elected hs ht (hx.trans hy.symm) hw hv won win
  subst s
  exact aligned first second single pa pb left right ka kb writes diff

private theorem store_single {B : Block c} {st n m}
    {P : Combine.Path H t (Block.itinerary H B t) st n}
    (at_ : Block.UnitAt P i y o) (unit : H.X.ev e=.unit z o) (writes : H.X.Writes e)
    (hr : (H.runs t)[i]?=some m) :
    ((H.runs t)[i]?).bind (·.own[0]?) = some [y] ∧ y=.issue .tcSt := by
  cases at_ with
  | load _ _ _ _ _ _ | final _ _ _ _ =>
    simp [Writes,acc?,unit,Op.writes] at writes
  | @store j u d hj hu hd run pos =>
    obtain ⟨zs,prods,shape⟩ := pos.shape
      (Block.slice_get H B t hj hu (g:=d/16) (by omega) run).2 hr
    obtain ⟨_,_,rfl,_⟩ := write_cell_shape shape
      (by rw [unpack_length prods];simp [rowCells])
    rw [hr]
    exact ⟨rfl,rfl⟩

private theorem Row.pair (C : Certified H) (U : H.Units)
    (A : Row H x row e) (B : Row H x row r)
    (writes : H.X.Writes e)
    (diff : H.X.SameUnit e r → (H.X.operand? r).any (· != .acc)) :
    H.X.BaseCause e r ∨ H.X.BaseCause r e := by
  obtain ⟨s,i,d,b,y,hs,hx,hw,hr,issue,left⟩ := A
  obtain ⟨t,j,q,v,h,ht,hy,hv,hr',issued,right⟩ := B
  have same := Combine.same_thread (hs.trans ht.symm) (hx.trans hy.symm) (by omega)
  subst s
  obtain ⟨B,_,_,P,ok,pa⟩ := C.locate U ht hv issue left
  obtain ⟨_,_,_,_,raw,noisy,given⟩ := H.issuer right
  cases given.symm.trans issued
  have pb := Block.locate U hv ok issued right raw noisy
  rcases lt_trichotomy i j with lt|eq|gt
  · exact .inl (pa.pipeline pb issue issued left right lt (.inl writes)).reach
  · subst j
    obtain ⟨one,kind⟩ := store_single pa left writes raw
    have key := single_issue one issue issued
    subst q
    have bad := diff ⟨d,by rw [issueOf,left],by rw [issueOf,right]⟩
    rw [kind] at issue
    have this : h=.issue .tcSt := by cases issue.symm.trans issued; rfl
    subst h
    cases pb
    simp [Exec.operand?,acc?,right,Op.operand?] at bad
  exact .inr (pb.pipeline pa issued issue right left gt (.inr writes)).reach

theorem separate (C : Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H) (hcol : 128≤col)
    (ev1 : H.X.ev e=.unit z o) (ev2 : H.X.ev r=.unit w v)
    (hit1 : H.X.In e (some 1,.cell x row col)) (hit2 : H.X.In r (some 1,.cell x row col))
    (writes : H.X.Writes e) :
    H.X.Cause e r ∨ H.X.Cause r e ∨
    (H.X.SameUnit e r ∧ ¬(H.X.operand? r).any (· != .acc)) := by
  by_cases diff : H.X.SameUnit e r → (H.X.operand? r).any (· != .acc)
  case neg =>
    have same : H.X.SameUnit e r := by
      by_contra no
      exact diff (fun h => (no h).elim)
    exact .inr (.inr ⟨same,fun yes => diff (fun _ => yes)⟩)
  have ne : e≠r := by
    rintro rfl
    have bad := diff ⟨z,by rw [issueOf,ev1],by rw [issueOf,ev1]⟩
    obtain ⟨_,op⟩ := o
    cases op <;> simp [Exec.operand?,acc?,ev1,Op.operand?,Writes,Op.writes] at bad writes
  obtain ⟨a,left⟩ := identify C F D G R U K hcol ev1 hit1
  obtain ⟨b,right⟩ := identify C F D G R U K hcol ev2 hit2
  have order : H.X.BaseCause e r ∨ H.X.BaseCause r e := by
    rcases left with mat|⟨lane,window⟩ <;> rcases right with prod|⟨other,stage⟩
    · exact mat.pair prod writes diff
    · exact mat.compare stage
    · exact (prod.compare window).symm
    exact Row.pair C U lane other writes diff
  rcases order with before|after
  · exact .inl (a.cause b before ne)
  exact .inr (.inl (b.cause a after ne.symm))

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.separate
