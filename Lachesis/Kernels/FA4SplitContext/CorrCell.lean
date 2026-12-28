import Kernels.FA4SplitContext.CorrVisible
import Kernels.FA4SplitContext.CombineForecast

/-! # A shared component chooses one correction thread
The same byte can hold an input tile earlier. This inverse applies
to the new stores only. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w e : H.E} {l : Loc}
  {B : Block c} {A : Nat → Nat → Factors} {F : Nat → Final} {z : Nat → Packed}
  {q k i j d s v i' j' d' s' : Nat} {fp : List Location}

theorem cell_unique (wt : t.2.2.val/128=2) (wu : u.2.2.val/128=2)
    (hs : s<2) (hj : j<16) (hd : d<2) (hi : i<4)
    (hs' : s'<2) (hj' : j'<16) (hd' : d'<2) (hi' : i'<4)
    (hit : (some 1,l) ∈ atCell t s j d i) (hit' : (some 1,l) ∈ atCell u s' j' d' i') :
    t.2.1.val=u.2.1.val ∧ t.2.2.val=u.2.2.val ∧ s=s' ∧ j=j' ∧ d=d' ∧ i=i' := by
  obtain ⟨a,ha,ea⟩ := W15.shared_byte hit
  obtain ⟨b,hb,eb⟩ := W15.shared_byte hit'
  have same := ea.symm.trans eb
  simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq,true_and,and_true] at same
  obtain ⟨cta,off⟩ := same
  have align := (pad_bound hs (show t.2.2.val%128<128 by omega) (v:=2*j+d) (by omega)).1
  have align' := (pad_bound hs' (show u.2.2.val%128<128 by omega) (v:=2*j'+d') (by omega)).1
  have eq : pad s (t.2.2.val%128) (2*j+d) = pad s' (u.2.2.val%128) (2*j'+d') := by omega
  obtain ⟨stage,row,col⟩ := pad_inj (by omega) (by omega) (by omega) (by omega) eq
  exact ⟨cta,by omega,stage,by omega,by omega,by omega⟩

theorem cell_place (warp : t.2.2.val/128 = 2)
    {st : State} {n : Nat} {P : Combine.Path H t (B.trace p f t A F z) st n}
    (ok : Combine.Checked P (B.trace p f t A F z).length)
    {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (ev : H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩))
    (hit : H.X.In w (some 1,l)) :
    ∃ s<2, ∃ g<16, ∃ d<2, ∃ i<4, ∃ j x, (B.ending p f t F z)[j]? = some x ∧
      x.pc = writePC s g d ∧ name w = .own t q 0 i ∧
      Combine.Point P q ((B.earlyActions p f t A).length+j) ∧
      (some 1,l) ∈ atCell t s g d i ∧ k=0 ∧ fp=atCell t s g d i := by
  obtain ⟨_,i,eq,named,at_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨r,hr,idx⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨_,x,pos,hx,shape⟩ := Combine.at_point P (ok.seen ev) hr (by rintro rfl; simp at idx)
  have wr : ¬StoreFree x := by
    obtain ⟨row,hs,hi⟩ := Option.bind_eq_some_iff.mp idx
    intro free
    exact free shape _ _ (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hi⟩)
  obtain ⟨site,j,rfl,mem⟩ := Block.store_position warp hx wr
  obtain ⟨rfl,pad|⟨b,off,n,target,rfl⟩⟩ := site.effect shape idx
  · obtain ⟨s,hs,g,hg,d,hd,hi,rfl,_,pc⟩ := pad
    rw [In,W15.shared_fp ev] at hit
    exact ⟨s,hs,g,hg,d,hd,i,hi,j,x,mem,pc,named,pos,hit,rfl,rfl⟩
  rw [In,fp_own ev,Ev.fp,H.heap_names (i:=1) (by simp [H.launches])
    (fun _ => bytesAt.heap (H.bytes b (target.room H.contract)))] at hit
  simp at hit

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.cell_place
