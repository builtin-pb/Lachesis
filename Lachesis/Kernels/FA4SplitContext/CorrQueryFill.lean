import Kernels.FA4SplitContext.CorrQueryPayload
import Kernels.FA4SplitContext.CorrQueryWord
import Kernels.FA4SplitContext.CorrOverlayComplete

/-! # Every overlapping asynchronous write is one of the six ordered Q fills -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Exec Prepare Tile Loader
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e z : H.E} {k x u b o q : Nat}
  {r : Record} {v : State} {w : Entry Location} {y : Ev Location}
  {P : Combine.Path H t (Loader.active c p f t b) v 89547}
  {act : Access Location H.E .unit}

namespace Query

private theorem never_credit (mk : Marked H t k z y) (unit : H.X.ev e=.unit z act)
    (hr : (H.runs t)[k]?=some r) (pt : Combine.Point P k q)
    (get : (Loader.active c p f t b)[q]?=some w) (op : Opening t.2.1.val u w) : False := by
  obtain ⟨pc,rfl⟩ := op
  obtain ⟨_,rfl⟩ := pt.shape get hr
  obtain ⟨_,bad,_⟩ := mk.in_unit hr unit
  simp at bad

theorem fill (L : Lane H t b) (U : H.Units)
    (ok : Combine.Checked P (Loader.active c p f t b).length)
    (mk : Marked H t k z y) (unit : H.X.ev e=.unit z act)
    (wr : H.X.Writes e) (lo : 3072≤o) (hi : o<134144)
    (hit : H.X.In e (Output.atByte t.2.1.val o)) : QueryFill H t.2.1.val e := by
  obtain ⟨r,hr,_⟩ := mk.need
  obtain ⟨i,j,sites⟩ := positions c p f t b
  have proof : Evidence H t.2.1.val z y := .inr ⟨e,act,o,unit,wr,.inr ⟨lo,hi⟩,hit⟩
  obtain ⟨q,w,pt,get,⟨u,hu,⟨_,op⟩|⟨d,hd,_,load⟩⟩|⟨_,op,_⟩⟩ :=
    exact_position L U ok sites mk proof
  · exact (never_credit mk unit hr pt get op).elim
  · obtain ⟨pc,row,head,rfl⟩ := load
    obtain ⟨v,w,rfl⟩ := pt.shape get hr
    have mem := mk.own hr
    simp only [tileRec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at mem
    subst y
    obtain ⟨kind,where_,a,sig⟩ := payload U hr mk.ev unit wr hu lo hit Within.strip Within.strip
    obtain ⟨C,word,mem⟩ := covers L U ok hu sig
    exact ⟨u,hu,C,word,t,k,0,z,a,w,act.fp,act.op,mk.ev,unit,kind,where_,sig,mem⟩
  exact (never_credit mk unit hr pt get op).elim

end Query

theorem high_fill
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (live : x<c.tickets c.batch)
    (unit : H.X.ev e=.unit z act) (wr : H.X.Writes e) (lo : 3072≤o) (hi : o<134144)
    (hit : H.X.In e (Output.atByte x o)) : QueryFill H x e := by
  obtain ⟨t,k,y,mk,same⟩ := Query.from_unit F unit wr hit (.inr (by omega))
  obtain rfl := same (by omega)
  obtain ⟨b,⟨hb,lower,upper⟩,_⟩ := Call.request_of_ticket live
  obtain ⟨_,P,ok⟩ := live_path F D G R mk.ht mk.warp hb lower upper
  have win := mk.editor F D G R hb lower upper
  exact Query.fill ⟨win,hb,lower,upper,F,D,G,R⟩ U ok mk unit wr lo hi hit

theorem ordered_fills
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (C : Certified H) : PriorFills H := by
  refine prior C (fun _ live _ hu => occupied F D G R live hu) ?_
  intro x live e z act unit wr o lo hi hit
  exact high_fill F D G R U live unit wr lo hi hit

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.ordered_fills
