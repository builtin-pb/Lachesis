import Kernels.FA4SplitContext.InputPhaseCredit
import Kernels.FA4SplitContext.MatrixProgressCreditLoader
import Kernels.FA4SplitContext.MatrixProgressRearm
import Kernels.FA4SplitContext.CopyClassInfo

/-! # Only the loader leader returns the correction credit -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {x o j k i n m s d : Nat} {e w z : H.E} {r : Record}
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)

open Matrix.Progress.Credit
variable {b : Nat} {y : Entry Location}

private theorem drain {win : Fin 32} : Clears
    (Loader.drain (S.prog.env t) (shared t.2.1.val) win j n) := by
  have rear := Blank.arrive (t:=t.2.1.val) (pc:=1358) (n:=49152) (j:=8) (by decide)
  unfold Loader.drain Loader.rearm
  split <;> simp [rear]

private theorem resting : Clears (Loader.resting c p f t) := by
  have head := (Clears.append.mp
    (Clears.head (c:=c) (p:=p) (f:=f) (t:=t) (b:=0))).1
  simp [Loader.resting,head,drain]

private theorem before_end :
    ∃ xs j, Clears xs ∧ Loader.active c p f t b =
      xs ++ Loader.finish c (S.prog.env t) (Soft.lead f t) t.2.1.val j := by
  simp only [Loader.active,Loader.loadTile,Loader.segment]
  rw [← List.singleton_append]
  simp only [←List.append_assoc]
  refine ⟨_,_,?_,rfl⟩
  simp [Clears.head,Loader.offsets,Clears.change,Clears.copiesClear]

private theorem post (get : (Loader.finish c (S.prog.env t) (Soft.lead f t) t.2.1.val j)[i]?=some y)
    (shape : y.shape m r) (hit : Wanted r) :
    Soft.lead f t=(S.prog.env t).lane ∧ i=5 ∧
    y=Tile.release 1313 (shared t.2.1.val 264 8) := by
  by_cases hi : i≤4
  · interval_cases i <;> simp [Loader.finish,Loader.byWinner] at get <;> subst y
    · exact ((Blank.wait shape).1 hit).elim
    · exact ((Blank.quad shape).1 hit).elim
    · exact ((Blank.arrive (by decide) shape).1 hit).elim
    · exact ((Blank.wait shape).1 hit).elim
    · exact ((Blank.meeting shape).1 hit).elim
  obtain ⟨d,rfl⟩ : ∃ d, i=d+5 := ⟨i-5,by omega⟩
  simp only [Loader.finish,Loader.byWinner,List.cons_append,List.getElem?_cons_succ] at get
  split at get
  · rename_i won
    cases d with
    | zero => cases get;exact ⟨won,rfl,rfl⟩
    | succ d =>
      rw [List.singleton_append,List.getElem?_cons_succ] at get
      exact ((drain _ (List.mem_of_getElem? get) shape).1 hit).elim
  rw [List.nil_append] at get
  exact ((drain _ (List.mem_of_getElem? get) shape).1 hit).elim

private theorem locate {xs} {s : State}
    {P : Combine.Path H t (Loader.active c p f t b) s n}
    (ok : Combine.Checked P (Loader.active c p f t b).length)
    (clear : Clears xs) (split : Loader.active c p f t b =
      xs ++ Loader.finish c (S.prog.env t) (Soft.lead f t) t.2.1.val j)
    (h : Arrived H t i 264 e) :
    Soft.lead f t=(S.prog.env t).lane ∧ Combine.Point P i (xs.length+5) ∧
      ∃ v, Soft.Link.Stage H t i 0 (shared t.2.1.val 264 8) (Soft.Link.update v) e := by
  obtain ⟨n',tx,v,st⟩ := h
  obtain ⟨r,hr,hit⟩ := W15.Check.occurs st.event
  have want : Wanted r := ⟨_,_,_,_,_,by decide,by decide,hit⟩
  obtain ⟨k,y,pt,get,shape⟩ := Combine.at_point P (ok.seen st.event) hr (by rintro rfl;simp at hit)
  rw [split] at get
  by_cases lt : k<xs.length
  · rw [List.getElem?_append_left lt] at get
    exact ((clear _ (List.mem_of_getElem? get) shape).1 want).elim
  rw [List.getElem?_append_right (by omega)] at get
  obtain ⟨won,eq,rfl⟩ := post get shape want
  obtain ⟨v',rfl⟩ := shape
  have near := st.single
  simp [hr] at near
  rcases near with ⟨⟨rfl,rfl⟩,rfl⟩
  rw [show k=xs.length+5 by omega] at pt
  exact ⟨won,pt,_,st⟩

include F D G R
private theorem from_loader (h : Low.Sender H x 264 e) :
    ∃ v : S.Thread, Loader.Editor S f x v ∧ v.2.1.val < c.tickets c.batch ∧
      ∃ i, Arrived H v i 264 e := by
  obtain ⟨v,i,hv,rfl,arr,role⟩ := origins F (by decide) (by decide) h
  have hw := (role.resolve_left (by rintro ⟨eq,_⟩;cases eq)).2
  have live : v.2.1.val < c.tickets c.batch := by
    by_contra! high
    exact no_credit (Matrix.Progress.Rest.path F D hv hw high) resting (by decide) (by decide) arr
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
  obtain ⟨z,P,ok⟩ := Loader.live_path F D G R hv hw hb lo hi
  obtain ⟨_,_,clear,split⟩ := before_end (c:=c) (p:=p) (f:=f) (t:=v) (b:=b)
  have won := (locate ok clear split arr).1
  rw [Soft.lead,hw] at won
  exact ⟨v,⟨hv,rfl,hw,won⟩,live,i,arr⟩

theorem loader (send : Low.Sender H x 264 e) : Valid H e := by
  obtain ⟨v,win,live,i,h⟩ := from_loader F D G R send
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
  obtain ⟨z,P,ok⟩ := Loader.live_path F D G R win.1 win.2.2.1 hb lo hi
  obtain ⟨_,_,clear,split⟩ := before_end (c:=c) (p:=p) (f:=f) (t:=v) (b:=b)
  obtain ⟨_,pt,_,st⟩ := locate ok clear split h
  have only {w} (arr : Low.Sender H x 264 w) : e=w := by
    obtain ⟨u,other,_,j,k⟩ := from_loader F D G R arr
    obtain rfl := win.unique other
    obtain ⟨_,pos,_,st'⟩ := locate ok clear split k
    obtain rfl := Combine.Point.same_index pt pos
    exact st.same st'
  refine once F D G R (by unfold Low.slot;decide) send ?_ ?_
  · intro w post
    obtain rfl := only post
    rw [wv,rv,acc?,st.event]
    rfl
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  exact (only (traffic_iff.mp ha)).symm.trans (only (traffic_iff.mp hb))

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.loader
