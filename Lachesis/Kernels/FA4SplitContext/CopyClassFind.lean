import Kernels.FA4SplitContext.CopyClassSlots

/-! # A visible transfer comes from the selected lane at a valid index
The result holds at the last visible instruction as well as in a full run. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t s : S.Thread} {B : Block c} {e z : H.E}
  {i j k : Nat} {y : Ev Location} {r : Record} {w : Entry Location}

theorem Bank.Wanted.noisy (need : Wanted r) : r ≠ ⟨[],[]⟩ := by
  rintro rfl
  simp [Wanted] at need

theorem Bank.Payment.visible (pay : Payment H s i (fullOff k) e) :
    ∃ z y r, H.X.ev z=.own s (s,i) 0 y ∧ (H.runs s)[i]?=some r ∧ Wanted r := by
  rcases pay with ⟨_,_,_,st⟩|⟨q,kind,_,_,_,ev,sig⟩
  · obtain ⟨r,hr,mem⟩ := W15.Check.occurs st.event
    exact ⟨e,_,r,st.event,hr,.inr ⟨_,_,_,_,_,by unfold fullOff;omega,
      by unfold fullOff;omega,mem⟩⟩
  obtain ⟨_,_,r,_,hr,busy,issue⟩ := H.issuer sig
  cases issue.symm.trans ev
  exact ⟨q,_,r,ev,hr,.inl busy⟩

namespace Runner

theorem selected (R : Runner H B t) (hs : s.1.val=1) (same : s.2.1.val=t.2.1.val)
    (warp : s.2.2.val/32=14) (ev : H.X.ev z=.own s (s,i) 0 y)
    (hr : (H.runs s)[i]?=some r) (need : Bank.Wanted r) : s=t := by
  have win : Editor S f s.2.1.val s := by
    by_contra bad
    obtain ⟨_,P,ok⟩ := live_path R.lane.frame R.lane.inputs R.lane.setup R.lane.receipts
      hs warp B.hb (by rw [same];exact R.lane.low) (by rw [same];exact R.lane.high)
    obtain ⟨_,_,_,hit,sh⟩ := Combine.at_point P (ok.seen ev) hr need.noisy
    exact Bank.Clears.excluded hs warp bad _ (List.mem_of_getElem? hit) sh need
  rw [same] at win
  exact win.unique R.lane.editor

private theorem inside {xs ys zs : List (Entry Location)} {m : Nat}
    (head : Bank.Clears xs) (tail : Bank.Clears zs)
    (get : (xs++ys++zs)[j]?=some w) (shape : w.shape m r) (need : Bank.Wanted r) :
    ∃ d, j=xs.length+d ∧ ys[d]?=some w := by
  have bound : j < (xs++ys).length := by
    by_contra! no
    rw [List.getElem?_append_right no] at get
    exact tail _ (List.mem_of_getElem? get) shape need
  rw [List.getElem?_append_left bound] at get
  have lo : xs.length≤j := by
    by_contra! no
    rw [List.getElem?_append_left no] at get
    exact head _ (List.mem_of_getElem? get) shape need
  exact ⟨j-xs.length,(Nat.add_sub_of_le lo).symm,by rwa [← List.getElem?_append_right lo]⟩

theorem find (R : Runner H B t) (ev : H.X.ev z=.own t (t,i) 0 y)
    (hr : (H.runs t)[i]?=some r) (need : Bank.Wanted r) :
    ∃ j, R.Point i j ∧ Bank.Place (Soft.size B) j := by
  obtain ⟨l,w,pt,get,shape⟩ := Combine.at_point R.path (R.ok.seen ev) hr need.noisy
  let front := working c p f t B.b ++ [read 973 (params t 17) c.batch] ++
    offsets c (words c p.ℓ) B.b ++ changed (S.prog.env t) (S.prog.env t).lane
      (workspace c p.ℓ t.2.1.val 0 128) c f.ℓ B.b 4294967295
  have clear : Bank.Clears front := by
    simp [front,Bank.Clears.head,offsets,Bank.Clears.change]
  let back := finish c (S.prog.env t) (S.prog.env t).lane t.2.1.val
    (2+2*(Partial.high c B.b B.s-1-Partial.low c B.b B.s))
  have parts : active c p f t B.b = front ++ body c p f t B ++ back := by
    have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
    dsimp only at ticket
    rw [R.owner] at ticket
    obtain ⟨_,_,pair,head,split⟩ := ticket
    rw [show 256*B.m/256=B.m by omega] at pair
    have win := R.lane.editor
    simp only [active,pair,head,split,loadTile,win.2.2.1,win.2.2.2,segment,
      front,back,body,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [parts] at get
  obtain ⟨m,eq,hit⟩ := inside clear Bank.Clears.tail get shape need
  have len : front.length=base c p f t B.b := by simp [front,base];omega
  rw [len] at eq
  rw [eq] at pt
  refine ⟨m,pt,?_⟩
  have pos := (Soft.extent B H.contract).1
  have ne : B.b≠4294967295 := by have := B.hb;have := H.contract.batch_le;omega
  have slot := Bank.slots ne hit shape need
  unfold Soft.size at pos ⊢
  rwa [show Partial.high c B.b B.s-1-Partial.low c B.b B.s+1 =
      Partial.high c B.b B.s-Partial.low c B.b B.s by omega] at slot

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.find
