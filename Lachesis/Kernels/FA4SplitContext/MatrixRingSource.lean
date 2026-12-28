import Kernels.FA4SplitContext.MatrixRingSlots
import Kernels.FA4SplitContext.MatrixRingPath
import Kernels.FA4SplitContext.CopyClassOrigin

/-! # Exhaustiveness of warp 12's K,V empty releases

Start from a sender of the actual empty word. The thread-region check
puts it in warp 12. Its nonempty unit determines the elected lane. Only
the visit can issue it, even when the complete execution is unknown. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Corr.Fix.Overlay (Site opening_site elected winner)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t l : S.Thread} {B : Block c} {x s k i j : Nat}
  {R : Reader H B t} {e z : H.E} {y : Entry Location}

theorem lane_eq (R : Reader H B t) (ht : l.1.val=1) (hx : l.2.1.val=t.2.1.val)
    (hw : l.2.2.val/32=12) {r : Record} {ins}
    (ev : H.X.ev z=.own l (l,i) 0 ins)
    (hr : (H.runs l)[i]?=some r) (busy : r.unit≠[]) : l=t := by
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [R.owner,← hx] at ticket
  obtain ⟨_,steps⟩ := H.issued.1 l
  obtain ⟨P⟩ := segment (issued_live H ht hw B.hb ticket.1 ticket.2.1) steps
  have ok := exact_live R.frame R.domains R.setup R.receipt ht hw (handles R.frame _)
    B.hb ticket.1 ticket.2.1 P
  obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.checked.seen ev) hr
    (by rintro rfl;exact busy rfl)
  exact elected ht R.lane.1 hx hw R.lane.2.2 (winner get shape busy) R.won

private theorem tail (e : Env Reg Location) (x b : Nat) :
    ∀ y ∈ pickup x b 0 ++ close e x, Site e (0:Fin 32) x true y ∧ Site e 1 x true y := by
  simp [pickup,close]

theorem in_visit (R : Reader H B t) (get : (working c p f t B.b)[j]?=some y)
    {m : Nat} {r : Record} (shape : y.shape m r) (nonempty : r.unit≠[]) :
    ∃ i, j=base c p t B.b+i ∧
      (visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0 (Soft.size B-1))[i]?=some y := by
  have quiet : ∀ b, Site (S.prog.env t) 0 t.2.1.val b y →
      Site (S.prog.env t) 1 t.2.1.val b y → False := by
    intro b h k
    exact (by decide : (0:Fin 32)≠1) ((h shape nonempty).1.trans (k shape nonempty).1.symm)
  have win := R.won
  unfold Soft.lead at win
  rw [working,win,List.append_assoc,List.append_assoc] at get
  rcases lt_or_ge j (base c p t B.b) with early|ge
  · rw [List.getElem?_append_left early] at get
    have found := List.mem_of_getElem? get
    exact (quiet false (opening_site _ found) (opening_site _ found)).elim
  rw [List.getElem?_append_right ge,R.turns] at get
  let xs := visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0 (Soft.size B-1)
  change (xs ++ (pickup t.2.1.val c.batch 0 ++ close (S.prog.env t) t.2.1.val))[j-base c p t B.b]? = some y at get
  rcases lt_or_ge (j-base c p t B.b) xs.length with lt|late
  · rw [List.getElem?_append_left lt] at get
    exact ⟨_,Nat.add_sub_of_le ge |>.symm,get⟩
  rw [List.getElem?_append_right late] at get
  have both := tail _ _ _ _ (List.mem_of_getElem? get)
  exact (quiet true both.1 both.2).elim

theorem sender (R : Reader H B t)
    (post : Low.Sender H t.2.1.val (emptyOff s) e) :
    ∃ k<2*Soft.size B, k%4=s%4 ∧ R.Gave k e := by
  have lo : 64≤emptyOff s := by unfold emptyOff;omega
  have hi : emptyOff s<96 := by unfold emptyOff;omega
  have al : emptyOff s%8=0 := by unfold emptyOff;omega
  rcases Loader.regions R.frame R.domains R.setup R.receipt (by omega) hi al post with
    ⟨bad,_⟩|⟨_,l,i,q,v,ht,hx,hw,sig⟩
  · omega
  obtain rfl := R.lane_eq ht hx hw sig.issuer sig.source (by simp)
  obtain ⟨j,y,pt,get,shape⟩ :=
    Combine.at_point R.path (R.ok.seen sig.issuer) sig.source (by simp)
  obtain ⟨d,rfl,at_⟩ := R.in_visit get shape (by simp)
  obtain ⟨k,hk,slot,rfl⟩ := Index.return_slot at_ (s:=s) ⟨_,v,shape⟩
  have bound : k<2*Soft.size B := by have := R.length;omega
  obtain ⟨pc,act⟩ := (R.exchange bound).2
  obtain ⟨done,rfl⟩ := R.reached pt act sig.source trivial
  have eq : emptyOff k=emptyOff s := by rw [emptyOff,emptyOff,slot]
  refine ⟨k,bound,slot,done,v,q,?_⟩
  rw [eq]
  exact sig

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.sender
