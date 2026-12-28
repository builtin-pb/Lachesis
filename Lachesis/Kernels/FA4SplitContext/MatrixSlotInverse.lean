import Kernels.FA4SplitContext.MatrixSlotsVisit
import Kernels.FA4SplitContext.MatrixLeader
import Kernels.FA4SplitContext.CorrOverlayPost

/-! # Inverting the position of any matrix issue -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

open Corr.Fix.Overlay
namespace Leader
variable {y : Entry Location} {m : Nat} {r : Record}

private theorem tail (e : Env Reg Location) (x b : Nat) :
    ∀ y ∈ pickup x b 0 ++ close e x, Site e (0:Fin 32) x true y ∧ Site e 1 x true y := by
  simp [pickup,close]

theorem inverse (L : Leader H B t) (get : (working c p f t B.b)[i]?=some y)
    (fire : Index.Fires y) :
    ∃ j, i=base c p t B.b+j ∧ Index.Chosen (iterations c t.2.1.val B.b) j := by
  have quiet : ∀ b, Site (S.prog.env t) 0 t.2.1.val b y →
      Site (S.prog.env t) 1 t.2.1.val b y → False := by
    obtain ⟨m,r,shape,nonempty,_⟩ := fire
    intro b h k
    exact (by decide : (0:Fin 32)≠1) ((h shape nonempty).1.trans (k shape nonempty).1.symm)
  have win := L.won
  unfold Soft.lead at win
  rw [working,win,List.append_assoc,List.append_assoc] at get
  rcases lt_or_ge i (base c p t B.b) with early|ge
  · rw [List.getElem?_append_left early] at get
    have found := List.mem_of_getElem? get
    exact (quiet false (opening_site _ found) (opening_site _ found)).elim
  rw [List.getElem?_append_right ge] at get
  let xs := visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0 (iterations c t.2.1.val B.b)
  change (xs ++ (pickup t.2.1.val c.batch 0 ++ close (S.prog.env t) t.2.1.val))[i-base c p t B.b]? = some y at get
  rcases lt_or_ge (i-base c p t B.b) xs.length with before|late
  · rw [List.getElem?_append_left before] at get
    refine ⟨i-base c p t B.b,by omega,?_⟩
    simpa only [Nat.zero_add] using Index.all_slots get fire
  rw [List.getElem?_append_right late] at get
  have both := tail _ _ _ _ (List.mem_of_getElem? get)
  exact (quiet true both.1 both.2).elim

private theorem declared (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (ht : t.1.val=1) (hw : t.2.2.val/32=12) {e : H.E} {ins}
    (ev : H.X.ev e=.own t (t,i) 0 ins)
    (hr : (H.runs t)[i]?=some r) (ne : r.unit ≠ []) :
    Corr.Fix.Overlay.elect f t=(S.prog.env t).lane := by
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner] at ticket
  obtain ⟨_,steps⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (issued_live H ht hw B.hb ticket.1 ticket.2.1) steps
  have ok := exact_live F D G R ht hw (handles F _) B.hb ticket.1 ticket.2.1 P
  obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.checked.seen ev) hr (fun h => ne (by rw [h]))
  exact winner get shape ne

theorem locate (L : Leader H B t) (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    {s : S.Thread} (hs : s.1.val=1) (cta : s.2.1.val=t.2.1.val) (hw : s.2.2.val/32=12)
    {e w : H.E} {a pair ws op} (ev : H.X.ev e=.own s (s,i) 0 (.issue (.mma a pair ws)))
    (unit : H.X.ev w=.unit e op) :
    s=t ∧ ∃ j, i=L.pos j ∧ Index.Chosen (iterations c t.2.1.val B.b) j := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,_,_,r,_,_,hr,hu,link,_⟩ := Prog.unit_name hn unit
  obtain ⟨_,_,eq,issuer,at_⟩ := Prog.own_name hn ev
  cases eq
  cases link.symm.trans issuer
  have ne : r.unit≠[] := by intro h; simp [h] at hu
  have win := declared F D G R (owner.trans cta.symm) hs hw ev hr ne
  obtain rfl := elected hs L.lane.1 cta hw L.lane.2.2 win L.won
  obtain ⟨j,y,get,eq⟩ := L.along.cover hr (fun h => ne (by rw [h]))
  obtain ⟨_,hj,shape,_⟩ := L.along.visit get
  rw [eq] at hj
  cases Option.some.inj (hj.symm.trans hr)
  rw [ownAt,hr,Option.bind_some] at at_
  obtain ⟨st,mem,item⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨j,rfl,slot⟩ := L.inverse get ⟨_,_,shape,ne,a,pair,ws,
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? mem,List.mem_of_getElem? item⟩⟩
  exact ⟨rfl,j,eq.symm,slot⟩

end Leader
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Leader.locate
