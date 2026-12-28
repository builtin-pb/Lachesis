import Kernels.FA4SplitContext.CopyPhases

/-! # The complete loader script, with a CTA-wide offer table -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Matrix
open W15 (Script Role Table OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {b : Nat} {z : State}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
  (ht : t.1.val = 1)

def plan (c : FA4SplitContext.Call) (x b : Nat) :=
  agenda c x b (midOffers (iterations c x b) ++ tailOffers)

def total (c : FA4SplitContext.Call) (x b : Nat) :=
  startAt b + (midOffers (iterations c x b)).length + tailOffers.length

include F D G R ht
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem active_plan (hb : b < c.batch) (hi : t.2.1.val < c.tickets (b+1)) :
    Script H t (plan c t.2.1.val b) (total c t.2.1.val b) 0 (active c p f t b) := by
  let x := t.2.1.val
  let r := x - c.tickets b
  let z := r / c.pairs b
  let w := c.width b (c.count b)
  let lo := z%c.count b*w
  let top := min (lo+w) (c.n b)
  let leader := Fin.ofNat 32 (f.ℓ.leader x (t.2.2.val/32) full)
  have maps := edits_plan_all (ls:=workspace c p.ℓ x 0 128) (winner:=leader) (c:=c)
    (k:=f.ℓ) (b:=b) (t:=t) (H:=H)
  have actions := body_plan (H:=H) (t:=t) (winner:=leader) (x:=x)
    (hi:=top) (lo:=lo) (h:=z / c.count b) (pair:=r%c.pairs b) (prev:=4294967295)
    (b:=b) (c:=c) (k:=p.ℓ) (fk:=f.ℓ)
  have visits : top-1-lo = iterations c x b := by
    change top-1-lo = top-lo-1
    omega
  rw [visits] at actions
  have mid := (offset_plan F D R ht hb).append (maps.append actions)
  have left := (begin_plan (b:=b) (u:=midOffers (iterations c x b)) (v:=tailOffers) F D ht).append
    (middle (u:=midOffers (iterations c x b)) mid)
  have right := tail_plan (u:=midOffers (iterations c x b)) (b:=b) (winner:=leader)
    (j:=2+2*(top-1-lo)) F D G ht (hi.trans_le (c.tickets_mono hb))
  have ne : b ≠ 4294967295 := by have := H.contract.batch_le; omega
  simpa only [active,loadTile,segment,changed,if_neg ne,leader,top,lo,w,z,r,x,plan,total,
    List.append_assoc,List.cons_append] using left.append right

theorem checked (warp : t.2.2.val/32=14)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    (P : Combine.Path H t (active c p f t b) z 89547)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  refine W15.complete F P ht received (active_plan F D G R ht hb hi) ?_ vis
  intro u hu ux uw
  obtain ⟨z,run⟩ := H.issued.1 u
  have sim := active_loader H hu (uw.trans warp) hb (by omega) (by omega)
  have scripts := active_plan F D G R hu hb (by omega)
  rw [ux] at scripts
  have ok := received (c:=c) (p:=p) (f:=f) (t:=u) (b:=b)
  rw [ux] at ok
  exact ⟨_,_,_,_,⟨[],List.append_nil _⟩,ok,scripts,Prepare.segment sim run⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.checked
