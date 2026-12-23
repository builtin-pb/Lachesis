import Proofs.FA4.Matrix.Execution

/-!
# Paths between sites

A reported access can follow any number of ordinary arrival-to-wait links before entering the final issue through an after-fence. The first link of a multiply starts at the asynchronous signal of a commit. A load or store instead begins with its completion wait and before-fence.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (At Label)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p q r s : Point} {e i : E} {m n k a b id : Nat}

def Link (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (p : Point) (u : Thread ℓ) (q : Point) : Prop :=
  ∃ x y j k, At f G t p j x ∧ At f G u q k y ∧ G.BasePath x y ∧
    G.tcgen05 x = false ∧ G.tcgen05 y = false

def Notice (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (p : Point) (u : Thread ℓ) (q : Point) : Prop :=
  ∃ j a y, At f G t p 0 j ∧ G.asyncOp j = some .commit ∧ G.issueOf a = some j ∧ G.obj a ∧
    At f G u q 1 y ∧ G.BasePath a y ∧ G.tcgen05 y = false

def Received (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (e : E) (t : Thread ℓ) (p : Point) : Prop :=
  ∃ y k, At f G t p k y ∧ G.ReportedTo e y ∧ G.OrdinaryOrBefore y

theorem Link.sent (h : Link f G t p u q) : f.reached t p := by
  obtain ⟨_,_,_,_,hx,-⟩ := h
  exact hx.reached

/-- Carry a synchronization link to ordinary events on either side. -/
theorem Link.transfer {p' q' : Point} {x : E} (link : Link f G t p u q)
    (ev : (ℓ.prog d).ExecutesUpTo runs G)
    (hx : At f G t p' 0 e) (hy : At f G u q' 0 x)
    (hp : p' < p) (hq : q < q') (he : G.tcgen05 e = false) (hx' : G.tcgen05 x = false) :
    G.BasePath e x := by
  obtain ⟨_,_,_,_,ha,hb,hp',ha',hb'⟩ := link
  exact (Exec.path_plain (hx.po ev ha hp) (.inl he) ha').trans
    (hp'.trans (Exec.path_plain (hb.po ev hy hq) (.inl hb') hx'))

theorem Notice.sent (h : Notice f G t p u q) : f.reached t p := by
  obtain ⟨_,_,_,hx,-⟩ := h
  exact hx.reached

section Handoff

variable (H : Execution d f G)

include H

theorem Execution.arrive (hx : Label f t p (.arrive b n a)) (hy : Label f u q (.wait b m))
    (hr : f.reached u q) (hc : t.1 = u.1) (hlt : n < m) : Link f G t p u q := by
  obtain ⟨-,x,y,h1,h2,-,ho,hs,ha,hc⟩ :=
    H.flow.hand hy rfl hr hc hx rfl hlt
  have hb := Exec.Obs.path H.admitted ho hs
  exact ⟨x,y,0,1,h1,h2,hb,ha,hc⟩

theorem Execution.bar (hx : Label f t p (.bar id 64 false n a)) (hy : Label f u q (.bar id 64 true m b))
    (hr : f.reached u r) (hp : q < r) (hc : t.1 = u.1) (hle : n ≤ m) : Link f G t p u q := by
  obtain ⟨-,x,y,h1,h2,-,ho,hs,ha,hc⟩ :=
    H.flow.hand hy rfl (prior_reached (H.labels.prior hy.role) hr hp) hc hx rfl (Nat.lt_succ_of_le hle)
  have hb := Exec.Obs.path H.admitted ho hs
  exact ⟨x,y,2,3,h1,h2,hb,ha,hc⟩

theorem Execution.warp (hr : f.reached u p) (hp : marker p.pc = some .sync)
    (hc : t.1 = u.1) (hw : t.2.val/32 = u.2.val/32) : Link f G t p u p := by
  obtain ⟨x,y,ha,hb,hc⟩ := H.sync hr hp hc hw
  exact ⟨x,y,0,1,ha,hb,hc⟩

theorem Execution.notify (hx : Label f t p (.commit b n)) (hy : Label f u q (.wait b m))
    (hr : f.reached u q) (hc : t.1 = u.1) (hlt : n < m) : Notice f G t p u q := by
  obtain ⟨-,x,y,⟨j,hj,hi,hsig,-⟩,hy',-,ho,hs,-,hc⟩ :=
    H.flow.hand hy rfl hr hc hx rfl hlt
  have hb := Exec.Obs.path H.admitted ho hs
  exact ⟨j,x,y,hj,H.commit hx hj,hi,hsig,hy',hb,hc⟩

theorem Notice.report {op : AsyncOp} (h : Notice f G t p u q)
    (hi : G.Issued e i op) (hc : op.committed = true) (he : G.obj e = false)
    (ha : At f G t r 0 i) (hlt : r < p) : Received f G e u q := by
  obtain ⟨j,x,y,hj,hcmt,hix,-,hy,hb,hf⟩ := h
  have hp := ha.po H.events.upTo hj hlt
  exact ⟨y,1,hy,⟨x,hi.reported he hc hp hcmt hix,hb⟩,.inl hf⟩

theorem Received.forward (h : Received f G e t r) (hl : Link f G t p u q) (hlt : r < p) :
    Received f G e u q := by
  obtain ⟨v,k,hv,hr,hv'⟩ := h
  obtain ⟨x,y,j,m,hx,hy,hb,hx',hy'⟩ := hl
  exact ⟨y,m,hy,hr.trans ((Exec.path_plain (hv.po H.events.upTo hx hlt) hv' hx').trans hb),.inl hy'⟩

theorem Received.after (h : Received f G e t p) (hi : At f G t r 0 i)
    (hp : f.Prior d t q) (hm : marker q.pc = some .after) (hq : p < q) (hr : q < r)
    (ht : G.tcgen05 i = true) : G.ReportedTo e i := by
  obtain ⟨x,k,hx,hb,hx'⟩ := h
  obtain ⟨v,n,hv,hf⟩ := H.fence (.inl ⟨rfl,rfl⟩) (prior_reached hp hi.reached hr) hm
  exact hb.trans (Exec.path_after hf (hx.po H.events.upTo hv hq) (hv.po H.events.upTo hi hr) ht hx'.not_allocator)

theorem move_report {w : Bool} (hi : G.Issued e i (if w then .tcSt else .tcLd)) (he : G.obj e = false)
    (ha : At f G t p 0 i) (hr : f.reached t s)
    (hq : f.Prior d t q) (hm : marker q.pc = some (.wait w))
    (hf : f.Prior d t r) (hb : marker r.pc = some .before)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) : Received f G e t r := by
  have h := prior_reached hf hr hrs
  obtain ⟨v,n,hv,hff⟩ := H.fence (.inr ⟨rfl,rfl⟩) h hb
  obtain ⟨x,k,hx,hw⟩ := H.tcWait (prior_reached hq h hqr) hm
  exact ⟨v,0,hv,hi.wait_before he hw hff (ha.po H.events.upTo hx hpq) (hx.po H.events.upTo hv hqr),
    .inr ⟨_,_,_,hff⟩⟩

end Handoff

end Lachesis.FA4.Matrix
