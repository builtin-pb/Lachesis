import Proofs.FA4Clc.Matrix.Execution

/-!
# Connecting instructions through completed phases

A multiply starts its path at the signal from a commit. A lane
transfer starts at its own completion wait and before-fence. Both
can cross further handoffs before entering another matrix issue.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (Link Notice Received)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p q r s : Point} {e i : E} {m n k a b id count : Nat}

theorem Site.home {a : FA4.Site} (h : Site w f t p a) : t.1 = w.home := by
  cases h <;> assumption

namespace Execution

variable (H : Execution w f tape G)
include H

theorem arrive (hx : Site w f t p (.arrive b n a)) (hy : Site w f u q (.wait b m))
    (hr : f.reached u q) (hlt : n < m) : Link f G t p u q := by
  obtain ⟨-,x,y,h1,h2,-,ho,hs,ha,hc⟩ :=
    H.flow.hand hy rfl hr (hx.home.trans hy.home.symm) hx rfl hlt
  have hb := Exec.Obs.path H.admitted ho hs
  exact ⟨x,y,0,1,h1,h2,hb,ha,hc⟩

theorem bar {wait : Bool} (hx : Site w f t p (.bar id count wait n a))
    (hy : Site w f u q (.bar id count true m b))
    (hr : f.reached u r) (hp : q < r) (hle : n ≤ m) : Link f G t p u q := by
  obtain ⟨-,x,y,h1,h2,-,ho,hs,ha,hc⟩ :=
    H.flow.hand hy rfl (prior_reached (H.prior hy) hr hp) (hx.home.trans hy.home.symm)
      hx rfl (Nat.lt_succ_of_le hle)
  have hb := Exec.Obs.path H.admitted ho hs
  exact ⟨x,y,2,3,h1,h2,hb,ha,hc⟩

theorem notify (hx : Site w f t p (.commit b n)) (hy : Site w f u q (.wait b m))
    (hr : f.reached u q) (hlt : n < m) : Notice f G t p u q := by
  obtain ⟨-,x,y,⟨j,hj,hi,hsig,-⟩,hy',-,ho,hs,-,hc⟩ :=
    H.flow.hand hy rfl hr (hx.home.trans hy.home.symm) hx rfl hlt
  have hb := Exec.Obs.path H.admitted ho hs
  exact ⟨j,x,y,hj,H.commit hx.home hx hj,hi,hsig,hy',hb,hc⟩

theorem report {op : AsyncOp} (h : Notice f G t p u q)
    (hi : G.Issued e i op) (hc : op.committed = true) (he : G.obj e = false)
    (ha : At f G t r 0 i) (hlt : r < p) : Received f G e u q := by
  obtain ⟨j,x,y,hj,hcmt,hix,-,hy,hb,hf⟩ := h
  have hp := ha.po H.events.upTo hj hlt
  exact ⟨y,1,hy,⟨x,hi.reported he hc hp hcmt hix,hb⟩,.inl hf⟩

theorem forward (h : Received f G e t r) (hl : Link f G t p u q) (hlt : r < p) :
    Received f G e u q := by
  obtain ⟨v,k,hv,hr,hv'⟩ := h
  obtain ⟨x,y,j,m,hx,hy,hb,hx',hy'⟩ := hl
  exact ⟨y,m,hy,hr.trans ((Exec.path_plain (hv.po H.events.upTo hx hlt) hv' hx').trans hb),.inl hy'⟩

theorem after (h : Received f G e t p) (hi : At f G t r 0 i)
    (home : t.1 = w.home) (hm : Mark w f t q .after) (hq : p < q) (hr : q < r)
    (ht : G.tcgen05 i = true) : G.ReportedTo e i := by
  obtain ⟨x,k,hx,hb,hx'⟩ := h
  obtain ⟨v,n,hv,hf⟩ := H.fence home (.inl ⟨rfl,rfl⟩) hm
    (prior_reached (H.before home hm) hi.reached hr)
  exact hb.trans (Exec.path_after hf (hx.po H.events.upTo hv hq) (hv.po H.events.upTo hi hr) ht hx'.not_allocator)

theorem move {store : Bool} (hi : G.Issued e i (if store then .tcSt else .tcLd))
    (he : G.obj e = false) (ha : At f G t p 0 i) (hr : f.reached t s)
    (home : t.1 = w.home) (hm : Mark w f t q (.wait store)) (hb : Mark w f t r .before)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) : Received f G e t r := by
  have h := prior_reached (H.before home hb) hr hrs
  obtain ⟨v,n,hv,hff⟩ := H.fence home (.inr ⟨rfl,rfl⟩) hb h
  obtain ⟨x,k,hx,hw⟩ := H.tcWait home hm (prior_reached (H.before home hm) h hqr)
  exact ⟨v,0,hv,hi.wait_before he hw hff (ha.po H.events.upTo hx hpq) (hx.po H.events.upTo hv hqr),
    .inr ⟨_,_,_,hff⟩⟩

end Execution
end Lachesis.FA4Clc.Proof.Matrix
