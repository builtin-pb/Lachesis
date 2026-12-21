import Proofs.FA4.Staging.Proxy
import Proofs.FA4Clc.Output.Protocol
import Proofs.Kit.Commit

/-!
# Crossing the asynchronous proxy in both directions

The correction fence precedes the publication of the vector writes.
On return the first group-read wait allows one newer group, namely
the second half of this tile. The second wait allows none. Each wait
precedes a proxy fence and the return of that half.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow
open FA4 (Point Profile Thread)
open FA4.Protocol (At)
open FA4.Matrix (Link)
open FA4.Staging (InRange)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {t t' : Thread ℓ} {g r i i' k u n : Nat} {z : Bool}
  {e j x : E}
  (H : Context w f tape G)

include H

theorem Write.before_drain (h : Write w f G t i g r k z e) (h' : Drain w f G t' i' g u j x)
    (hi : i ≤ i') (hne : e ≠ x) : G.Cause e x := by
  have link := h'.publish H h.home h.lane hi
  obtain ⟨v,n,hp,he⟩ := H.correction_fence h.home h.lane h.tile h.half link.sent
  have h₀ := link.transfer H.run.events.upTo hp h'.payload.point (tail_lt (by omega)) (tail_lt (store_bounds h'.half u).1)
    (by simp [Exec.tcgen05,he,proxy]) (Exec.tcgen05_of_asyncOp h'.payload.issue.2)
  obtain ⟨_,_,hx⟩ := h.ev
  have h₁ := Exec.path_plain (h.point.po H.run.events.upTo hp (tail_lt (vector_bounds h.half h.vector z).2))
    (.inl (by simp [Exec.tcgen05,hx])) (by simp [Exec.tcgen05,he,proxy])
  exact .inl ⟨hne,.inr (Exec.Cross.fenced (by rw [h'.async H]; simp [Exec.proxy,hx]) (Exec.Cross.of (by simp [Exec.proxy,hx])
    (by rw [h'.async H]; simp) (.inl ⟨(h.range.cover H.run.events he),⟨e,v,.refl,.refl,.single h₁⟩⟩))
    (.single h₀) (.single (.inl ⟨h'.payload.data.1,h'.payload.issue.1⟩)))⟩

theorem Drain.completion (h : Drain w f G t i g u j e)
    (hr : f.reached t (tail w i (262+4*g))) :
    ∃ a n, At f G t (tail w i (261+4*g)) 0 a ∧
      G.ev a = .own t (t,n) 0 (.asyncWait (.groupRead (1-g))) ∧ G.CompletedBy e a := by
  obtain ⟨a,n,ha,he⟩ := H.group_wait h.home h.warp h.tile h.half hr
  have hg := h.half
  have lt : tail w i (253+7*g) < tail w i (261+4*g) := tail_lt (by omega)
  have hs : tail w i (storePC g u) < tail w i (253+7*g) := tail_lt (store_bounds hg u).2
  obtain ⟨b,m,hb,hcmt⟩ := H.committed h.home h.warp h.tile hg ha.reached lt
  have hh : G.CommitsBetween true b a (1-g) := by
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
    · have later : tail w i (253+7*1) < tail w i (261+4*0) := tail_lt (by decide)
      obtain ⟨c,l,hc,hcc⟩ := H.committed h.home h.warp h.tile (by decide : 1 < 2) ha.reached later
      exact ⟨c,hb.po H.run.events.upTo hc (tail_lt (by decide)),
        ⟨_,_,_,hcc⟩,hc.po H.run.events.upTo ha later⟩
    · exact hb.po H.run.events.upTo ha lt
  refine ⟨a,n,ha,he,h.payload.data.1,.inr ⟨j,.bulkGroup,h.payload.issue,?_⟩⟩
  rw [Exec.TrackedByArm,he]
  obtain ⟨_,_,hev⟩ := h.ev
  exact ⟨rfl,⟨b,h.payload.point.po H.run.events.upTo hb hs,⟨_,_,_,hcmt⟩,hh⟩,
    by simp [Exec.operand?,Exec.acc?,hev,Op.operand?]⟩

theorem Drain.before_write (h : Drain w f G t i g u j e) (h' : Write w f G t' i' g r k z x)
    (hi : i < i') (hne : e ≠ x) : G.Cause e x := by
  have link := h.returned H h' hi
  obtain ⟨v,n,hp,he⟩ := H.epilogue_fence h.home h.warp h.tile h.half link.sent
  obtain ⟨a,_,ha,hwait,hcmt⟩ := h.completion H hp.reached
  obtain ⟨_,_,hx⟩ := h'.ev
  have hg := h.half
  have h₀ := link.transfer H.run.events.upTo hp h'.point (tail_lt (by omega)) (tail_lt (vector_bounds hg h'.vector z).1)
    (by simp [Exec.tcgen05,he,proxy]) (by simp [Exec.tcgen05,hx])
  have h₁ := Exec.path_plain (ha.po H.run.events.upTo hp (tail_lt (by omega)))
    (.inl (by simp [Exec.tcgen05,hwait])) (by simp [Exec.tcgen05,he,proxy])
  exact .inl ⟨hne,.inr (Exec.Cross.fenced (by rw [h.async H]; simp [Exec.proxy,hx]) (Exec.Cross.of (by rw [h.async H]; simp)
    (by simp [Exec.proxy,hx]) (.inl ⟨(h.inside.cover H.run.events he),⟨a,v,.single (.inl hcmt),.refl,.single h₁⟩⟩))
    (.single h₀) .refl)⟩

end Lachesis.FA4Clc.Proof.Output
