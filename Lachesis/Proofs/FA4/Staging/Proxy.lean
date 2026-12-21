import Proofs.FA4.Staging.Epilogue

/-!
# Proxy crossings at the epilogue

Use the explicit proxy fences on both sides. The group-read wait supplies the completion edge of a source read. The following fence supplies its proxy crossing.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (At)
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {p q : Point} {e x j : E} {i g u k r : Nat}

open Epilogue
variable {i' n : Nat} (H : Execution d f G) (T : Trace d f)

theorem InRange.cover (ev : (ℓ.prog d).Executes runs G) {v s : Nat} (h : InRange G e t.1 v s)
    (hf : G.ev x = .own t (t,n) 0 (.fence (.proxy (.sp .shared)))) : G.ProxyCovers x e := by
  refine .inl ⟨_,_,_,_,hf,?_⟩
  intro l hl
  obtain ⟨_,_,_,rfl⟩ := h l hl
  have ⟨_,_,_,_,_,_,_,hsp,hh,_⟩ := ev
  rw [Exec.cluOf,ev.own_cta hf,hh,hsp]
  exact ⟨fun _ => rfl,rfl,fun _ => rfl⟩

/-- A store's source read is no map read. -/
theorem Drain.proxy_ne (h : Drain f G t i g u j e) : G.proxy e ≠ .tensormap := by
  obtain ⟨_,_,ev⟩ := h.ev
  exact Exec.proxy_ne_tensormap (by simp [Exec.operand?,Exec.acc?,ev,Op.operand?])

include H T

theorem Write.before_drain (h : Write f G t i g r k e) (h' : Drain f G t' i' g u j x)
    (hc : t.1 = t'.1) (hi : i ≤ i') (hne : e ≠ x) : G.Cause e x := by
  obtain ⟨-,hv,hf⟩ := Epilogue.vector ℓ i g h.vector
  have link := publish H h' h.lane hc hi
  have ho := occurs (a := .proxy false g) (z := keys ℓ) (w := f.wins t) h.tile ⟨h.lane,rfl,h.half⟩
  obtain ⟨v,n,hp,he⟩ := T.mark H (x := .fence (.proxy (.sp .shared))) ho (T.before ho link.sent hf)
    (fun _ h => h)
  have hp' : G.tcgen05 j = false := by
    have hi := h'.payload.issue.2
    obtain ⟨_,x,_,_,hj⟩ := h'.payload.point
    cases x <;> simp [Exec.asyncOp,hj] at hi
    subst_vars
    simp [Exec.tcgen05,hj,AsyncOp.tcgen05,AsyncOp.committed]
  have h₀ := link.transfer H.events.upTo hp h'.payload.point hf (store i' u h'.half).1
    (by simp [Exec.tcgen05,he]) hp'
  obtain ⟨_,_,hx⟩ := h.ev
  have h₁ := Exec.path_plain (h.point.po H.events.upTo hp hv)
    (.inl (by simp [Exec.tcgen05,hx])) (by simp [Exec.tcgen05,he])
  have hy := (h'.payload.place H h'.inside rfl h'.proxy_ne).2
  exact .inl ⟨hne,.inr (Exec.Cross.fenced (by rw [hy]; simp [Exec.proxy,hx]) (.of (by simp [Exec.proxy,hx]) h'.proxy_ne
    (.inl ⟨(h.range.cover H.events he),⟨e,v,.refl,.refl,.single h₁⟩⟩))
    (.single h₀) (.single (.inl ⟨h'.payload.data.1,h'.payload.issue.1⟩)))⟩

theorem Drain.completion (h : Drain f G t i g u j e)
    (hr : f.reached t ((Op.wait g).point i 0)) :
    ∃ a n, At f G t ((Op.wait g).point i 0) 0 a ∧
      G.ev a = .own t (t,n) 0 (.asyncWait (.groupRead (1-g))) ∧ G.CompletedBy e a := by
  have ho := occurs (a := .wait g) (z := 0) (w := f.wins t) h.tile ⟨h.warp,rfl,h.half⟩
  obtain ⟨a,n,ha,he⟩ := T.mark H (x := .asyncWait (.groupRead (1-g))) ho hr (fun _ h => h)
  obtain ⟨-,hs,hc,_⟩ := store i u h.half
  have h₁ := occurs (a := .commit g) (z := 0) (w := f.wins t) h.tile ⟨h.warp,rfl,h.half⟩
  obtain ⟨b,m,hb,hcmt⟩ := T.mark H (x := .commitGroup true) h₁ (T.before h₁ hr hc) (fun _ h => h)
  have hh : G.CommitsBetween true b a (1-g) := by
    have := h.half
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
    · have h₂ := occurs (a := .commit 1) (z := 0) (w := f.wins t) h.tile ⟨h.warp,rfl,by decide⟩
      have lt : (Op.commit 1).point i 0 < (Op.wait 0).point i 0 := .inr ⟨rfl,.inr ⟨rfl,by simp [Op.point,Op.pc]⟩⟩
      obtain ⟨c,l,hc,hcc⟩ := T.mark H (x := .commitGroup true) h₂ (T.before h₂ hr lt) (fun _ h => h)
      exact ⟨c,hb.po H.events.upTo hc (.inr ⟨rfl,.inr ⟨rfl,by simp [Op.point,Op.pc]⟩⟩),
        ⟨_,_,_,hcc⟩,hc.po H.events.upTo ha lt⟩
    · exact hb.po H.events.upTo ha hc
  refine ⟨_,_,ha,he,h.payload.data.1,.inr ⟨j,.bulkGroup,h.payload.issue,?_⟩⟩
  rw [Exec.TrackedByArm,he]
  obtain ⟨_,_,hev⟩ := h.ev
  exact ⟨rfl,⟨b,h.payload.point.po H.events.upTo hb hs,⟨_,_,_,hcmt⟩,hh⟩,
    by simp [Exec.operand?,Exec.acc?,hev,Lachesis.Op.operand?]⟩

theorem Drain.before_write (h : Drain f G t i g u j e) (h' : Write f G t' i' g r k x)
    (hc : t.1 = t'.1) (hi : i < i') (hne : e ≠ x) : G.Cause e x := by
  have link := returned H h h' hc hi
  obtain ⟨-,-,-,hw,hf⟩ := store i u h.half
  have ho := occurs (a := .proxy true g) (z := 0) (w := f.wins t) h.tile ⟨h.warp,rfl,h.half⟩
  have hr := T.before ho link.sent hf
  obtain ⟨v,n,hp,he⟩ := T.mark H (x := .fence (.proxy (.sp .shared))) ho hr (fun _ h => h)
  obtain ⟨a,_,ha,hwait,hcmt⟩ := h.completion H T
    (T.before (occurs h.tile ⟨h.warp,rfl,h.half⟩) hr hw)
  obtain ⟨_,_,hx⟩ := h'.ev
  have h₀ := link.transfer H.events.upTo hp h'.point hf (Epilogue.vector ℓ i' g h'.vector).1
    (by simp [Exec.tcgen05,he]) (by simp [Exec.tcgen05,hx])
  have h₁ := Exec.path_plain (ha.po H.events.upTo hp hw)
    (.inl (by simp [Exec.tcgen05,hwait])) (by simp [Exec.tcgen05,he])
  have hy := (h.payload.place H h.inside rfl h.proxy_ne).2
  exact .inl ⟨hne,.inr (Exec.Cross.fenced (by rw [hy]; simp [Exec.proxy,hx]) (.of h.proxy_ne (by simp [Exec.proxy,hx])
    (.inl ⟨(h.inside.cover H.events he),⟨a,v,.single (.inl hcmt),.refl,.single h₁⟩⟩)) (.single h₀) .refl)⟩

end Lachesis.FA4.Staging
