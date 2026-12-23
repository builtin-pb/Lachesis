import Proofs.FA4.Staging.Product
import Proofs.FA4.Staging.Unique

/-!
# Handing a shared input slot to the engine and back

A full-barrier wait orders earlier fills before the new fill and before every operand use. The release commit orders the old operand uses before the new fill by the empty-barrier wait. Each issuing lane observes its own waits.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (At Label)
open Lachesis.FA4.Matrix (Execution Part)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {p : Point} {e x j y : E} {z u : Nat} {a : Part} {b : Batch ℓ}

open Lachesis.FA4.Matrix (Received)

variable {b' : Batch ℓ} {u' m : Nat} (H : Execution d f G) (T : Trace d f)

theorem Fill.occurs (h : Fill d f G t b u j e) :
    Occurs ℓ t (f.wins t) (b.load u) (.load b.src u) :=
  Staging.occurs h.tile ⟨h.loader,h.winner,b.valid,h.box⟩

private theorem async_cause (hx : G.ctaOf e = t.1.val ∧ G.proxy e = .async)
    (hy : G.ctaOf x = t'.1.val ∧ G.proxy x = .async)
    (hc : t.1 = t'.1) (hne : e ≠ x) (hp : G.BaseCause e x) : G.Cause e x :=
  .inl (hp.one_proxy hne (hx.2.trans hy.2.symm) (.inr (hx.1.trans ((congrArg Fin.val hc).trans hy.1.symm))))

include H T in
theorem Fill.single (h : Fill d f G t b u j e) (hy : At f G t (b.load u) 0 y) : j = y := by
  obtain ⟨_,_,hr,hp,_,_,_,_,_,rfl,_⟩ := T.at_point h.occurs h.payload.point.reached
  exact At.same_event h.payload.point hy H.events.upTo hr hp rfl

include H T in
theorem Fill.sent (h : Fill d f G t b u j e) (hw : Label f t' p (.wait b.full m))
    (hr : f.reached t' p) (hc : t.1 = t'.1) (hlt : b.phase < m) : Received f G e t' p := by
  have hx := (b.loader h.tile h.loader h.winner h.box).1
  obtain ⟨-,sg,r,⟨y,hy,hi,hs,-⟩,hy',-,ho,hs',-,hf⟩ :=
    H.flow.hand hw rfl hr hc hx rfl hlt
  obtain rfl := h.single H T hy
  have hp := Exec.Obs.path H.admitted ho hs'
  exact ⟨r,1,hy',⟨sg,⟨h.payload.data.1,.inl ⟨⟨j,h.payload.issue.1,hi⟩,hs⟩⟩,hp⟩,.inl hf⟩

include H in
theorem Fill.enter (h : Fill d f G t b u j e) (hr : Received f G x t p) (hlt : p < b.load u) :
    G.BaseCause x e := by
  obtain ⟨v,k,hv,hb,hv'⟩ := hr
  have hop : G.tcgen05 j = false := by
    have he := h.payload.issue.2
    obtain ⟨_,x,_,_,hj⟩ := h.payload.point
    cases x <;> simp [Exec.asyncOp,hj] at he
    subst_vars
    simp [Exec.tcgen05,hj,AsyncOp.tcgen05,AsyncOp.committed]
  exact (hb.trans (Exec.path_plain (hv.po H.events.upTo h.payload.point hlt) hv' hop)).base
    h.payload.data.1 h.payload.issue.1

include H T in
theorem Fill.before_fill (h : Fill d f G t b u j e) (h' : Fill d f G t' b' u' y x)
    (hc : t.1 = t'.1) (hf : b.full = b'.full) (hph : b.phase < b'.phase) (hne : e ≠ x) :
    G.Cause e x := by
  have hw := (b'.loader h'.tile h'.loader h'.winner h'.box).2.1
  rw [← hf] at hw
  have lt := b'.guard_lt false u'
  have hr := prior_reached (H.labels.prior hw.role) h'.payload.point.reached lt
  exact async_cause (h.payload.place H h.range rfl h.writes.proxy_ne) (h'.payload.place H h'.range rfl h'.writes.proxy_ne)
    hc hne
    (h'.enter H (h.sent H T hw hr hc hph) lt)

include H T in
theorem Fill.before_mma (h : Fill d f G t b u j e) (h' : Consume f G t' b' a z y x)
    (hc : t.1 = t'.1) (hf : b.full = b'.full) (hph : b.phase ≤ b'.phase) (hne : e ≠ x) :
    G.Cause e x := by
  obtain ⟨hw,-,hp,hm⟩ := b'.engine H h'.tile h'.engine h'.winner
  obtain ⟨lt,lt',-⟩ := Batch.positions h'.used h'.key h'.half h'.part
  rw [← hf] at hw
  have hr := prior_reached (H.labels.prior hw.role) h'.payload.point.reached (Point.trans lt lt')
  have hrep := (h.sent H T hw hr hc (Nat.lt_succ_of_le hph)).after H h'.payload.point hp hm lt lt'
    (Exec.tcgen05_of_asyncOp h'.payload.issue.2)
  exact async_cause (h.payload.place H h.range rfl h.writes.proxy_ne) (h'.payload.place H h'.inside rfl h'.proxy_ne) hc hne
    (hrep.base h'.payload.data.1 h'.payload.issue.1)

include H in
theorem Consume.before_fill (h : Consume f G t b a z j e) (h' : Fill d f G t' b' u y x)
    (hc : t.1 = t'.1) (hf : b.empty = b'.empty) (hph : b.phase < b'.phase) (hne : e ≠ x) :
    G.Cause e x := by
  have hw := (b'.loader h'.tile h'.loader h'.winner h'.box).2.2
  have hs := (b.engine H h.tile h.engine h.winner).2.1
  rw [← hf] at hw
  have lt := b'.guard_lt true u
  have hr := prior_reached (H.labels.prior hw.role) h'.payload.point.reached lt
  have last := (Batch.positions h.used h.key h.half h.part).2.2
  have hrep := (H.notify hs hw hr hc hph).report H h.payload.issue rfl h.payload.data.1 h.payload.point last
  exact async_cause (h.payload.place H h.inside rfl h.proxy_ne) (h'.payload.place H h'.range rfl h'.writes.proxy_ne) hc hne
    (h'.enter H hrep lt)

end Lachesis.FA4.Staging
