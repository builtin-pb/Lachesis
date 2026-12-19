import Proofs.FA4Clc.Input.Events
import Proofs.FA4Clc.Matrix.Links
import Proofs.FA4.Protocol.Emission

/-!
# Ordering accesses to a shared input slot

A full wait receives the writes from every earlier phase of that
slot. The loader also waits on the commit reporting its previous
uses. Each product has an after-fence between its wait and issue.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow
open FA4 (Profile Thread Point prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (Notice Received)
open Routing (Site)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {p q : Point} {e x j y : E} {u u' k m n a : Nat}
  {b b' : Batch w} {o : Bool} {z : Block w} {l : Loc}

private theorem async_cause (hx : G.ctaOf e = t.1.val ∧ G.proxy e = .async)
    (hy : G.ctaOf x = t'.1.val ∧ G.proxy x = .async)
    (hc : t.1 = t'.1) (hne : e ≠ x) (hp : G.BaseCause e x) : G.Cause e x :=
  .inl ⟨hne,.inl ⟨hp,hx.2.trans hy.2.symm,.inr (hx.1.trans ((congrArg Fin.val hc).trans hy.1.symm))⟩⟩

variable (H : Execution w f tape G)

include H

theorem Fill.single (h : Fill d f G t b u j e) (hy : At f G t (b.load u) 0 y) : j = y := by
  obtain ⟨v,lt,pos⟩ := h.payload.point.reached
  have hr := List.getElem?_eq_getElem lt
  have cmd := (H.site (b.loader h.home h.loader h.winner h.box).1).2
  rw [← pos,H.matrix.matrix.pc h.home lt] at cmd
  obtain ⟨i,-,kind,took⟩ := Routing.selected (tape := tape) cmd hr
  simp only [Routing.accepts] at kind
  split at kind <;> try contradiction
  exact At.same_event h.payload.point hy H.matrix.events.upTo hr pos (Routing.load_stage took).1

theorem Fill.sent (h : Fill d f G t b u j e) (hw : Site w f t' p (.wait b.full m))
    (hr : f.reached t' p) (hc : t.1 = t'.1) (hlt : b.phase < m) : Received f G e t' p := by
  have hx := (b.loader h.home h.loader h.winner h.box).1
  obtain ⟨-,sg,r,⟨y,hy,hi,hs,-⟩,hy',-,ho,hs'⟩ :=
    H.flow.hand hw rfl hr hc hx rfl hlt
  obtain rfl := h.single H hy
  obtain ⟨-,hp,hf⟩ := Exec.Obs.path H.matrix.admitted ho hs'
  exact ⟨r,1,hy',⟨sg,⟨h.payload.data.1,.inl ⟨⟨j,h.payload.issue.1,hi⟩,hs⟩⟩,hp⟩,.inl hf⟩

theorem Fill.enter (h : Fill d f G t b u j e) (hr : Received f G x t p) (hlt : p < b.load u) :
    G.BaseCause x e := by
  obtain ⟨v,k,hv,hb,hv'⟩ := hr
  have hop : G.tcgen05 j = false := Exec.tcgen05_of_asyncOp h.payload.issue.2
  exact (hb.trans (Exec.path_plain (hv.po H.matrix.events.upTo h.payload.point hlt) hv' hop)).base
    h.payload.data.1 h.payload.issue.1

private theorem notify (home : t.1 = w.home) (same : t.1 = t'.1)
    (commit : Site w f t p (.commit a n)) (wait : Site w f t' q (.wait a m))
    (hr : f.reached t' q) (hlt : n < m) : Notice f G t p t' q := by
  obtain ⟨-,x,y,⟨j,hj,hi,hsig,-⟩,hy,-,ho,hs⟩ := H.flow.hand wait rfl hr same commit rfl hlt
  obtain ⟨-,hb,hc⟩ := Exec.Obs.path H.matrix.admitted ho hs
  refine ⟨j,x,y,hj,?_,hi,hsig,hy,hb,hc⟩
  refine Routing.commit (tape := tape) (a := a) (m := n) H.matrix.events.upTo ?_ hj
  intro i eq hit
  rw [← H.matrix.matrix.pc home hit,eq]
  exact (H.site commit).2

theorem Fill.before_fill (h : Fill d f G t b u j e) (h' : Fill d f G t' b' u' y x)
    (hf : b.full = b'.full) (hph : b.phase < b'.phase) (hne : e ≠ x) : G.Cause e x := by
  have hc := h.home.trans h'.home.symm
  have hw := (b'.loader h'.home h'.loader h'.winner h'.box).2.1
  rw [← hf] at hw
  have lt := b'.guard_lt false u'
  have hr := prior_reached (H.site hw).1 h'.payload.point.reached lt
  exact async_cause (place H h.payload h.range rfl h.writes.proxy_ne) (place H h'.payload h'.range rfl h'.writes.proxy_ne) hc hne
    (h'.enter H (h.sent H hw hr hc hph) lt)

theorem Fill.before_mma (h : Fill d f G t b u j e) (h' : Consume f G t' b' z o k y x)
    (hf : b.full = b'.full) (hph : b.phase ≤ b'.phase) (hne : e ≠ x) : G.Cause e x := by
  have hc := h.home.trans h'.home.symm
  have hw := (b'.engine h'.home h'.engine h'.winner).1
  obtain ⟨p,hp,lt,lt',-⟩ := Batch.bracket (f := f) h'.used h'.engine h'.part
  rw [← hf] at hw
  have hr := prior_reached (H.site hw).1 h'.payload.point.reached (Point.trans lt lt')
  have hrep := H.matrix.after (h.sent H hw hr hc (Nat.lt_succ_of_le hph)) h'.payload.point
    h'.home hp lt lt' (Exec.tcgen05_of_asyncOp h'.payload.issue.2)
  exact async_cause (place H h.payload h.range rfl h.writes.proxy_ne) (place H h'.payload h'.inside rfl h'.proxy_ne) hc hne
    (hrep.base h'.payload.data.1 h'.payload.issue.1)

theorem Consume.before_fill (h : Consume f G t b z o k j e) (h' : Fill d f G t' b' u y x)
    (hf : b.empty = b'.empty) (hph : b.phase < b'.phase) (hne : e ≠ x) : G.Cause e x := by
  have hc := h.home.trans h'.home.symm
  have hw := (b'.loader h'.home h'.loader h'.winner h'.box).2.2
  have hs := (b.engine h.home h.engine h.winner).2
  rw [← hf] at hw
  have lt := b'.guard_lt true u
  have hr := prior_reached (H.site hw).1 h'.payload.point.reached lt
  obtain ⟨_,_,_,_,last⟩ := Batch.bracket (f := f) h.used h.engine h.part
  have hrep := H.matrix.report (notify H h.home hc hs hw hr hph)
    h.payload.issue rfl h.payload.data.1 h.payload.point last
  exact async_cause (place H h.payload h.inside rfl h.proxy_ne) (place H h'.payload h'.range rfl h'.writes.proxy_ne) hc hne
    (h'.enter H hrep lt)

theorem Fill.order (h : Fill d f G t b u j e) (h' : Fill d f G t' b' u' y x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) (hd : ¬G.SameUnit e x) :
    G.Cause e x ∨ G.Cause x e := by
  obtain ⟨hc,n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.range hl hl'
  obtain ⟨hf,-,hs⟩ := Batch.overlap (b := b) (b' := b') hlo hhi hlo' hhi'
  rcases Nat.lt_trichotomy b.phase b'.phase with hp | hp | hp
  · exact .inl (h.before_fill H h' hf hp hne)
  · obtain rfl := hs hp
    obtain rfl := f.winner h.winner h'.winner (Fin.ext hc) (h.loader.trans h'.loader.symm)
    obtain ⟨-,m,h1,h2,h3,h4⟩ := h.inside.meet h'.inside hl hl'
    obtain rfl : u = u' := by omega
    obtain rfl := h.single H h'.payload.point
    exact (hd ⟨j,h.payload.issue.1,h'.payload.issue.1⟩).elim
  · exact .inr (h'.before_fill H h hf.symm hp hne.symm)

theorem Fill.order_mma (h : Fill d f G t b u j e) (h' : Consume f G t' b' z o k y x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨_,n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.inside hl hl'
  obtain ⟨hf,he,_⟩ := Batch.overlap (b := b) (b' := b') hlo hhi hlo' hhi'
  rcases le_or_gt b.phase b'.phase with hp | hp
  · exact .inl (h.before_mma H h' hf hp hne)
  · exact .inr (h'.before_fill H h he.symm hp hne.symm)

end Lachesis.FA4Clc.Proof.Input
