import Proofs.FA4.Stats.Sites
import Proofs.FA4.Stats.Touch
import Proofs.FA4.Protocol.Emission
import Proofs.FA4.Matrix.Links

/-!
# Conflict order and coverage of the statistics exchange

Any writer through the observed phase precedes the read by the named
barrier. Later writers require the mbarrier returned by the reader. Two
stores to the same byte always belong to the same softmax lane.
-/

namespace Lachesis.FA4.Stats

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution Link)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {B : Type} {D : Exchange ℓ B} {b b' : B} {wr wr' : Bool} {e x : E} {l : Loc}

namespace Exchange

theorem Hit.plain (h : D.Hit f G t b wr e) :
    G.tcgen05 e = false ∧ G.proxy e = .generic := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;>
    simp [Exec.tcgen05,Exec.proxy,he]

private theorem Hit.cause (h : D.Hit f G t b wr e) (h' : D.Hit f G t' b' wr' x)
    (hne : e ≠ x) (hp : G.BasePath e x) : G.Cause e x :=
  hp.reach.cause hne h.plain.2 h'.plain.2

/-- What the barrier proofs for the two kernels supply. The last two
conditions cover publication by a producer and return by a consumer.
They do not assert that a load observes any particular value. -/
structure Synchronized (D : Exchange ℓ B) (d : KDecoded) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  threads : ℓ.nthreads = 512
  events : (ℓ.prog d).Executes runs G
  admitted : G.Admitted
  prior : ∀ {t b wr}, D.Uses b t wr → f.Prior d t (D.point b wr)
  record : ∀ {t b wr n r}, (runs t)[n]? = some r → D.Uses b t wr →
    f.pos t n = D.point b wr → (D.request b wr).record t.1 r
  publish : ∀ {t t' b b' e}, D.Hit f G t b false e → D.Uses b' t' true →
    t'.1 = t.1 → D.row b' = D.row b → D.phase b' ≤ D.phase b →
    ∃ p q, D.point b' true < p ∧ q < D.point b false ∧ Link f G t' p t q
  retire : ∀ {t t' b b' e x}, D.Hit f G t b false e → D.Hit f G t' b' true x →
    t.1 = t'.1 → D.row b = D.row b' → D.phase b < D.phase b' →
    ∃ p q, D.point b false < p ∧ q < D.point b' true ∧ Link f G t p t' q

variable (H : D.Synchronized d f G)

include H

theorem Synchronized.retired (h : D.Hit f G t b false e) (h' : D.Hit f G t' b' true x)
    (hc : t.1 = t'.1) (hr : D.row b = D.row b') (hm : D.phase b < D.phase b') (hne : e ≠ x) :
    G.Cause e x := by
  obtain ⟨_,_,hp,hq,link⟩ := H.retire h h' hc hr hm
  exact h.cause h' hne (link.transfer H.events.upTo h.point h'.point hp hq h.plain.1 h'.plain.1)

theorem Synchronized.order (h : D.Touch f G e) (h' : D.Touch f G x) (hl : G.In e l) (hl' : G.In x l)
    (hw : G.Writes e) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain ⟨t',b',wr',h'⟩ := h'
  obtain rfl := h.writes.mp hw
  obtain ⟨hc,hr,-⟩ := h.overlap h' hl hl'
  cases wr'
  · rcases le_or_gt (D.phase b) (D.phase b') with hm | hm
    · obtain ⟨p,q,hp,hq,link⟩ := H.publish h' h.uses hc hr hm
      exact .inl (h.cause h' hne (link.transfer H.events.upTo h.point h'.point hp hq
        h.plain.1 h'.plain.1))
    exact .inr (H.retired h' h hc.symm hr.symm hm hne.symm)
  have ht : t = t' := Prod.ext hc (Fin.ext ((show t.2.val = D.row b from h.uses.2).trans
    (hr.trans (show t'.2.val = D.row b' from h'.uses.2).symm)))
  subst t'
  rcases Point.trichotomy (D.point b true) (D.point b' true) with hp | hp | hp
  · exact .inl (h.cause h' hne (Exec.path_plain (h.point.po H.events.upTo h'.point hp)
      (.inl h.plain.1) h'.plain.1))
  · have hx := h'.point
    rw [← hp] at hx
    obtain ⟨n,hn,hi⟩ := h.point.reached
    have hget := List.getElem?_eq_getElem hn
    obtain ⟨_,he⟩ := H.record hget h.uses hi
    exact (hne (h.point.same_event hx H.events.upTo hget hi (by rw [he]; rfl))).elim
  exact .inr (h'.cause h hne.symm (Exec.path_plain (h'.point.po H.events.upTo h.point hp)
    (.inl h'.plain.1) h.plain.1))

theorem Synchronized.cover (h : D.Touch f G e) (hl : G.In e l) (hr : G.Reads e) :
    ∃ x, D.Touch f G x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain rfl := h.read.mp hr
  let t' : Thread ℓ := (t.1,⟨D.row b,by rw [H.threads]; have := D.bound b; omega⟩)
  have hc : t'.1 = t.1 := rfl
  have hu : D.Uses b t' true := ⟨h.uses.1,rfl⟩
  obtain ⟨p,q,hp,hq,link⟩ := H.publish h hu hc rfl le_rfl
  obtain ⟨n,hn,hi⟩ := prior_reached (H.prior hu) link.sent hp
  have hget := List.getElem?_eq_getElem hn
  obtain ⟨v,he⟩ := H.record hget hu hi
  obtain ⟨x,hx⟩ := H.events.own_of (k := 0) (j := 0)
    (x := .acc ⟨four t'.1 (D.addr b),.write .weak v⟩) hget (by rw [he]; rfl)
  have h' : D.Hit f G t' b true x := ⟨hu,⟨n,_,hn,hi,hx⟩,n,v,hx⟩
  have hw := h'.writes.mpr rfl
  have hne : x ≠ e := by rintro rfl; cases h.writes.mp hw
  refine ⟨x,⟨_,_,_,h'⟩,hw,h'.byte.mpr ?_,hne,
    h'.cause h hne (link.transfer H.events.upTo h'.point h.point hp hq h'.plain.1 h.plain.1)⟩
  rw [hc]
  exact h.byte.mp hl

end Exchange

theorem synchronized (H : Execution d f G) (T : Trace d f) :
    (cells ℓ).Synchronized d f G where
  threads := H.threads
  events := H.events
  admitted := H.admitted
  prior := T.prior
  record := T.record
  publish {t t' b b' e} h u hc hr hm := by
    obtain ⟨p,hp,hs⟩ := (show b'.Uses t' true from u).send f
    obtain ⟨q,hq,hw⟩ := (show b.Uses t false from h.uses).receive f
    change b'.row = b.row at hr
    rw [hr] at hs
    exact ⟨p,q,hp,hq,H.bar hs hw h.point.reached hq hc hm⟩
  retire {t t' b b' e x} h h' hc hr hm := by
    obtain ⟨p,hp,ha⟩ := (show b.Uses t false from h.uses).retire f
    obtain ⟨q,hq,hw⟩ := (show b'.Uses t' true from h'.uses).reuse f
    change b.row = b'.row at hr
    rw [hr] at ha
    have link := H.arrive ha hw
      (prior_reached (H.labels.prior hw.role) h'.point.reached hq) hc hm
    exact ⟨p,q,hp,hq,link⟩

end Lachesis.FA4.Stats
