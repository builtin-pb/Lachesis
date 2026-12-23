import Proofs.Kit.Cut
import Proofs.Kit.Round

/-!
# Events of a barrier prefix

Both a full execution and a stall's admitted restriction contain memory's
initial writes. Prior thread events are present up to each object read or issue:
a stall's events done hold whatever precedes one of them in its thread.
-/

namespace Lachesis

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {E : Type} {G : Exec (ids Th Cta Clu L) E}

namespace Prog

theorem Executes.initial (hx : P.Executes runs G) (l : L) : ∃ e, G.ev e = .init l (P.init l) := by
  obtain ⟨name, _, hc, hn, _⟩ := hx
  obtain ⟨e,he⟩ := hc (.init l) (by simp [evAt])
  have h := hn e
  rw [he] at h
  refine ⟨e,?_⟩
  cases hg : G.ev e <;> simp [evAt,hg,Event.mapE] at h ⊢
  exact ⟨h.1.symm,h.2.symm⟩

theorem ExecutesUpTo.init_unique (hx : P.ExecutesUpTo runs G) {e e' : E} {l : L} {v v' : Val}
    (he : G.ev e = .init l v) (he' : G.ev e' = .init l v') : e = e' := by
  obtain ⟨name, hinj, _, hn, _⟩ := hx
  have named : ∀ x val, G.ev x = .init l val → name x = .init l := by
    intro x val hv
    have h := hn x
    rw [hv] at h
    cases hg : name x <;> simp [evAt,hg,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h ⊢
    exact h.1
  exact hinj ((named _ _ he).trans (named _ _ he').symm)

theorem ExecutesUpTo.order (hx : P.ExecutesUpTo runs G)
    {a b : E} {t : Th} {i k i' k' : Nat} {x y : Ev L}
    (ha : G.ev a = .own t (t,i) k x) (hb : G.ev b = .own t (t,i') k' y)
    (h : i < i' ∨ i = i' ∧ k < k') : G.po a b := by
  obtain ⟨_,_,_,_,hro,_⟩ := hx
  exact po_own hro ha hb h

end Prog

namespace Exec.Protocol

structure Prefix (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L))
    (G : Exec (ids Th Cta Clu L) E) : Prop where
  events : P.ExecutesUpTo runs G
  initial : ∀ l, ∃ e, G.ev e = .init l (P.init l)
  prior : ∀ {e t i k x}, G.ev e = .own t (t,i) k x →
    ((G.obj e ∧ G.Reads e) ∨ ((∃ u, G.issueOf u = some e) ∧ ¬G.Writes e)) →
    ∀ {i' k' j' y}, (i' < i ∨ i' = i ∧ k' < k) → ownAt runs t i' k' j' = some y →
      ∃ a, G.ev a = .own t (t,i') k' y

theorem Prefix.full (hx : P.Executes runs G) : Prefix P runs G :=
  ⟨hx.upTo,hx.initial,by intro _ _ _ _ _ _ _ _ _ _ _ _ hm; exact hx.own_event hm⟩

theorem Prefix.stall (hx : P.Executes runs G) {D : E → Prop} (hh : G.HangAt D)
    {H : Exec (ids Th Cta Clu L) {e // D e}} (hp : G.RestrictsTo D H) : Prefix P runs H := by
  classical
  refine ⟨hx.performs (hx.before hh) hp, fun l => ?_, ?_⟩
  · obtain ⟨e,he⟩ := hx.initial l
    exact ⟨⟨e,hh.1 _ ⟨_,_,he⟩⟩,hp.init he⟩
  intro e t i k x he _ i' k' j' y hpos hm
  obtain ⟨a,ha⟩ := hx.own_event hm
  have he' := hp.own_iff.mp he
  have hpo := hx.upTo.order ha he' hpos
  exact ⟨⟨a,hx.before hh _ _ e.property hpo⟩,hp.own ha⟩

theorem Prefix.earlier (hx : Prefix P runs G) {e t i k x}
    (he : G.ev e = .own t (t,i) k x) (ho : G.obj e) (hr : G.Reads e)
    {i' k' j' y} (hp : i' < i ∨ i' = i ∧ k' < k) (hm : ownAt runs t i' k' j' = some y) :
    ∃ a, G.ev a = .own t (t,i') k' y := hx.prior he (.inl ⟨ho,hr⟩) hp hm

end Exec.Protocol
end Lachesis
