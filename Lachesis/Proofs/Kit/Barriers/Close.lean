import Proofs.Kit.Round
import Proofs.Kit.ByLocation
import Proofs.Kit.Protocol.Window

/-!
# A local progress result for the admitted restriction

Factor the last step of no_hang_least. An answer rules out a blockage
for this restriction. A caller may find that answer by one rank or by
several independent searches. Neither the event nor the ranking has to
be fixed before inspecting the done events.
-/

namespace Lachesis.Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {D : E → Prop}

def Resolves (G : Exec I E) (D : E → Prop) :=
  ∀ H : Exec I {e // D e}, G.RestrictsTo D H → H.Admitted →
    ∃ b, G.WaitsAt D b ∧ G.AnswersLast H b

theorem Resolves.excludes (h : G.Resolves D) : ¬G.HangAt D := by
  rintro ⟨_,_,_,_,_,H,hp,ha,stuck⟩
  obtain ⟨b,hb,answer⟩ := h H hp ha
  exact answer.not_blocked (stuck b hb trivial)

end Lachesis.Exec

/-!
## Closing a coherent kernel proof with cancellation

Use the scheduling relation twice. A record witnesses that its entire cluster
has started. Only that cluster's threads are needed to supply a local wait.
The run bound and the next-step result must still cover *every* thread.
-/

namespace Lachesis

/-- A serial dispatcher can change the issuing lane. The index belongs to
the request record, so multicast destinations do not need a tie breaker.
Visibility is required at the actual response read. -/
theorem Exec.no_retry_of_serial {I : Ids} [I.One] {E : Type} {G : Exec I E} (index : I.Th → I.Rec → Nat)
    (serial : ∀ {a t q k r b u p j v},
      G.ev a = .own t q k (.issue (.tryCancel r)) →
      G.ev b = .own u p j (.issue (.tryCancel v)) → G.clu (G.cta t) = G.clu (G.cta u) →
      index u p < index t q → G.Before b a)
    (stop : ∀ {a t q k r b u p j v},
      G.ev a = .own t q k (.issue (.tryCancel r)) → G.answer r = some none →
      G.ev b = .own u p j (.issue (.tryCancel v)) → G.clu (G.cta t) = G.clu (G.cta u) →
      (t,q) ≠ (u,p) → index u p < index t q)
    (receive : ∀ {a t q k r w l d}, G.ev a = .own t q k (.issue (.tryCancel r)) →
      G.issueOf w = some a → G.WriteOnly w → G.rf w l d → G.IsThread d →
      G.clu (G.cta t) = G.clu (G.ctaOf d) ∧ G.Before a d) : ¬G.RetryCancel := by
  rintro ⟨a, w, l, d, b, ha, hw, hr, hd, hc, hn, t, q, k, r, u, p, j, v, he, hf, hb, hne⟩
  have ww : G.Writes w := by
    cases e : G.ev w with
    | unit _ s => exact (Exec.acc_mem (G := G) (e := w) (op := ⟨_,s.op⟩) (by simp [Exec.acc?,e])).2.resolve_left hw
    | _ => simp [Exec.issueOf,e] at ha
  obtain ⟨h, hbefore⟩ := receive he ha ⟨ww,hw⟩ hr hd
  rw [hc] at h
  have hcl : G.clu (G.cta t) = G.clu (G.cta u) := by simpa [Exec.ctaOf, Exec.thOf, hb] using h
  exact hn (.inr ((serial he hb hcl (stop he hf hb hcl hne)).trans hbefore))

namespace Prog

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {E : Type} {G : Exec (ids Th Cta Clu L) E}

def Started (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L)) (c : Clu) : Prop :=
  ∃ t, P.clu (P.cta t) = c ∧ runs t ≠ []

omit [DecidableEq R] in
theorem Executes.started (he : P.Executes runs G) {a t q k x}
    (h : G.ev a = .own t q k x) : P.Started runs (P.clu (P.cta t)) := by
  obtain ⟨_, _, _, hn, _⟩ := he
  obtain ⟨i, j, _, _, ho⟩ := own_name hn h
  refine ⟨t, rfl, fun hz => ?_⟩
  simp [ownAt, hz] at ho

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [DecidableEq R]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] in
theorem Scheduled.live (hs : P.Scheduled runs) {c : Clu} (h : P.Started runs c)
    {t i} : ¬P.Cancels runs t i c := by
  obtain ⟨u, hu, hn⟩ := h
  exact fun hc => hn ((hs.2.2 _ _ _ hc).2 u hu)

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] in
theorem Complete.active_exit (hc : P.Complete runs) (hs : P.Scheduled runs) {t}
    (h : P.Started runs (P.clu (P.cta t))) :
    ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Exited (P.env t) s := by
  obtain ⟨s, hr, he⟩ := hc t
  exact ⟨s, hr, he.resolve_right (fun ⟨_, _, hx⟩ => hs.live h hx)⟩

omit [DecidableEq R] in
/-- Count requests by source records. At most one, possibly with its
response still unread, need not already have acquired another cluster. -/
theorem Scheduled.requests_le (hs : P.Scheduled runs) {S : Finset Clu}
    (hS : ∀ r c, P.answer r = some (some c) → c ∈ S)
    {A : Finset (Th × Nat)} {last : Th × Nat}
    (ha : ∀ p ∈ A, p ≠ last → ∃ c, P.Cancels runs p.1 p.2 c) :
    A.card ≤ S.card + 1 := by
  have hb := hs.cancels_card hS (I := A.erase last)
    (fun p hp => ha p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
  have hd := Finset.card_le_card (show A ⊆ insert last (A.erase last) by
    intro p hp
    by_cases h : p = last
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨h,hp⟩)))
  exact hd.trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right hb 1))

/-- Supply an answer to a pending wait in each admitted restriction.
The exit evidence names exactly the threads outside canceled clusters. -/
def Responds (P : Prog Th Cta Clu L R) : Prop :=
  ∀ runs, P.Runs runs → ∀ {E : Type} {G : Exec (ids Th Cta Clu L) E}, P.Executes runs G →
      ∀ D, G.HangAt D →
      (∀ t, (∀ u i, ¬P.Cancels runs u i (P.clu (P.cta t))) → (∀ e, G.thOf e = some t → D e) →
        ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Exited (P.env t) s) →
      G.Resolves D

/-- Cancellation is ruled out only in the peer cluster that has started.
No assumption is made that the full execution of a stall is admitted. -/
theorem Responds.no_hang (waits : P.Responds) : ¬P.Hangs := by
  rintro ⟨runs, hsched, E, G, D, _, he, hh, hend⟩
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  apply Exec.Resolves.excludes _ hh
  apply waits runs hr he D hh
  intro t active done
  obtain ⟨s, hrun, hx⟩ := hend t
  refine ⟨s, hrun, (hx done).resolve_right ?_⟩
  rintro ⟨e, t', q, r, _, hi, ha⟩
  obtain ⟨_, _, _, hn, _⟩ := he
  obtain ⟨i, j, _, _, ho⟩ := own_name hn hi
  exact active t' i ⟨r, j, ho, ha⟩

end Prog

end Lachesis
