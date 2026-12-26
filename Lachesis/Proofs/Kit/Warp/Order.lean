import Proofs.Kit.Warp.Participants
import Proofs.Kit.Warp.Visits
import Proofs.Kit.Shape

/-! Relating the events of a returned rendezvous wait to its meeting, and the
release/acquire synchronization of an ordered (`bar.warp.sync`) rendezvous. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i k c w μ m n : Nat}

theorem visit_wait (hd : Apart ℓ d) (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    {b : E} {sem v}
    (hb : G.ev b = .own t (t,i) k (.acc ⟨[.meet c w μ m], .read sem (.wait (.reached n)) v⟩)) :
    Visit (runs t) i (.meet c w μ m) := by
  obtain ⟨i', j, r, he, hri, hj⟩ := hx.own_at hb
  obtain rfl : i = i' := (Prod.mk.inj he).2
  have hj' : ownAt runs t i k j = some (.acc ⟨[.meet c w μ m], .read sem (.wait (.reached n)) v⟩) := by
    rw [ownAt, hri]; exact hj
  obtain ⟨q, s0, _, hF, hq⟩ := ownAt_step hd hr.later hj' (by simp)
  obtain ⟨pre, y, ord, told, post, hs, ⟨h1, h2, h3⟩, -⟩ := meet_word no_meet hF ((hq (by simp)).1 hj') (List.mem_singleton_self _)
  have := (hq (by simp)).2 (show (q.own[pre.length]?).bind (·[0]?) = some (.meet (.meet c w μ m) ⟨s0.pc, y⟩ told.ins) by
    simp [hs, syncEvs, meetEv, env_meet, h1, h2, h3])
  exact ⟨r, hri, _, _, _, _, by rwa [ownAt, hri] at this⟩

theorem ordered (hd : Apart ℓ d) (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : G.Admitted)
    {a b z : E} {r r' k' v v'}
    (he : G.ev a = .own u r k (.acc ⟨[.meet c w μ m],
      .rmw (.strong (.relaxed, .release) .cta) .rendezvousArrive none v⟩))
    (hb : G.ev b = .own t r' k' (.acc ⟨[.meet c w μ m], .read (.strong .acquire .cta) (.wait (.reached n)) v'⟩))
    (hcta : u.1 = t.1) (hz : G.Arrival (.meet c w μ m) z) (hrf : G.rf z (.meet c w μ m) b)
    (hco : a = z ∨ G.co a z) : G.BasePath a b := by
  classical
  have hC := meet_counted hd hr.later hx c w μ m
  obtain ⟨A, hA⟩ : ∃ A : Finset E, ∀ a, a ∈ A ↔ G.Arrival (.meet c w μ m) a :=
    ⟨(hx.finite_own (Q := G.Arrival (.meet c w μ m)) fun a ⟨th, r, k, s, u, he⟩ =>
      ⟨th, r, k, _, he⟩).toFinset, fun _ => by simp⟩
  have hfp : G.CountedFp [.meet c w μ m] A := Exec.CountedFp.of_word ha
    (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
      obtain ⟨_, _, _, _, u, he⟩ := (hA a).1 ha
      exact ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hms : G.MorallyStrong a b := by
    have hcta' : G.ctaOf a = G.ctaOf b := by rw [hx.own_cta he, hx.own_cta hb]; exact congrArg Fin.val hcta
    exact Exec.MorallyStrong.of_cta he hb hcta' rfl rfl
  have hz' : G.AtomicWith z b := by
    obtain ⟨_, _, _, _, _, he'⟩ := hz
    exact Exec.AtomicWith.of_obj he' hb rfl rfl
  have hne : a ≠ b := by rintro rfl; rw [he] at hb; cases hb
  have hhop : G.ReadsFrom z b ∧ G.AtomicWith z b := ⟨.of_lone hrf fun l' hl' => by simpa [Exec.In, Exec.fp_own hb, Ev.fp] using hl', hz'⟩
  have hobs : Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
    rcases hco with rfl | hco
    · exact .single hhop
    · exact .tail (hfp.chain ha a ((hA a).2 ⟨_, _, _, _, _, he⟩) z ((hA z).2 hz) hco) hhop
  have hs : G.Sync a b := Exec.Sync.of_obs (.inr ⟨hobs, hms⟩)
    (by simp [Exec.rel, Exec.acc?, he, Op.rel])
    (Exec.heads_own hb rfl (by simp [Op.query]))
    (by simp [Exec.acq, Exec.acc?, hb, Op.acq]) hms hne
  exact hs.base (Exec.not_restrictedFence_acc he) (Exec.not_restrictedFence_acc hb)

end Lachesis.Warp
