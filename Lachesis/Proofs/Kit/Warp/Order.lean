import Proofs.Kit.Warp.Participants
import Proofs.Kit.Warp.Visits

/-! Relating the events of a returned rendezvous wait to its meeting, and the
release/acquire synchronization of an ordered (`bar.warp.sync`) rendezvous. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i k c w m : Nat}

theorem visit_wait (hpd : d.paired = false) (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    {b : E} {sem v}
    (hb : G.ev b = .own t (t,i) k (.acc ⟨[.meet c w m], .read sem (.wait (.reached 32)) v⟩)) :
    Visit (runs t) i (.meet c w m) := by
  obtain ⟨i', j, r, he, hri, hj⟩ := hx.own_at hb
  obtain rfl : i = i' := (Prod.mk.inj he).2
  obtain ⟨s0, s1, hv⟩ := valid_at (hr.1 t).choose_spec hri
  obtain ⟨pre, y, ord, mt, post, hs, ⟨h1, h2, h3⟩, -⟩ := meet_word hpd hv hj (List.mem_singleton_self _)
  exact ⟨r, hri, ⟨s0.pc, y⟩, mt.1, pre.length, 0, by simp [hs, syncEvs, meetEv, env_meet, h1, h2, h3]⟩

theorem ordered (hpd : d.paired = false) (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : G.Admitted)
    {a b z : E} {r r' k' v v'}
    (he : G.ev a = .own u r k (.acc ⟨[.meet c w m],
      .rmw (.strong (.relaxed, .release) .cta) .rendezvousArrive none v⟩))
    (hb : G.ev b = .own t r' k' (.acc ⟨[.meet c w m], .read (.strong .acquire .cta) (.wait (.reached 32)) v'⟩))
    (hcta : u.1 = t.1) (hz : G.Arrival (.meet c w m) z) (hrf : G.rf z (.meet c w m) b)
    (hco : a = z ∨ G.co a z) : G.BasePath a b := by
  classical
  have hC := meet_counted hpd hr.later hx c w m
  obtain ⟨A, hA⟩ : ∃ A : Finset E, ∀ a, a ∈ A ↔ G.Arrival (.meet c w m) a :=
    ⟨(hx.finite_own (Q := G.Arrival (.meet c w m)) fun a ⟨th, r, k, s, u, he⟩ =>
      ⟨th, r, k, _, he⟩).toFinset, fun _ => by simp⟩
  have hfp : G.CountedFp [.meet c w m] A := Exec.CountedFp.of_word ha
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
  have hhop : (∃ l, G.rf z l b) ∧ G.AtomicWith z b := ⟨⟨_, hrf⟩, hz'⟩
  have hobs : Relation.TransGen (fun a b => (∃ l, G.rf a l b) ∧ G.AtomicWith a b) a b := by
    rcases hco with rfl | hco
    · exact .single hhop
    · exact .tail (hfp.chain ha a ((hA a).2 ⟨_, _, _, _, _, he⟩) z ((hA z).2 hz) hco) hhop
  have hs : G.Sync a b := Exec.Sync.of_obs (.inr ⟨hobs, hms⟩)
    (by simp [Exec.rel, Exec.acc?, he, Op.rel])
    (Exec.heads_own hb rfl (by simp [Op.query]))
    (by simp [Exec.acq, Exec.acc?, hb, Op.acq]) hms hne
  exact .single (.inr (.inl ⟨hs, Exec.not_restrictedFence_acc he, Exec.not_restrictedFence_acc hb⟩))

end Lachesis.Warp
