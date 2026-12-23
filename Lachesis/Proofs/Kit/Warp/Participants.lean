import Proofs.Kit.Warp.Count

/-! Lane contributors and supplier presence at returned waits. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- Every lane of the warp has an arrival at or before the wait's source, beside its meeting. -/
theorem lane_joined (hw : ℓ.nthreads % 32 = 0)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {c w m : Nat} {b : E} {t r k sem v}
    (hb : G.ev b = .own t r k (.acc ⟨[.meet c w m], .read sem (.wait (.reached 32)) v⟩))
    (q : Fin 32) :
    ∃ z, G.Arrival (.meet c w m) z ∧ G.rf z (.meet c w m) b ∧
      ∃ u, ((ℓ.prog d).env u).lane = q ∧ ∃ a, Joined runs G (.meet c w m) u a ∧ (a = z ∨ G.co a z) := by
  classical
  have hC := meet_counted hL hx c w m
  let A := (Exec.Counted.finite hx (.meet c w m)).toFinset
  have hA : ∀ a, a ∈ A ↔ G.Arrival (.meet c w m) a := by simp [A]
  obtain ⟨z, hz, hrf, hans⟩ := hC.source ha hA (by decide) hb
  let P := fun u => ∃ a, Joined runs G (.meet c w m) u a ∧ (a = z ∨ G.co a z)
  have h32 : 32 ≤ (Finset.univ.filter P).card := by
    convert wait_lanes hw hL hx hcov ha hA hz hans le_rfl
  let Q := fun q => ∃ u, ((ℓ.prog d).env u).lane = q ∧ P u
  have hq : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    refine Finset.card_le_card_of_injOn (fun u => ((ℓ.prog d).env u).lane) ?_ ?_
    · intro u hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u, rfl, (Finset.mem_filter.1 hu).2⟩
    · intro u hu u' hu' heq
      obtain ⟨_, ⟨_, _, _, _, he, -⟩, -⟩ := (Finset.mem_filter.1 hu).2
      obtain ⟨_, ⟨_, _, _, _, he', -⟩, -⟩ := (Finset.mem_filter.1 hu').2
      obtain ⟨h1, h2, -⟩ := arrive_meets hL hx he
      obtain ⟨h1', h2', -⟩ := arrive_meets hL hx he'
      have hl : (u.2 : Nat) % 32 = (u'.2 : Nat) % 32 := congrArg Fin.val heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨z, (hA z).1 hz, hrf, all_arrived (P := Q) (n := 32) (by simp) (by convert h32.trans hq) q⟩

theorem joined (hw : ℓ.nthreads % 32 = 0)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {c w m : Nat} {b : E} {t r k sem v}
    (hb : G.ev b = .own t r k (.acc ⟨[.meet c w m], .read sem (.wait (.reached 32)) v⟩))
    {u : Fin ℓ.nctas × Fin ℓ.nthreads} (hc : (u.1 : Nat) = c) (hw' : u.2.val / 32 = w) :
    ∃ z, G.Arrival (.meet c w m) z ∧ G.rf z (.meet c w m) b ∧
      ∃ a, Joined runs G (.meet c w m) u a ∧ (a = z ∨ G.co a z) := by
  obtain ⟨z, hz, hrf, u', hu', a, hJ, hco⟩ := lane_joined hw hL hx hcov ha hb (((ℓ.prog d).env u).lane)
  obtain ⟨_, _, _, _, he, _⟩ := id hJ
  obtain ⟨h1, h2, -⟩ := arrive_meets hL hx he
  have hl : (u'.2 : Nat) % 32 = (u.2 : Nat) % 32 := congrArg Fin.val hu'
  obtain rfl : u' = u := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨z, hz, hrf, a, hJ, hco⟩

/-- A returned rendezvous wait has every supplier, even in the admitted restriction of a stall. -/
theorem instance_full (hw : ℓ.nthreads % 32 = 0)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (hm : (ℓ.prog d).Met runs)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j c w m : Nat} {o : Offer} {ins : Offers} {b : E} {r k' sem v}
    (h : ownAt runs t i k j = some (.meet (.meet c w m) o ins))
    (hb : G.ev b = .own t r k' (.acc ⟨[.meet c w m], .read sem (.wait (.reached 32)) v⟩)) :
    ∀ q, (ins q).isSome := by
  intro q
  obtain ⟨_, _, _, u, hl, _, ⟨i', k'', _, _, _, j', o', ins', h'⟩, _⟩ := lane_joined hw hL hx hcov ha hb q
  exact Option.isSome_iff_exists.2 ⟨o', (hm t i k j _ o ins h q o').2 ⟨u, i', k'', j', ins', h', hl⟩⟩

end Lachesis.Warp
