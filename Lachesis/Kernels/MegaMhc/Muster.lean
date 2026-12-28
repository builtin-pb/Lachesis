import Kernels.MegaMhc.Run
import Kernels.MegaMoeEightGpus.Crew

/-! # Whoever has waited for its warp has heard each lane

The count of a meeting's arrivals is `Kernels/MegaMoeEightGpus/Crew.lean`'s, which is of any launch of any program; here it is of a run. -/

namespace Lachesis.MegaMhc
open Front Exec

namespace Run
variable {S : Launches} (X : Run S)

theorem later (u : Threads S) : Prog.Later (S.prog.env u) (S.prog.env u).start (X.all u) := X.issues u

/-- **Whoever has waited for its warp's meeting finds each lane's arrival in the execution.** -/
theorem all_here {u : Threads S} {m : Nat} {b : X.E} {r k' sm v}
    (hb : X.H.ev b = .own u r k' (.acc ⟨[((some u.1.val, .meet u.2.1.val (u.2.2.val / 32) full m) : Loc)], .read sm (.wait (.reached 32)) v⟩)) (q : Fin 32) :
    ∃ t : Thread ⟨S, u.1⟩, t.1.val = u.2.1.val ∧ t.2.val / 32 = u.2.2.val / 32 ∧ t.2.val % 32 = q.val ∧ ∃ i k j o y, ownAt X.all ⟨u.1, t⟩ i k j = some (.meet ((some u.1.val, .meet u.2.1.val (u.2.2.val / 32) full m) : Loc) o y) ∧ ∃ e z, X.H.ev e = .own ⟨u.1, t⟩ (⟨u.1, t⟩, i) k z := by
  classical
  obtain ⟨κ, t0⟩ := u
  let K : MegaMoeEightGpus.Job := ⟨S, κ⟩
  let l := K.own (.meet t0.1.val (t0.2.val / 32) full m)
  have hl : ∀ u, Prog.Later (K.prog.env u) (K.prog.env u).start (X.all u) := X.later
  have hc : X.H.Counted l := MegaMoeEightGpus.Crew.meet_counted (K := K) hl X.he _ _ _ _
  have cov : MegaMoeEightGpus.Crew.Covered (K := K) X.all X.H := by
    intro a u i k l s x k' j' sem n y he lt hr
    exact X.back he (.inr ⟨rfl, lt⟩) hr
  let A := (Exec.Counted.finite X.he l).toFinset
  have ha : ∀ a, a ∈ A ↔ X.H.Arrival l a := by simp [A]
  obtain ⟨z, hz, _, hn⟩ := hc.source X.ha ha (by decide) hb
  let P := fun u : MegaMoeEightGpus.Thread K => ∃ a, MegaMoeEightGpus.Crew.Joined (K := K) X.all X.H l u a ∧ (a = z ∨ X.H.co a z)
  have h32 : 32 ≤ (Finset.univ.filter P).card := by
    convert MegaMoeEightGpus.Crew.wait_lanes (K := K) hl X.he cov X.ha ha hz hn (fun u _ _ => ((X.setup κ).peers u).ge)
  let Q := fun q : Fin 32 => ∃ t : Thread ⟨S, κ⟩, t.1.val = t0.1.val ∧ t.2.val / 32 = t0.2.val / 32 ∧ t.2.val % 32 = q.val ∧ ∃ i k j o y, ownAt X.all ⟨κ, t⟩ i k j = some (.meet l o y) ∧ ∃ e z, X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k z
  have hq : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    refine Finset.card_le_card_of_injOn (fun u => (env ⟨S, κ⟩ u).lane) ?_ ?_
    · intro u hu
      obtain ⟨_, ⟨i', k'', _, _, he, j', o', ins', hm'⟩, _⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hc, hw, _⟩ := MegaMoeEightGpus.Crew.arrive_meets (K := K) hl X.he he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hc, hw, (env_lane (k := ⟨S, κ⟩) (t := u)).symm, i', k'', j', o', ins', hm', _, _, he⟩
    · intro u hu u' hu' heq
      obtain ⟨_, ⟨_, _, _, _, he, _⟩, _⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨_, ⟨_, _, _, _, he', _⟩, _⟩ := (Finset.mem_filter.mp hu').2
      obtain ⟨hc, hw, _⟩ := MegaMoeEightGpus.Crew.arrive_meets (K := K) hl X.he he
      obtain ⟨hc', hw', _⟩ := MegaMoeEightGpus.Crew.arrive_meets (K := K) hl X.he he'
      have leq := congrArg Fin.val heq
      change (env ⟨S, κ⟩ u).lane.val = (env ⟨S, κ⟩ u').lane.val at leq
      rw [env_lane, env_lane] at leq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact all_arrived (P := Q) (n := 32) (by simp) (by convert h32.trans hq) q

/-- And the instance that its record has read has each lane's offer. -/
theorem all_offered {u : Threads S} {i k j m : Nat} {o : Offer} {ins : Offers} {b : X.E} {r k' sm v}
    (hm : ownAt X.all u i k j = some (.meet ((some u.1.val, .meet u.2.1.val (u.2.2.val / 32) full m) : Loc) o ins))
    (hb : X.H.ev b = .own u r k' (.acc ⟨[((some u.1.val, .meet u.2.1.val (u.2.2.val / 32) full m) : Loc)], .read sm (.wait (.reached 32)) v⟩)) (q : Fin 32) :
    ∃ o', ins q = some o' ∧ ∃ t : Thread ⟨S, u.1⟩, t.1.val = u.2.1.val ∧ t.2.val / 32 = u.2.2.val / 32 ∧ t.2.val % 32 = q.val ∧ ∃ i k j y, ownAt X.all ⟨u.1, t⟩ i k j = some (.meet ((some u.1.val, .meet u.2.1.val (u.2.2.val / 32) full m) : Loc) o' y) ∧ ∃ e z, X.H.ev e = .own ⟨u.1, t⟩ (⟨u.1, t⟩, i) k z := by
  obtain ⟨t, h1, h2, h3, i', k'', j', o', y, h4, h5⟩ := X.all_here hb q
  refine ⟨o', (X.met u i k j _ o ins hm q o').2 ⟨_, i', k'', j', y, h4, Fin.ext ?_⟩, t, h1, h2, h3, i', k'', j', y, h4, h5⟩
  rw [← h3]; exact env_lane (k := ⟨S, u.1⟩) (t := t)
end Run
end Lachesis.MegaMhc
