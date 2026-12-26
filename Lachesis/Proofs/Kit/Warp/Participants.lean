import Proofs.Kit.Warp.Count

/-! Lane contributors and supplier presence at returned waits. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- **A warp's launched lanes**: lane `q` of `t`'s warp is launched where its CTA has the thread. -/
theorem lane_launched {t : Fin ℓ.nctas × Fin ℓ.nthreads} (q : Fin 32) :
    ((ℓ.prog d).env t).lanes.testBit q ↔ (t.2 : Nat) / 32 * 32 + q < ℓ.nthreads := by
  change (ℓ.env d t.1 t.2).lanes.testBit q ↔ _
  have h32 : ((List.range 32).filter fun k => decide (t.2.val / 32 * 32 + k < ℓ.nthreads)) =
      (List.range 32).filter fun k => decide (k < ℓ.nthreads - t.2.val / 32 * 32) :=
    List.filter_congr fun k _ => by simp only [decide_eq_decide]; omega
  have := q.isLt
  rw [KLaunch.env_lanes, h32, range_filter_lt, sum_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

/-- A thread's lane is launched in its warp. -/
theorem launched {t u : Fin ℓ.nctas × Fin ℓ.nthreads} (hw : (u.2 : Nat) / 32 = t.2 / 32) :
    ((ℓ.prog d).env t).lanes.testBit ((ℓ.prog d).env u).lane :=
  (lane_launched _).2 (by have := u.2.isLt; change _ + u.2.val % 32 < _; omega)

/-- A rendezvous wait at a meeting word is of a lane of its warp. -/
theorem wait_warp (hd : Apart ℓ d) (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hx : (ℓ.prog d).ExecutesUpTo runs G) {c w μ m n : Nat} {b : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {r k sem v}
    (hb : G.ev b = .own t r k (.acc ⟨[.meet c w μ m], .read sem (.wait (.reached n)) v⟩)) :
    (t.1 : Nat) = c ∧ (t.2 : Nat) / 32 = w := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn hb
  obtain ⟨r, s0, _, hv, hr⟩ := ownAt_step hd hL hj (by simp)
  obtain ⟨_, _, _, _, _, -, h, -⟩ := meet_word no_meet hv ((hr (by simp)).1 hj) (List.mem_singleton_self _)
  exact ⟨h.1, h.2.1⟩

/-- Every launched lane that the word's membermask names has an arrival at or before the wait's source, beside its meeting. -/
theorem lane_joined (hd : Apart ℓ d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {c w μ m : Nat} {b : E} {t r k sem v}
    (hb : G.ev b = .own t r k (.acc ⟨[.meet c w μ m], .read sem (.wait (.reached (((ℓ.prog d).env t).peers μ))) v⟩))
    {q : Fin 32} (hq : ((ℓ.prog d).env t).lanes.testBit q) (hμ : μ.testBit q) :
    ∃ z, G.Arrival (.meet c w μ m) z ∧ G.rf z (.meet c w μ m) b ∧
      ∃ u, ((ℓ.prog d).env u).lane = q ∧ ∃ a, Joined runs G (.meet c w μ m) u a ∧ (a = z ∨ G.co a z) := by
  classical
  obtain ⟨rfl, rfl⟩ := wait_warp hd hL hx hb
  have hC := meet_counted hd hL hx t.1 (t.2 / 32) μ m
  let A := (Exec.Counted.finite hx (.meet t.1 (t.2 / 32) μ m)).toFinset
  have hA : ∀ a, a ∈ A ↔ G.Arrival (.meet t.1 (t.2 / 32) μ m) a := by simp [A]
  let S : Finset (Fin 32) := Finset.univ.filter fun q => ((ℓ.prog d).env t).lanes.testBit q ∧ μ.testBit q
  have hS : ((ℓ.prog d).env t).peers μ = S.card := by
    rw [Env.peers, Env.mates, ← List.toFinset_card_of_nodup ((List.nodup_finRange 32).filter _)]
    exact congrArg _ (by ext; simp [S])
  have hqS : q ∈ S := by simp [S, hq, hμ]
  obtain ⟨z, hz, hrf, hans⟩ := hC.source ha hA (hS ▸ Finset.card_pos.2 ⟨q, hqS⟩) hb
  let P := fun u => ∃ a, Joined runs G (.meet t.1 (t.2 / 32) μ m) u a ∧ (a = z ∨ G.co a z)
  have hn : S.card ≤ (Finset.univ.filter P).card := by
    rw [← hS]
    convert wait_lanes hd hL hx hcov ha hA hz hans fun u h1 h2 => ?_
    have : ((ℓ.prog d).env u).lanes = ((ℓ.prog d).env t).lanes := by
      change (ℓ.env d u.1 u.2).lanes = (ℓ.env d t.1 t.2).lanes
      rw [KLaunch.env_lanes, KLaunch.env_lanes, h2]
    simp [Env.peers, Env.mates, this]
  have meets {u} (hu : u ∈ Finset.univ.filter P) :
      (u.1 : Nat) = t.1 ∧ (u.2 : Nat) / 32 = t.2 / 32 ∧ ((ℓ.prog d).env u).lane ∈ S := by
    obtain ⟨_, ⟨_, _, _, _, he, _, _, _, hm⟩, -⟩ := (Finset.mem_filter.1 hu).2
    obtain ⟨h1, h2, -⟩ := arrive_meets hd hL hx he
    exact ⟨h1, h2, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨launched h2, meet_named hL hm⟩⟩
  have himg : (Finset.univ.filter P).image (fun u => ((ℓ.prog d).env u).lane) = S := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun u hu => (meets hu).2.2) ?_
    rwa [Finset.card_image_of_injOn]
    intro u hu u' hu' heq
    obtain ⟨h1, h2, -⟩ := meets hu
    obtain ⟨h1', h2', -⟩ := meets hu'
    have hl : (u.2 : Nat) % 32 = (u'.2 : Nat) % 32 := congrArg Fin.val heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨u, hu, hl⟩ := Finset.mem_image.1 (himg ▸ hqS)
  exact ⟨z, (hA z).1 hz, hrf, u, hl, (Finset.mem_filter.1 hu).2⟩

theorem joined (hd : Apart ℓ d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {c w μ m : Nat} {b : E} {t r k sem v}
    (hb : G.ev b = .own t r k (.acc ⟨[.meet c w μ m], .read sem (.wait (.reached (((ℓ.prog d).env t).peers μ))) v⟩))
    {u : Fin ℓ.nctas × Fin ℓ.nthreads} (hc : (u.1 : Nat) = c) (hw' : u.2.val / 32 = w)
    (hμ : μ.testBit ((ℓ.prog d).env u).lane) :
    ∃ z, G.Arrival (.meet c w μ m) z ∧ G.rf z (.meet c w μ m) b ∧
      ∃ a, Joined runs G (.meet c w μ m) u a ∧ (a = z ∨ G.co a z) := by
  obtain ⟨z, hz, hrf, u', hu', a, hJ, hco⟩ := lane_joined hd hL hx hcov ha hb
    (launched (hw'.trans (wait_warp hd hL hx hb).2.symm)) hμ
  obtain ⟨_, _, _, _, he, _⟩ := id hJ
  obtain ⟨h1, h2, -⟩ := arrive_meets hd hL hx he
  have hl : (u'.2 : Nat) % 32 = (u.2 : Nat) % 32 := congrArg Fin.val hu'
  obtain rfl : u' = u := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨z, hz, hrf, a, hJ, hco⟩

/-- A returned rendezvous wait has every launched supplier its membermask names, even in the admitted restriction of a stall. -/
theorem instance_full (hd : Apart ℓ d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (hm : (ℓ.prog d).Met runs)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j c w μ m : Nat} {o : Offer} {ins : Offers} {b : E} {r k' sem v}
    (h : ownAt runs t i k j = some (.meet (.meet c w μ m) o ins))
    (hb : G.ev b = .own t r k' (.acc ⟨[.meet c w μ m], .read sem (.wait (.reached (((ℓ.prog d).env t).peers μ))) v⟩)) :
    ∀ q : Fin 32, ((ℓ.prog d).env t).lanes.testBit q → μ.testBit q → (ins q).isSome := by
  intro q hq hμ
  obtain ⟨_, _, _, u, hl, _, ⟨i', k'', _, _, _, j', o', ins', h'⟩, _⟩ := lane_joined hd hL hx hcov ha hb hq hμ
  exact Option.isSome_iff_exists.2 ⟨o', (hm t i k j _ o ins h q o').2 ⟨u, i', k'', j', ins', h', hl⟩⟩

end Lachesis.Warp
