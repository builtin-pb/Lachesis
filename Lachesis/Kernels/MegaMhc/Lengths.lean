import Kernels.MegaMhc.Lasts
import Kernels.MegaMhc.Stored

/-! # No thread runs for ever

A leg has at most 4186 steps, a role's loop is as long as the sizes say, and a warp of Norm draws no more tickets than its block has (`Ways.draws_few`), so one number bounds the length of every thread's run (`bounded`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem legs_short : (Tag.all.all fun t => Nat.ble t.log.len 4186) = true := by decide +kernel

theorem Who.turns_le {u : Who} (f : u.Fits) : u.turns ≤ 2 ^ 60 := by
  have h1 := Who.splits_le f
  have h2 := f.iters
  have h3 : u.tokens ≤ 2 ^ 21 := by have := f.rows; unfold Who.tokens; omega
  have h4 : (u.iters + 1) * u.tokens ≤ 2 ^ 31 * 2 ^ 21 := Nat.mul_le_mul h2.2 h3
  unfold Who.turns
  repeat' split
  all_goals omega

section
variable {S : Launches} {X : Run S} {v : Threads S} {i j : Nat} {x : Tag × Spot}

theorem Ways.base_le (W : Ways X) : ∀ {j : Nat} {x : Tag × Spot}, W.tag v j = some x → W.base v j ≤ j * 4186
  | 0, _, _ => by change Route.base _ 0 ≤ _; simp [Route.base]
  | j + 1, x, h => by
    obtain ⟨y, hy⟩ := W.tag_whole v h (Nat.le_succ j)
    have h1 := W.base_le hy
    have h2 := List.all_eq_true.1 legs_short _ (Tag.mem_all _ (W.tag_ok v hy))
    rw [Nat.ble_eq] at h2
    rw [W.base_next v hy]; omega

/-- A thread is in one of its first legs. -/
theorem Ways.tag_le (W : Ways X) (hy : W.tag v j = some x) (hi : W.base v j ≤ (X.all v).length) (hh : X.Here v (X.all v).length) : j ≤ 2 ^ 61 := by
  by_contra hj
  have ht := Who.turns_le (W.fits v)
  have hs := W.skip_le v
  have hx : (W.who v).sched (j + (W.who v).skip) = some x := hy
  obtain ⟨q, hq⟩ : ∃ q, j + (W.who v).skip = 7 + (W.who v).turns + q := ⟨j + (W.who v).skip - 7 - (W.who v).turns, by omega⟩
  have hx' := hx
  rw [hq, Who.sched_tail] at hx'
  have hk : (W.who v).ticks ∧ ¬(W.who v).tasks ≤ 4 * (W.who v).b := by
    have hw := (W.fits v).w
    unfold Who.tail at hx'
    split at hx'
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hx'; cases hx'
    rename_i hr
    refine ⟨by unfold Who.ticks; omega, fun hb => ?_⟩
    have none_ : ∀ n, 1 < n → (W.who v).gate n = none := fun n hn => by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Who.gate, ite_eq_left hb]; rw [ite_eq_right (by omega)]
    split at hx'
    · rw [ite_eq_right (by omega), none_ _ (by omega)] at hx'; cases hx'
    · rw [none_ _ (by omega)] at hx'; cases hx'
  obtain ⟨n, hn, hbig⟩ : ∃ n, j + (W.who v).skip = (W.who v).tickAt n ∧ 2 ^ 22 < n := by
    refine ⟨j + (W.who v).skip - (W.who v).tickAt 0, ?_, ?_⟩ <;> unfold Who.tickAt <;> split <;> omega
  have fine : (W.who v).fine (n - 2) = true := by
    rw [hn, Who.sched_ticket hk.1 hk.2] at hx
    unfold Who.round at hx
    split at hx
    · rename_i h; exact Who.fine_le (Nat.sub_le _ _) h
    split at hx
    · rename_i h; exact Who.fine_le (by omega) h
    split at hx
    · rename_i h; exact h
    · cases hx
  have hears : ∀ m < n - 2, W.Hears v m := fun m hm => by
    have h1 := Who.sched_ticket hk.1 hk.2 m
    unfold Who.round at h1
    rw [ite_eq_left (Who.fine_le hm.le fine)] at h1
    obtain ⟨j', hj', hlt⟩ : ∃ j', j' + (W.who v).skip = (W.who v).tickAt m ∧ j' < j := ⟨(W.who v).tickAt m - (W.who v).skip, by unfold Who.tickAt; omega, by unfold Who.tickAt at hn ⊢; omega⟩
    rw [← hj'] at h1
    change W.tag v j' = _ at h1
    have h2 := W.base_lt v h1 hlt
    have h3 := W.base_next v h1
    refine ⟨_, j', _, le_rfl, hh, h1, by dsimp only; split <;> rfl, hj', ?_⟩
    have h4 := ticket_long_of (W.tag_ok v h1) (by dsimp only; split <;> rfl)
    generalize (Tag.draws _) = d at *
    cases d <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  have few := W.draws_few v.1 v.2.1
  have : (Finset.range (n - 2)).card ≤ (Finset.range (W.drawers v.1 v.2.1).card).card := by
    refine Finset.card_le_card_of_injOn (W.who v).tk (fun m hm => ?_) fun m hm m' hm' e => ?_
    · obtain ⟨u, d, -, -, -, h⟩ := W.ticket (hears m (Finset.mem_range.1 hm))
      exact Finset.mem_coe.2 (Finset.mem_range.2 h)
    · exact (W.ticket_one (hears m (Finset.mem_range.1 hm)) (hears m' (Finset.mem_range.1 hm')) rfl rfl e).2
  rw [Finset.card_range, Finset.card_range] at this
  omega
end

/-- **One number bounds every thread's run**, of any admitted execution, complete or not. -/
theorem bounded {S : Launches} (h : Hosted S) : ∀ runs, S.prog.Issued runs → ∀ (E : Type) (G : Exec (sid S) E), S.prog.Executes runs G → G.Admitted → ∀ t, (runs t).length ≤ 2 ^ 75 := by
  intro runs hi E G he ha t
  let X := Run.of h hi he ha
  change (X.all t).length ≤ _
  have hh : X.Here t (X.all t).length := fun i' _ k j z hz => he.own_event hz
  by_contra hl
  obtain ⟨j, x, o, hy, ho, hs⟩ := X.ways.find t (i := (X.all t).length - 1) (by omega) (X.ways.paid t _ (by omega) (hh.mono (by omega)))
  have h1 := X.ways.tag_le hy (by omega) hh
  have h2 := X.ways.base_le hy
  have h3 := List.all_eq_true.1 legs_short _ (Tag.mem_all _ (X.ways.tag_ok t hy))
  rw [Nat.ble_eq] at h3
  omega
end Lachesis.MegaMhc
