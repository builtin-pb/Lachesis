import Kernels.GatedDelta.TruthLap

/-! # The turn of a lane is that of its task -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t : Thread k} {n : Nat}

/-- The counter against the maps that have been published. -/
theorem laps (hn : n ≤ (H.runs t).length) {tk bar st e0 s0 sk sk' : Nat} {A1 A2 : List (Nat × Nat)} (c1 : closed A1 [(e0, s0), (st, st + 1)] = true) (c2 : closed A2 [(bar, bar + 1), (sk, sk')] = true)
    (side : ((Nat.blt tk regs && (defsOf tk).all fun q => !inS A1 q && (!inS A2 q || Nat.beq q st)) && !inS A1 0 && !inS A2 0 && !inS A2 5476 && !inS A2 6532 && [5476, 6532].all (fun q => !inS A1 q || Nat.beq q bar) &&
      inS A1 bar && inS A2 st && Tree.published bar && !Nat.beq st bar && !inS A1 (bar + 1) && !inS A2 (st + 1) && (plain (line bar).2 && plain (line st).2) && (defsOf tk).all (fun q => !Nat.beq q bar) && Nat.blt (st + 1) Site.length && Nat.blt (bar + 1) Site.length) = true)
    (enter : ∀ {i r}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc = e0 → (H.st t (i + 1)).pc = s0 → (H.st t (i + 1)).regs tk = some t.1.val ∧ H.turns t (i + 1) = 0)
    (step : ∀ {i r v}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc = st → (H.st t i).regs tk = some v → (H.st t (i + 1)).regs tk = some (v + k.nctas))
    (goes : ∀ {i r}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc = sk → (H.st t (i + 1)).pc ≠ sk') :
    ∀ i ≤ n, (H.st t i).pc < Site.length → (inS A1 (H.st t i).pc = true → (H.st t i).regs tk = some (task k t.1 (H.turns t i))) ∧
      (inS A2 (H.st t i).pc = true → ∃ g, H.turns t i = g + 1 ∧ (H.st t i).regs tk = some (task k t.1 g)) := by
  have T := H.st_tape t
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.blt_eq, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at side
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z0, z1⟩, z2⟩, z3⟩, z4⟩, z5⟩, z7, z8⟩, z9⟩, z10⟩, z11⟩, z12⟩, z13⟩, z14⟩, z15, z16⟩, z17⟩, z18⟩, z19⟩ := side
  have pub : ∀ {p}, Tree.published p = true → p = 5476 ∨ p = 6532 := fun h => by simpa [Tree.published] using h
  have still : ∀ {i}, Tree.published (H.st t i).pc = false → H.turns t (i + 1) = H.turns t i := fun h => by rw [turns, h]; rfl
  intro i
  induction i with
  | zero => intro _ _; rw [T.zero]; exact ⟨fun h => Bool.noConfusion (z2.symm.trans h), fun h => Bool.noConfusion (z3.symm.trans h)⟩
  | succ i ih =>
    intro hi hlt'
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have hlt := T.lt H.setup hr
    obtain ⟨i1, i2⟩ := ih (by omega) hlt
    have w := T.went H.setup hr
    have hg := w.goes.resolve_right fun h => by rw [h, H.setup.length t] at hlt'; omega
    have keep : (H.st t i).pc ∉ defsOf tk → (H.st t (i + 1)).regs tk = (H.st t i).regs tk := fun h => w.keep tk fun hm => h ((defs_iff hlt z0).2 hm)
    constructor
    · intro hI
      rcases closed_in c1 hlt hg hI with h | h
      · have nd : (H.st t i).pc ∉ defsOf tk := fun hd => by have := (z1 _ hd).1; rw [h] at this; cases this
        have np : Tree.published (H.st t i).pc = false := by
          by_contra hp
          have hb : (H.st t i).pc = bar := by
            rcases pub (by simpa using hp) with e | e
            · rw [e] at h ⊢; exact z7.resolve_left (by rw [h]; simp)
            · rw [e] at h ⊢; exact z8.resolve_left (by rw [h]; simp)
          have := T.on' H.setup hr (by rw [hb]; exact z15) hlt'
          rw [this, hb, z13] at hI; cases hI
        rw [keep nd, still np]; exact i1 h
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h
        · obtain ⟨a, b⟩ := enter (by omega) hr h.1 h.2
          rw [a, b]; simp [task]
        · obtain ⟨g, a, b⟩ := i2 (by rw [h.1]; exact z10)
          have np : Tree.published (H.st t i).pc = false := by
            by_contra hp
            rw [h.1] at hp
            rcases pub (by simpa using hp) with e | e
            · rw [← e, z10] at z4; cases z4
            · rw [← e, z10] at z5; cases z5
          rw [still np, a, task_next]; exact step (by omega) hr h.1 b
    · intro hI
      rcases closed_in c2 hlt hg hI with h | h
      · have ns : (H.st t i).pc ≠ st := fun e => by
          have := T.on' H.setup hr (by rw [e]; exact z16) hlt'
          rw [this, e, z14] at hI; cases hI
        have nd : (H.st t i).pc ∉ defsOf tk := fun hd => ns ((z1 _ hd).2.resolve_left (by rw [h]; simp))
        have np : Tree.published (H.st t i).pc = false := by
          by_contra hp
          rcases pub (by simpa using hp) with e | e
          · rw [e, z4] at h; cases h
          · rw [e, z5] at h; cases h
        rw [keep nd, still np]; exact i2 h
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h
        · refine ⟨H.turns t i, by rw [turns, h.1, z11]; rfl, ?_⟩
          rw [keep fun hd => by have := z17 _ hd; rw [h.1, Nat.beq_refl] at this; cases this]
          exact i1 (by rw [h.1]; exact z9)
        · exact (goes (by omega) hr h.1 h.2).elim

theorem turns_none : ∀ {i}, (∀ j < i, Tree.published (H.st t j).pc = false) → H.turns t i = 0
  | 0, _ => rfl
  | i + 1, h => by rw [turns, turns_none fun j hj => h j (by omega), h i (by omega)]; rfl

/-- Register 103 is the block's number till the warps part. -/
theorem block_early (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} (hi : i ≤ n) (hp : (H.st t i).pc < Site.length) (hI : inS [(75, 2156), (3892, 3893), (4600, 4601), (5306, 5306)] (H.st t i).pc = true) :
    (H.st t i).regs 103 = some t.1.val := by
  refine (H.st_tape t).hold H.setup (I := [(75, 2156), (3892, 3893), (4600, 4601), (5306, 5306)]) (X := [(74, 75)]) (by decide +kernel) [103] [] (by decide +kernel) hn (fun f => f 103 = some t.1.val)
    (fun h a => (h 103 (by simp)).trans a) (fun h => by simp [inS] at h) (fun {i r} hi hr hx => ?_) (by simp) hi hp hI
  simp only [List.mem_singleton, Prod.mk.injEq] at hx
  exact step_mov (H := H) (p := 74) (a := 1) rfl hr hx.1 ((known_tiles hn past).get hi.le hx.1 1 rfl (by decide +kernel))

theorem load_laps (hn : n ≤ (H.runs t).length) (past : H.Past t n) :
    ∀ i ≤ n, (H.st t i).pc < Site.length → (inS [(5307, 5476), (6342, 6357)] (H.st t i).pc = true → (H.st t i).regs 103 = some (task k t.1 (H.turns t i))) ∧
      (inS [(5477, 6341)] (H.st t i).pc = true → ∃ g, H.turns t i = g + 1 ∧ (H.st t i).regs 103 = some (task k t.1 g)) := by
  have T := H.st_tape t
  refine laps hn (bar := 5476) (st := 6341) (e0 := 5306) (s0 := 5307) (sk := 5410) (sk' := 6337) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun {i r} hi hr hp hq => ?_) (fun {i r v} hi hr hp hv => ?_) (fun {i r} hi hr hp hq => ?_)
  · refine ⟨((T.went H.setup hr).keep 103 (by rw [hp]; decide +kernel)).trans (block_early hn past hi.le (T.lt H.setup hr) (by rw [hp]; rfl)), turns_none fun j hj => ?_⟩
    by_contra hc
    have hj' : j < i := by
      rcases (show j ≤ i by omega).lt_or_eq with h | rfl
      · exact h
      · rw [hp] at hc; exact absurd rfl hc
    have := left (H := H) (t := t) (I := [(0, 5306)]) (by decide +kernel) (i := j) (j := i) (by
      simp only [Tree.published, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with h | h <;> rw [h] <;> rfl) hj'.le (by omega) (T.lt H.setup hr)
    rw [hp] at this; cases this
  · obtain ⟨v', a, b⟩ := (task_all hn past i hi.le).2 (T.lt H.setup hr) (by rw [hp]; rfl)
    rw [hv, Option.some.injEq] at a; subst a
    exact step_mad hn past (p := 6341) (a := 7225) (b := 7226) rfl rfl rfl (by decide +kernel) hi hr hp hv b
  · obtain ⟨v, -, a, b, c⟩ := load_rows hn past hi.le (T.lt H.setup hr) (by rw [hp]; rfl)
    have := load_goes (H := H) (t := t) hn i hi.le (T.lt H.setup hr) (by rw [hp]; rfl) ⟨v / 32, by omega, by simp only [num, b, Option.getD_some], by simp only [num, c, Option.getD_some]⟩ _ (List.mem_singleton.2 rfl) (by rw [hp]; show inS (spanOf 6500) 5410 = true; decide +kernel)
    have := falls hr hp rfl this
    rw [hq, hp] at this; cases this

theorem out_laps (hn : n ≤ (H.runs t).length) (past : H.Past t n) :
    ∀ i ≤ n, (H.st t i).pc < Site.length → (inS [(6428, 6532), (7500, 7515)] (H.st t i).pc = true → (H.st t i).regs 7308 = some (task k t.1 (H.turns t i))) ∧
      (inS [(6533, 7499)] (H.st t i).pc = true → ∃ g, H.turns t i = g + 1 ∧ (H.st t i).regs 7308 = some (task k t.1 g)) := by
  have T := H.st_tape t
  refine laps hn (bar := 6532) (st := 7499) (e0 := 6427) (s0 := 6428) (sk := 6498) (sk' := 7495) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun {i r} hi hr hp hq => ?_) (fun {i r v} hi hr hp hv => ?_) (fun {i r} hi hr hp hq => ?_)
  · have hw := at_out hn past hi.le (by rw [hp]; rfl)
    refine ⟨step_mov (H := H) (p := 6427) (a := 1) rfl hr hp ((known_tiles hn past).get hi.le hp 1 rfl (by decide +kernel)), turns_none fun j hj => ?_⟩
    by_contra hc
    have hj' : j < i := by
      rcases (show j ≤ i by omega).lt_or_eq with h | rfl
      · exact h
      · rw [hp] at hc; exact absurd rfl hc
    simp only [Tree.published, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with h | h
    · have := at_loader hn past (i := j) (by omega) (by rw [h]; rfl)
      omega
    · have := left (H := H) (t := t) (I := [(0, 6427)]) (by decide +kernel) (i := j) (j := i) (by rw [h]; rfl) hj'.le (by omega) (T.lt H.setup hr)
      rw [hp] at this; cases this
  · obtain ⟨v', a, b⟩ := (task_output hn past i hi.le).2 (T.lt H.setup hr) (by rw [hp]; rfl)
    rw [hv, Option.some.injEq] at a; subst a
    exact step_mad hn past (p := 7499) (a := 8375) (b := 8376) rfl rfl rfl (by decide +kernel) hi hr hp hv b
  · obtain ⟨v, -, a, b, c⟩ := out_rows hn past hi.le (T.lt H.setup hr) (by rw [hp]; rfl)
    have := out_goes (H := H) (t := t) hn i hi.le (T.lt H.setup hr) (by rw [hp]; rfl) ⟨v / 32, by omega, by simp only [num, b, Option.getD_some], by simp only [num, c, Option.getD_some]⟩ _ (List.mem_singleton.2 rfl) (by rw [hp]; show inS (spanOf 7376) 6498 = true; decide +kernel)
    have := falls hr hp rfl this
    rw [hq, hp] at this; cases this

end History
end Lachesis.GatedDelta
