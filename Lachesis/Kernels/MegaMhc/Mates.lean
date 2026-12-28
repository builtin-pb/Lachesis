import Kernels.MegaMhc.Sites

/-! # The lanes of a warp come to its meetings together

Lanes of one warp run the same legs but for what the elected one does more (`Tag.twin`). So two that have met equally often meet at one line next. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The same leg of a warp's elected lane. -/
def Tag.twin : Tag → Tag
  | first w _ => first w true
  | mix _ => mix true
  | mixR _ => mixR 0
  | norm _ => norm true
  | normR _ => normR 0
  | mulK _ q k => mulK true q k
  | mulE _ q l => mulE true q l
  | coef _ l q => coef true l q
  | drain w _ q _ l => drain w true q false l
  | postP g _ q => postP g true q
  | postK g _ q k => postK g true q k
  | postE g _ q _ l => postE g true q false l
  | go 3 1 => go 3 0
  | tok _ b => tok 0 b
  | tokE _ l => tokE true l
  | tick a _ => tick a 0
  | tickEnd _ => tickEnd true
  | t => t
theorem Tag.sites_twin (t : Tag) : t.sites = t.twin.sites := by unfold twin; split <;> rfl

namespace Who
/-- One warp's threads. -/
structure Mate (u v : Who) : Prop where
  late : v.late = u.late
  b : v.b = u.b
  w : v.w = u.w
  tk : v.tk = u.tk
  prm : v.prm = u.prm

/-- How often the legs before the `j`-th have the warp meet. -/
def past (u : Who) (j : Nat) : Nat := match j with
  | 0 => 0
  | j + 1 => past u j + (u.sched j).elim 0 fun x => x.1.sites.length

theorem Mate.symm {u v : Who} (h : Mate u v) : Mate v u := ⟨h.late.symm, h.b.symm, h.w.symm, h.tk.symm, h.prm.symm⟩

theorem past_mono (u : Who) {i j : Nat} (h : i ≤ j) : u.past i ≤ u.past j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem past_in {u : Who} {j j' n n' : Nat} {x x' : Tag × Spot} (h : u.sched j = some x) (h' : u.sched j' = some x') (hn : n < x.1.sites.length) (hn' : n' < x'.1.sites.length) (he : u.past j + n = u.past j' + n') : j = j' ∧ n = n' := by
  have key : ∀ {j j' n n' : Nat} {x : Tag × Spot}, u.sched j = some x → n < x.1.sites.length → u.past j + n = u.past j' + n' → ¬j < j' := by
    intro j j' n n' x h hn he hl
    have h1 := u.past_mono (show j + 1 ≤ j' from hl)
    have h2 : u.past (j + 1) = u.past j + x.1.sites.length := by simp [past, h]
    omega
  have : j = j' := by have := key h hn he; have := key h' hn' he.symm; omega
  subst this; exact ⟨rfl, by omega⟩

theorem twin_turn {u v : Who} (m : Mate u v) (hw : 2 ≤ u.w) (i : Nat) : (u.turn i).1.twin = (v.turn i).1.twin := by
  obtain ⟨late, b, w, l, el, base, tk, prm⟩ := u
  obtain ⟨late', b', w', l', el', base', tk', prm'⟩ := v
  obtain ⟨h1, h2, h3, h4, h5⟩ := m
  dsimp only at h1 h2 h3 h4 h5 hw
  subst h1 h2 h3 h4 h5
  have h0 : ¬w' = 0 := by omega
  have h1 : ¬w' = 1 := by omega
  unfold turn
  simp only [h0, h1, ite_false, show iters ⟨late', b', w', l, el, base, tk', prm'⟩ = iters ⟨late', b', w', l', el', base', tk', prm'⟩ from rfl]
  (repeat' split) <;> rfl

theorem twin_alike {u v : Who} (m : Mate u v) (hw : 2 ≤ u.w) (j : Nat) : (u.sched j).map (·.1.twin) = (v.sched j).map (·.1.twin) := by
  have ht := twin_turn m hw
  obtain ⟨late, b, w, l, el, base, tk, prm⟩ := u
  obtain ⟨late', b', w', l', el', base', tk', prm'⟩ := v
  obtain ⟨h1, h2, h3, h4, h5⟩ := m
  dsimp only at h1 h2 h3 h4 h5 hw
  subst h1 h2 h3 h4 h5
  have h0 : ¬w' = 0 := by omega
  have h1 : ¬w' = 1 := by omega
  have hturns : turns ⟨late', b', w', l, el, base, tk', prm'⟩ = turns ⟨late', b', w', l', el', base', tk', prm'⟩ := by
    unfold turns; simp only [h0, h1, or_self, ite_false]; rfl
  unfold sched
  rw [← hturns]
  split
  · next h7 =>
    simp only [Option.map_some, Option.some.injEq]
    interval_cases j <;> try rfl
    · simp only [early, goes, h0, h1, or_self, ite_false]
      split
      · rfl
      split
      · change Tag.twin (.go 3 (if splits _ = 0 then 2 else _)) = Tag.twin (.go 3 (if splits _ = 0 then 2 else _))
        by_cases hs : splits ⟨late', b', w', l', el', base', tk', prm'⟩ = 0
        · rw [ite_eq_left hs, ite_eq_left (show splits ⟨late', b', w', l, el, base, tk', prm'⟩ = 0 from hs)]
        · rw [ite_eq_right hs, ite_eq_right (show ¬splits ⟨late', b', w', l, el, base, tk', prm'⟩ = 0 from hs)]
          cases el <;> cases el' <;> rfl
      · rfl
  split
  · simp only [Option.map_some, Option.some.injEq]; exact ht _
  · generalize j - 7 - _ = n
    have hfine : ∀ n, fine ⟨late', b', w', l, el, base, tk', prm'⟩ n = fine ⟨late', b', w', l', el', base', tk', prm'⟩ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => unfold fine; rw [ih]; rfl
    have hround : ∀ n, (round ⟨late', b', w', l, el, base, tk', prm'⟩ n).map (·.1.twin) = (round ⟨late', b', w', l', el', base', tk', prm'⟩ n).map (·.1.twin) := by
      intro n
      unfold round
      rw [hfine, hfine, hfine, show good ⟨late', b', w', l, el, base, tk', prm'⟩ = good ⟨late', b', w', l', el', base', tk', prm'⟩ from rfl]
      split
      · split <;> rfl
      split
      · rfl
      split <;> rfl
    have hgate : ∀ n, (gate ⟨late', b', w', l, el, base, tk', prm'⟩ n).map (·.1.twin) = (gate ⟨late', b', w', l', el', base', tk', prm'⟩ n).map (·.1.twin) := by
      intro n
      cases n with
      | zero =>
        simp only [gate, Option.map_some, Option.some.injEq]
        change Tag.twin (if tasks ⟨late', b', w', l', el', base', tk', prm'⟩ ≤ 4 * b' then _ else _) = _
        split <;> rfl
      | succ n =>
        simp only [gate]
        change Option.map _ (if tasks ⟨late', b', w', l', el', base', tk', prm'⟩ ≤ 4 * b' then _ else _) = _
        split
        · split <;> rfl
        · exact hround n
    unfold tail
    dsimp only
    split
    · split
      · split <;> rfl
      · split <;> rfl
    split
    · split
      · rfl
      · exact hgate _
    · exact hgate _

theorem sites_alike {u v : Who} (m : Mate u v) (hw : 2 ≤ u.w) (j : Nat) : (u.sched j).map (·.1.sites) = (v.sched j).map (·.1.sites) := by
  have := congrArg (Option.map Tag.sites) (twin_alike m hw j)
  rw [Option.map_map, Option.map_map] at this
  simpa only [Function.comp_def, ← Tag.sites_twin] using this

theorem past_alike {u v : Who} (m : Mate u v) (hw : 2 ≤ u.w) (j : Nat) : u.past j = v.past j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have := sites_alike m hw j
    unfold past
    rw [ih]; congr 1
    revert this
    cases u.sched j <;> cases v.sched j <;> simp +contextual

/-- What a warp of IO's or Fn's comes to, whichever its lanes do. -/
def few (w : Nat) : List Nat := if w = 0 then [12, 58, 462, 469, 1276, 1335, 4179] else [12, 28, 462, 469, 1340, 1392, 4179]

theorem sites_few {u : Who} (hw : u.w < 2) : ∀ {j : Nat} {x : Tag × Spot}, u.sched j = some x → ∀ {n p : Nat}, x.1.sites[n]? = some p → (few u.w)[u.past j + n]? = some p := by
  have step : ∀ {j : Nat} {x : Tag × Spot}, u.sched j = some x → u.past (j + 1) = u.past j + x.1.sites.length := fun h => by simp [past, h]
  have hr : u.w = 0 ∨ u.w = 1 := by omega
  have ht : u.turns = if u.el then u.splits else 0 := by unfold turns; rw [ite_eq_left hr]
  have hp : u.past 6 = 2 := by
    simp only [past, sched, early]; rcases hr with h | h <;> simp [h, Tag.sites]
  have hg : u.sched 6 = some (u.goes, u.start) := rfl
  have h7 : u.past 7 = if u.turns = 0 then 6 else 5 := by
    rw [step hg, hp, ht]
    unfold goes
    rw [ite_eq_left hr]
    rcases hr with h | h <;> rw [h] <;> cases u.el <;> by_cases h0 : u.splits = 0 <;> simp [Tag.sites, h0]
  have hturn : ∀ i < u.turns, ∃ s, u.sched (7 + i) = some (if u.w = 0 then .res (i % 2) (decide (i + 1 = u.turns)) else .fn (decide (i + 1 = u.turns)), s) := fun i hi => by
    refine ⟨u.split i, (sched_turn hi).trans (congrArg some ?_)⟩
    have : u.splits = u.turns := by rw [ht]; split <;> [rfl; (rw [ht] at hi; simp_all)]
    unfold turn last
    rw [this]
    rcases hr with h | h <;> simp [h]
  have hmid : ∀ i < u.turns, u.past (7 + i) = 5 := by
    intro i hi
    induction i with
    | zero => rw [Nat.add_zero, h7, ite_eq_right (by omega)]
    | succ i ih =>
      obtain ⟨s, hs⟩ := hturn i (by omega)
      rw [← Nat.add_assoc, step hs, ih (by omega), show decide (i + 1 = u.turns) = false from decide_eq_false (by omega)]
      split <;> rfl
  have hend : u.past (7 + u.turns) = 6 := by
    by_cases h0 : u.turns = 0
    · rw [h0, Nat.add_zero, h7, ite_eq_left h0]
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
      obtain ⟨s, hs⟩ := hturn i (by omega)
      rw [show 7 + u.turns = 7 + i + 1 by omega, step hs, hmid i (by omega), show decide (i + 1 = u.turns) = true from decide_eq_true (by omega)]
      split <;> rfl
  intro j x hx n p hn
  by_cases h1 : j < 6
  · have : j = 1 ∨ x.1.sites = [] := by
      rw [show u.sched j = some (u.early j, u.start) from ite_eq_left (by omega)] at hx; cases hx
      interval_cases j <;> first | exact .inl rfl | exact .inr rfl
    rcases this with rfl | h
    · cases hx
      rw [show u.past 1 = 0 from rfl, Nat.zero_add]
      change (Tag.first (min u.w 4) (if u.w < 3 then u.el else true)).sites[n]? = _ at hn
      unfold few
      rcases hr with h | h <;> rw [h] at hn ⊢ <;> rcases n with _ | _ | n <;> simp [Tag.sites] at hn ⊢ <;> exact hn
    · rw [h] at hn; cases hn
  by_cases h2 : j = 6
  · subst h2
    cases hg.symm.trans hx
    rw [hp]
    unfold goes at hn; rw [ite_eq_left hr] at hn
    unfold few
    rcases hr with h | h <;> rw [h] at hn ⊢ <;> cases he : u.el <;> by_cases h0 : u.splits = 0 <;> simp [Tag.sites, h0, he] at hn ⊢ <;> rcases n with _ | _ | _ | _ | n <;> (try simp at hn ⊢) <;> exact hn
  obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
  by_cases h3 : i < u.turns
  · obtain ⟨s, hs⟩ := hturn i h3
    cases hs.symm.trans hx
    rw [hmid i h3]
    dsimp only at hn
    unfold few
    rcases hr with h | h <;> simp only [h, Nat.one_ne_zero, ite_true, ite_false, Tag.sites] at hn ⊢ <;> cases hd : decide (i + 1 = u.turns) <;> rw [hd] at hn <;> rcases n with _ | n <;> simp at hn ⊢ <;> exact hn
  · obtain ⟨m, rfl⟩ : ∃ m, i = u.turns + m := ⟨i - u.turns, by omega⟩
    rw [← Nat.add_assoc, sched_tail] at hx
    unfold tail at hx
    rw [ite_eq_left (by omega)] at hx
    split at hx
    · next h0 =>
      subst h0; cases hx
      rw [Nat.add_zero, hend]
      rw [ite_eq_right (by omega)] at hn
      unfold few
      rcases hr with h | h <;> simp only [h, Nat.one_ne_zero, ite_true, ite_false] <;> rcases n with _ | n <;> simp [Tag.sites] at hn ⊢ <;> exact hn
    · split at hx <;> cases hx
      cases hn

/-- **Lanes of a warp that have met equally often meet at one line.** -/
theorem one_site {u v : Who} (m : Mate u v) {j j' n n' p p' : Nat} {x x' : Tag × Spot} (h : u.sched j = some x) (h' : v.sched j' = some x') (hn : x.1.sites[n]? = some p) (hn' : x'.1.sites[n']? = some p')
    (he : u.past j + n = v.past j' + n') : p = p' := by
  by_cases hw : u.w < 2
  · have h1 := sites_few hw h hn
    have h2 := sites_few (m.w ▸ hw) h' hn'
    rw [m.w, ← he, h1] at h2; exact Option.some.inj h2
  · have hs := sites_alike m (by omega) j
    rw [h] at hs
    obtain ⟨y, hy, hs⟩ := Option.map_eq_some_iff.1 hs.symm
    rw [past_alike m (by omega)] at he
    obtain ⟨rfl, rfl⟩ := past_in hy h' (hs ▸ (List.getElem?_eq_some_iff.1 hn).1) (List.getElem?_eq_some_iff.1 hn').1 he
    cases hy.symm.trans h'
    rw [hs, hn] at hn'; exact Option.some.inj hn'
theorem turns_alike (m : Mate u v) (hw : 2 ≤ u.w) : u.turns = v.turns := by
  obtain ⟨late, b, w, l, el, base, tk, prm⟩ := u
  obtain ⟨late', b', w', l', el', base', tk', prm'⟩ := v
  obtain ⟨h1, h2, h3, h4, h5⟩ := m
  dsimp only at h1 h2 h3 h4 h5 hw
  subst h1 h2 h3 h4 h5
  unfold turns; simp only [show ¬w' = 0 by omega, show ¬w' = 1 by omega, or_self, ite_false]; rfl
end Who
end Lachesis.MegaMhc
