import Kernels.MegaMhc.Heard
import Kernels.MegaMhc.Muster

/-! # How often a thread has met, and what it is told

`Run.guide` says of each thread of a run which route it is to keep to: a ticket is what lane 0 offers at the meeting where it is heard, the block's first column what the allocation has written. A thread's count of meetings is its route's as far as it has kept to it (`Guide.count`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

namespace Who
/-- How often a warp of Norm has met before its first ticket. -/
def dawn (u : Who) : Nat := u.past (7 + u.turns + if u.w < 12 then 2 else 1)

theorem past_6 (u : Who) : u.past 6 = if u.w < 4 then 2 else 1 := by
  simp only [past, sched, early]
  by_cases h : u.w < 4
  · rw [ite_eq_left h, show min u.w 4 = u.w by omega]
    obtain h | h | h | h : u.w = 0 ∨ u.w = 1 ∨ u.w = 2 ∨ u.w = 3 := by omega
    all_goals rw [h]; rfl
  · rw [ite_eq_right h, show min u.w 4 = 4 by omega]; rfl

/-- The legs before the first ticket are the same whatever the tickets are. -/
theorem dawn_free (u : Who) (tk : Nat → Nat) : ({ u with tk := tk } : Who).dawn = u.dawn := by
  have hs : ∀ j < 7 + u.turns + if u.w < 12 then 2 else 1, ({ u with tk := tk } : Who).sched j = u.sched j := by
    intro j hj
    unfold sched
    change (if j < 7 then _ else if j - 7 < u.turns then _ else _) = _
    split
    · rfl
    split
    · rfl
    · unfold tail
      dsimp only
      split
      · rfl
      split
      · next h1 h2 =>
        rw [ite_eq_left h2] at hj
        split
        · next h3 => rw [ite_eq_left (show j - 7 - u.turns = 0 from h3)]; rfl
        · next h3 =>
          rw [ite_eq_right (show ¬j - 7 - u.turns = 0 from h3)]
          change Who.gate _ (j - 7 - u.turns - 1) = _
          rw [show j - 7 - u.turns - 1 = 0 by omega]; rfl
      · next h1 h2 =>
        rw [ite_eq_right h2] at hj
        change Who.gate _ (j - 7 - u.turns) = _
        rw [show j - 7 - u.turns = 0 by omega]; rfl
  have hp : ∀ j ≤ 7 + u.turns + (if u.w < 12 then 2 else 1), ({ u with tk := tk } : Who).past j = u.past j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => unfold past; rw [ih (by omega), hs j (by omega)]
  exact hp _ (Nat.le_refl _)

/-- **The `n`-th ticket is heard at the meeting `3 n` after the first.** -/
theorem tick_at {u : Who} {j : Nat} {x : Tag × Spot} (hx : u.sched j = some x) (ht : x.1.sites.head? = some 3911) : 4 ≤ u.w ∧ ∃ n, x.2.tk = u.tk n ∧ u.past j = u.dawn + 3 * n := by
  have no : ∀ {t : Tag}, t.sites.head? = some 3911 → (∃ p c, t = .tick p c) ∨ ∃ z, t = .tickEnd z := by
    intro t h
    cases t with
    | tick p c => exact .inl ⟨p, c, rfl⟩
    | tickEnd z => exact .inr ⟨z, rfl⟩
    | _ => exfalso; revert h; simp only [Tag.sites]; first | (simp; done) | (split <;> simp; done) | (split <;> first | (simp; done) | (split <;> simp; done)) | (rename Bool => b; cases b <;> simp)
  replace ht := no ht
  have hw : ¬(u.w < 4 ∨ 12 ≤ u.w ∧ u.w < 20) ∧ 7 + u.turns + (if u.w < 12 then 2 else 1) ≤ j := by
    unfold sched at hx
    split at hx
    · next h7 => 
      cases hx
      exfalso
      interval_cases j <;> simp [early] at ht
      unfold goes at ht
      (repeat' split at ht) <;> simp at ht
    split at hx
    · cases hx
      exfalso
      unfold turn at ht
      (repeat' split at ht) <;> simp at ht
      (repeat' split at ht) <;> simp at ht
    · next h7 ht' =>
      unfold tail at hx
      split at hx
      · exfalso; (repeat' split at hx) <;> cases hx <;> simp at ht
      · next h1 =>
        refine ⟨h1, ?_⟩
        have hg : ∀ {y}, u.gate 0 = some y → ¬((∃ p c, y.1 = .tick p c) ∨ ∃ z, y.1 = .tickEnd z) := by
          intro y hy h; cases hy; dsimp only at h; split at h <;> simp at h
        split at hx
        · next h2 =>
          split at hx
          · cases hx; simp at ht
          · rw [ite_eq_left h2]
            by_contra h3
            rw [show j - 7 - u.turns - 1 = 0 by omega] at hx
            exact hg hx ht
        · next h2 =>
          rw [ite_eq_right h2]
          by_contra h3
          rw [show j - 7 - u.turns = 0 by omega] at hx
          exact hg hx ht
  obtain ⟨hw, hj⟩ := hw
  obtain ⟨n, rfl⟩ : ∃ n, j = 7 + u.turns + (if u.w < 12 then 2 else 1) + n := ⟨_, (Nat.add_sub_cancel' hj).symm⟩
  have hs : ∀ i, u.sched (7 + u.turns + (if u.w < 12 then 2 else 1) + i) = u.gate (i + 1) := by
    intro i
    rw [Nat.add_assoc, sched_tail]
    unfold tail
    rw [ite_eq_right hw]
    split
    · rw [ite_eq_right (by omega), show 2 + i - 1 = i + 1 by omega]
    · rw [Nat.add_comm 1 i]
  rw [hs] at hx
  simp only [gate] at hx
  split at hx
  · split at hx <;> cases hx; simp at ht
  next hT =>
  have hf : u.fine n = true := by
    by_contra h
    unfold round at hx
    rw [ite_eq_right h] at hx
    (repeat' split at hx) <;> cases hx <;> simp at ht
  refine ⟨by omega, n, by unfold round at hx; rw [ite_eq_left hf] at hx; cases hx; rfl, ?_⟩
  clear hx ht
  have go : ∀ i ≤ n, u.past (7 + u.turns + (if u.w < 12 then 2 else 1) + i) = u.dawn + 3 * i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hfi : ∀ m i, i + m = n → u.fine i = true := by
        intro m
        induction m with
        | zero => rintro i rfl; exact hf
        | succ m ih => intro i hi; have := ih (i + 1) (by omega); unfold fine at this; exact (Bool.and_eq_true_iff.1 this).1
      have h1 := hfi (n - i) i (by omega)
      have h2 := hfi (n - (i + 1)) (i + 1) (by omega)
      unfold fine at h2
      have h3 := (Bool.and_eq_true_iff.1 h2).2
      rw [← Nat.add_assoc]
      unfold past
      rw [ih (by omega), hs]
      simp only [gate]
      rw [ite_eq_right hT]
      unfold round
      rw [ite_eq_left h1, ite_eq_left h3]
      change _ + 3 = _
      omega
  exact go n (Nat.le_refl _)
end Who

/-! ## Who the threads of a run are -/

section
variable {S : Launches} (X : Run S)

/-- The number that lane 0 of a warp offers at its `n`-th meeting. -/
noncomputable def Run.told (κ : Fin S.launches.length) (c w n : Nat) : Nat :=
  open Classical in if h : ∃ o : Offer, ∃ t' i' k' j' y, ownAt X.all t' i' k' j' = some (.meet ((some κ.val, .meet c w full n) : Loc) o y) ∧ (S.prog.env t').lane = 0 then h.choose.arg else 0

/-- That a block's columns begin at `32 b`, as its warp 3 has written. -/
def Run.Stored (κ : Fin S.launches.length) (c b : Nat) : Prop :=
  b + 8 ≤ 16 ∧ ∃ u : Threads S, u.1 = κ ∧ u.2.1.val = c ∧ ∃ i k j, ownAt X.all u i k j = some (.acc ⟨smw ⟨S, κ⟩ c 226584 4, .write .weak (32 * b)⟩)

noncomputable def Run.first (κ : Fin S.launches.length) (c : Nat) : Nat := open Classical in if h : ∃ b, X.Stored κ c b then 32 * h.choose else 0

/-- What the lanes of a warp have in common, and lane 0. -/
noncomputable def Run.crew (κ : Fin S.launches.length) (c w : Nat) : Who :=
  ⟨decide (κ.val ≠ 0), c, w, 0, true, X.first κ c, fun _ => 0, fun v => MegaMhc.given ⟨S, κ⟩ (parAt v) (parSize v)⟩

noncomputable def Run.who (u : Threads S) : Who :=
  { X.crew u.1 u.2.1 (u.2.2 / 32) with
    l := u.2.2 % 32
    el := decide ((Job.ℓ ⟨S, u.1⟩).leader u.2.1 (u.2.2 / 32) full % 32 = u.2.2 % 32)
    tk := fun n => X.told u.1 u.2.1 (u.2.2 / 32) ((X.crew u.1 u.2.1 (u.2.2 / 32)).dawn + 3 * n) }

theorem Run.first_le (κ : Fin S.launches.length) (c : Nat) : X.first κ c ≤ 256 := by
  unfold first; split
  · next h => have := h.choose_spec.1; omega
  · omega

noncomputable def Run.guide : Guide X where
  who := X.who
  st u := (X.tape u).choose
  tape u := (X.tape u).choose_spec
  fits u := by
    have H := X.setup u.1
    exact ⟨H.cta u.2, by have := H.tid u.2; change u.2.2.val / 32 < 24; omega, Nat.mod_lt _ (by decide), H.tokens, H.given_iters⟩
  isLate _ := rfl
  isB _ := rfl
  isW _ := rfl
  isL _ := rfl
  isEl _ := rfl
  isPrm _ _ := rfl
  based u := X.first_le _ _
  bases κ t t' h := by simp only [who, crew, h]
  tks κ t t' h h' := by simp only [who, h, h']
end

/-! ## The count -/

namespace Guide
variable {S : Launches} {X : Run S} (W : Guide X) (u : Threads S)

theorem tag_ok {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) : x.1.ok = true := Who.okay (W.fits u) h

theorem next {i : Nat} (hi : i < (X.all u).length) : Next (S.prog.env u) (W.st u i) (X.all u)[i] (W.st u (i + 1)) := (W.tape u).next (List.getElem?_eq_getElem hi)

/-- What a thread does at a step of a leg to its count. -/
theorem met_step {j o : Nat} {x : Tag × Spot} (h : W.tag u j = some x) (ho : o < x.1.log.len) (hi : W.base u j + o < (X.all u).length) (hp : W.Paid u (W.base u j + o)) :
    (W.st u (W.base u j + (o + 1))).meets + x.1.met o = (W.st u (W.base u j + o)).meets + x.1.met (o + 1) := by
  have K := W.leg u h (m := o) (by omega) hp
  have hn := W.next u hi
  by_cases hs : ∃ it ∈ x.1.stops, it.o = o
  · obtain ⟨it, h1, rfl⟩ := hs
    have h2 := (List.mem_filter.1 h1).1
    have hI := K.item it h2 (Nat.le_refl _) hi
    have := (Item.meets_ok (X.setup u.1) ((x.1.stops_eq (W.tag_ok u h)).2.2 it h1) hI (W.coded u) hn ((W.val_low u h rfl).trans (W.isW u)) (fun _ => by rw [W.val_low u h rfl]; exact W.based u)).1
    rw [(x.1.site_at (W.tag_ok u h) h1).2, ← Nat.add_assoc, this]; omega
  · rw [x.1.met_quiet fun it h1 h2 => hs ⟨it, h1, h2⟩]
    suffices e : (W.st u (W.base u j + o + 1)).meets = (W.st u (W.base u j + o)).meets by rw [← Nat.add_assoc, e]
    by_cases hq : ∃ it ∈ x.1.log.items, it.o = o
    · obtain ⟨it, h1, rfl⟩ := hq
      have hI := K.item it h1 (Nat.le_refl _) hi
      obtain ⟨l, hl⟩ := next_line hn
      have hc := (W.coded u _ _ hl).1
      refine (quiet_meets hn hl ?_).1
      rw [hc, hI.pc]
      have : it.stop = false := by
        rw [← Bool.not_eq_true]; exact fun h2 => hs ⟨it, List.mem_filter.2 ⟨h1, h2⟩, rfl⟩
      simpa [Item.stop] using this
    · have := K.quiet o (Nat.zero_le _) ho (Nat.le_refl _) hi fun it h1 h2 => hq ⟨it, h1, h2⟩
      rw [List.getElem?_eq_getElem hi] at this
      have e := (Warp.next_meets hn).1
      rw [Option.some.inj this] at e
      rw [e, ite_eq_right]; · rfl
      rintro ⟨_, _, _, k, j, h⟩; simp at h

theorem met_leg {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) (h0 : (W.st u (W.base u j)).meets = (W.who u).past (j + (W.who u).skip)) {o : Nat} (ho : o ≤ x.1.log.len) (hi : W.base u j + o ≤ (X.all u).length) (hp : W.Paid u (W.base u j + o)) :
    (W.st u (W.base u j + o)).meets = (W.who u).past (j + (W.who u).skip) + x.1.met o := by
  induction o with
  | zero => rw [Tag.met_zero]; exact h0
  | succ o ih =>
    have := W.met_step u h (o := o) (by omega) (by omega) (hp.mono (by omega))
    have := ih (by omega) (by omega) (hp.mono (by omega))
    omega

theorem stops_lt {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) : ∀ it ∈ x.1.stops, it.o < x.1.log.len := fun it hi => by
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u h)
  exact ((walk_o hf).2 it (List.mem_filter.1 hi).1).2

/-- **A thread that has kept to its route has met as often as its legs say.** -/
theorem count {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {o : Nat} (ho : o ≤ x.1.log.len) (hi : W.base u j + o ≤ (X.all u).length) (hp : W.Paid u (W.base u j + o)) :
    (W.st u (W.base u j + o)).meets = (W.who u).past (j + (W.who u).skip) + x.1.met o := by
  refine W.met_leg u h ?_ ho hi hp
  clear ho
  replace hi : W.base u j ≤ (X.all u).length := by omega
  replace hp := hp.mono (Nat.le_add_right (W.base u j) o)
  clear o
  induction j generalizing x with
  | zero =>
    rw [show W.base u 0 = 0 from rfl, (W.tape u).start]
    have : (W.who u).past (0 + (W.who u).skip) = 0 := by unfold Who.skip; split <;> rfl
    rw [this]; rfl
  | succ j ih =>
    obtain ⟨y, hy⟩ : ∃ y, W.tag u j = some y := by
      obtain ⟨a, ha⟩ := (W.route_ok u).whole (W.route_some u h)
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 ha
      exact ⟨y, hy⟩
    have hb := W.base_next u hy
    rw [hb] at hi hp ⊢
    have := W.met_leg u hy (ih hy (by omega) (hp.mono (by omega))) (Nat.le_refl _) hi hp
    rw [this, Tag.met_all (W.tag_ok u hy) (W.stops_lt u hy), Nat.add_right_comm j 1]
    change _ = _ + ((W.who u).sched (j + (W.who u).skip)).elim 0 _
    rw [show (W.who u).sched (j + (W.who u).skip) = some y from hy]; rfl
end Guide
end Lachesis.MegaMhc
