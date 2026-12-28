import Kernels.MegaMhc.Filled

/-! # Nobody stops at an mbarrier

Of the threads of a launch that stop at mbarriers, one waits for the least (`due`). Whoever holds a seat there has arrived in the phases before (`Ways.ahead`), so the word has come to the phase that it waits for; and it is not past it, since that takes an arrival that the thread, or its warp's elected lane, makes only after the wait. So its last wait would have returned (`Ways.no_hop`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

set_option maxRecDepth 100000

/-- The legs with waits other than at mbarriers, but for the first bar of a launch. -/
def Tag.busy : Tag → Bool
  | first .. | out | out3 | outN | fin | postOut _ | tok .. | tick .. => true
  | _ => false
private theorem busy_all : (Tag.all.all fun t => (t.busy || !t.sites.contains 4179) && t.log.items.all fun it => !waitK (lines it.pc).2 ||
    (t != .out || Nat.beq it.pc 4179) && t != .exit && (match (lines it.pc).2 with | .waitLoop .. => !it.stop && t.marks.any fun m => Nat.beq m.o it.o && m.k.hops | _ => t.busy || Nat.beq it.o 0 && t.goes)) = true := by decide +kernel

theorem Tag.wait_item {t : Tag} (h : t.ok = true) (hb : t.busy = false) {it : Item} (hi : it ∈ t.log.items) (hw : waitK (lines it.pc).2 = true) (h0 : t.goes = true → it.o ≠ 0) : ∃ m ∈ t.marks, m.o = it.o ∧ m.k.hops = true := by
  have := List.all_eq_true.1 busy_all t (mem_all t h)
  rw [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 it hi
  rw [hw, Bool.not_true, Bool.false_or, hb, Bool.and_eq_true] at this
  replace this := this.2
  split at this
  · rw [Bool.and_eq_true] at this
    obtain ⟨m, h1, h2⟩ := List.any_eq_true.1 this.2
    rw [Bool.and_eq_true, Nat.beq_eq] at h2
    exact ⟨m, h1, h2⟩
  · rw [Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at this
    exact absurd this.1 (h0 this.2)
theorem Tag.no_last {t : Tag} (h : t.ok = true) (hb : t.busy = false) : 4179 ∉ t.sites := by
  have := List.all_eq_true.1 busy_all t (mem_all t h)
  rw [Bool.and_eq_true, hb, Bool.false_or] at this
  simpa using this.1

theorem Tag.out_item {t : Tag} (h : t = .out ∨ t = .exit) {it : Item} (hi : it ∈ t.log.items) (hw : waitK (lines it.pc).2 = true) : it.pc = 4179 := by
  have := List.all_eq_true.1 busy_all t (mem_all t (by rcases h with rfl | rfl <;> rfl))
  rw [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 it hi
  rw [hw, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at this
  rcases h with rfl | rfl
  · simpa using this.1.1
  · simp at this
private theorem last_meets : (lines 4179).2.mask.isSome = true := by decide +kernel

private theorem hop_stops : (Tag.all.all fun t => t.stops.all fun it => t.marks.all fun m => !m.k.hops || !Nat.beq m.o it.o) = true := by decide +kernel

theorem Tag.hop_stop {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.stops) {m : Mark} (hm : m ∈ t.marks) (hk : m.k.hops = true) : m.o ≠ it.o := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hop_stops t (mem_all t h)) it hi) m hm
  intro e; rw [e] at this; simp [hk] at this
theorem Tag.met_mono (t : Tag) {o o' : Nat} (h : o ≤ o') : t.met o ≤ t.met o' :=
  (List.monotone_filter_right _ fun it h1 => by rw [Nat.blt_eq] at h1 ⊢; omega).length_le
theorem _root_.Lachesis.MegaMhc.Mate.symm {S : Launches} {u v : Threads S} (m : Mate u v) : Mate v u := ⟨m.1.symm, m.2.symm, m.3.symm⟩

namespace Who
variable {u v : Who}
/-- In the first two warps the elected lane alone does something at mbarriers. -/
theorem el_of (f : u.Fits) (hw : u.w < 2) {j : Nat} {x : Tag × Spot} (h : u.sched j = some x) {m : Mark} (hm : m ∈ x.1.marks) (hk : m.k.inits = false) : u.el = true := by
  have hs : u.marksAt j = x.1.marks := by unfold marksAt; rw [h]; rfl
  rcases marks_when f (hs ▸ hm) hk with ⟨-, h3, -⟩ | ⟨i, -, -, -, ht, -⟩
  · omega
  · unfold turning at ht; rw [show Nat.blt u.w 2 = true by rw [Nat.blt_eq]; exact hw] at ht; simpa using ht
/-- The legs from the first bar to the end of the loop, of a warp that is no Mix's or Norm's. -/
theorem not_busy {j : Nat} (h6 : 6 ≤ j) (hj : j < 7 + u.turns) (h16 : u.w < 16) {x : Tag × Spot} (h : u.sched j = some x) : x.1.busy = false := by
  rcases Nat.lt_or_eq_of_le h6 with h7 | rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
    have hi : i < u.turns := by omega
    rw [sched_turn hi] at h; cases h
    rw [turn_tag hi h16]; unfold turnTag; (repeat' split) <;> rfl
  · cases h; change u.goes.busy = false
    have := u.goes_go
    cases hg : u.goes <;> rw [hg] at this <;> first | rfl | cases this
theorem few_last {w n : Nat} (h : (few w)[n]? = some 4179) : n = 6 := by
  have := (List.getElem?_eq_some_iff.1 h).1
  unfold few at h this
  split at h <;> rename_i h0 <;> simp only [h0, ite_true, ite_false, List.length_cons, List.length_nil] at this <;> interval_cases n <;> first | rfl | simp at h
theorem few_len (w : Nat) : (few w).length = 7 := by unfold few; split <;> rfl
/-- A lane exits after its loop. -/
theorem exit_late (h16 : u.w < 16) {j : Nat} {x : Tag × Spot} (h : u.sched j = some x) (hx : x.1 = .exit) : 7 + u.turns ≤ j := by
  by_contra hc
  by_cases h7 : j < 7
  · unfold sched at h; rw [ite_eq_left h7] at h; cases h
    interval_cases j <;> first | (cases hx; done) | skip
    have := u.goes_go
    change u.goes = _ at hx; rw [hx] at this; cases this
  · obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
    have hi : i < u.turns := by omega
    rw [sched_turn hi] at h; cases h
    rw [turn_tag hi h16] at hx; revert hx; unfold turnTag; (repeat' split) <;> exact nofun
theorem tail_few (hw : u.w < 2) {j : Nat} (hj : 7 + u.turns ≤ j) {x : Tag × Spot} (h : u.sched j = some x) : x.1 = .out ∨ x.1 = .exit := by
  obtain ⟨n, rfl⟩ : ∃ n, j = 7 + u.turns + n := ⟨j - (7 + u.turns), by omega⟩
  rw [sched_tail] at h; unfold tail at h
  rw [ite_eq_left (.inl (by omega)), ite_eq_right (show ¬u.w = 3 by omega)] at h
  (repeat' split at h) <;> cases h <;> [exact .inl rfl; exact .inr rfl]
end Who

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) {κ : Fin S.launches.length} {u v : Threads S} {i j : Nat} {a : Access Loc Empty .thread}

/-- Who halts at a wait for an mbarrier's phase. -/
structure HaltsAt (u : Threads S) (i : Nat) (m : Mark) : Prop where
  marks : W.Marks u i m
  hops : m.k.hops = true
  halts : ∃ v, X.Halts u i 1 ⟨wd ⟨S, u.1⟩ u.2.1 m.a, .read (.strong .acquire .cta) (.wait (.parity (W.hops u m.a (i + 1) % 2 == 0))) v⟩

theorem halts_hop (h : X.Halts u i j a) {m : Mark} (hm : W.Marks u i m) (hk : m.k.hops = true) : W.HaltsAt u i m := by
  obtain ⟨n, hn⟩ := h.at_
  rw [Guide.own_rec h.lt] at hn
  have R := W.mark_rec u hm (List.getElem?_eq_getElem h.lt) h.here
  have hb := h.blocks
  obtain ⟨o, x, k⟩ := m
  cases k with
  | hop b =>
    obtain ⟨v, v', R⟩ := R
    rw [R] at hn
    have hp : (W.hops u x (i + 1) % 2 == 0) = b := by
      have := (Cnt.step_hop (s := W.cnt u x i) (m := ⟨o, x, .hop b⟩) rfl).1
      rwa [← W.cnt_at u hm x] at this
    rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hn
    · subst hn; cases hb
    · subst hn; exact ⟨hm, hk, v', by rw [hp]; exact h⟩
  | _ => cases hk

theorem splits_same (m : v.1 = u.1) (hc : v.2.1.val = u.2.1.val) : (W.who v).splits = (W.who u).splits := by
  obtain ⟨κ, t⟩ := u; obtain ⟨κ', t'⟩ := v
  dsimp only at m; subst m
  unfold Who.splits Who.tiles Who.rows
  rw [W.isPrm, W.isPrm, W.isB, W.isB, hc]

/-- Who halts after the first bar and in its role's loop, and not at its warp's meeting, does at an mbarrier. -/
theorem calm (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) (hg : W.gate u < i) (h16 : (W.who u).w < 16) {l : Nat} {x : Tag × Spot} {o : Nat} (hx : W.tag u l = some x) (ho : o < x.1.log.len) (hi : i = W.base u l + o) (hl : l + (W.who u).skip < 7 + (W.who u).turns) :
    ∃ m, W.HaltsAt u i m := by
  obtain ⟨l', x', it, k1, k2, k3, hI, -⟩ := W.halts_step h
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u k1)
  obtain ⟨rfl, rfl⟩ := W.leg_one u hx k1 ho ((walk_o hf).2 it k2).2 (hi.symm.trans k3)
  cases hx.symm.trans k1
  have h6 : 6 ≤ l + (W.who u).skip := by
    by_contra hc
    have := W.base_lt u hx (j' := 6 - (W.who u).skip) (by omega)
    unfold gate at hg; omega
  have hb := Who.not_busy h6 hl h16 (show (W.who u).sched _ = some x from hx)
  obtain ⟨m, h1, h2, h3⟩ := Tag.wait_item (W.tag_ok u hx) hb k2 (by rw [← hI.pc]; exact (W.halts_wait h hno).1) (fun hgo h0 => by
    have := Who.goes_at (show (W.who u).sched _ = some x from hx) hgo
    have : l = 6 - (W.who u).skip := by omega
    subst this; unfold gate at hg; omega)
  exact ⟨m, W.halts_hop h ⟨l, x, hx, h1, by omega⟩ h3⟩

theorem leg_of (h : X.Halts u i j a) : ∃ l x o, W.tag u l = some x ∧ o < x.1.log.len ∧ i = W.base u l + o ∧ (W.st u i).meets = (W.who u).past (l + (W.who u).skip) + x.1.met o := by
  obtain ⟨l, x, o, h1, h2, h3⟩ := W.find u h.lt (W.paid_at h)
  refine ⟨l, x, o, h1, h2, h3, ?_⟩
  subst h3
  exact W.count u h1 h2.le h.lt.le (W.paid_at h)

/-- A mate that halts elsewhere, before a meeting of the loop, is in its loop too. -/
theorem in_loop {i' j' : Nat} {a' : Access Loc Empty .thread} (m : Mate u v) (h16 : (W.who u).w < 16) {l : Nat} {x : Tag × Spot} {it : Item} (H : W.Stands u i l x it) (h6 : 6 ≤ l + (W.who u).skip) (hl : l + (W.who u).skip < 7 + (W.who u).turns)
    (h : X.Halts v i' j' a') (hno : ¬W.AtMeet v i' a') (hle : (W.st v i').meets ≤ (W.st u i).meets) {l' : Nat} {x' : Tag × Spot} {o' : Nat} (hx' : W.tag v l' = some x') (ho' : o' < x'.1.log.len) (hi' : i' = W.base v l' + o') :
    l' + (W.who v).skip < 7 + (W.who v).turns := by
  by_contra hc
  have M := W.who_mate m
  have hn := (List.getElem?_eq_some_iff.1 H.site).1
  have hb := Who.not_busy h6 hl h16 H.tag
  have hm' := W.count v hx' (o := o') ho'.le (hi' ▸ h.lt.le) (hi' ▸ W.paid_at h)
  rw [← hi'] at hm'
  rw [H.meets, hm'] at hle
  by_cases hw : (W.who u).w < 2
  · -- the mate is at the last bar, which is the last of the few meetings
    have h1 := Who.sites_few hw (show (W.who u).sched _ = some x from H.tag) H.site
    obtain ⟨l1, x1, it1, k1, k2, k3, hI, -⟩ := W.halts_step h
    obtain ⟨cfg, f, hf⟩ := (W.route_ok v).checked (W.route_some v k1)
    obtain ⟨rfl, rfl⟩ := W.leg_one v hx' k1 ho' ((walk_o hf).2 it1 k2).2 (hi'.symm.trans k3)
    cases hx'.symm.trans k1
    have h2 := Tag.out_item (Who.tail_few (M.w ▸ hw) (Nat.le_of_not_lt hc) (show (W.who v).sched _ = some x' from hx')) k2 (by rw [← hI.pc]; exact (W.halts_wait h hno).1)
    obtain ⟨l2, x2, it2, H'⟩ := W.halts_stop h (by rw [hI.pc, h2]; exact last_meets)
    have h3 := Who.sites_few (M.w ▸ hw) (show (W.who v).sched _ = some x2 from H'.tag) H'.site
    rw [← H'.at_.pc, hI.pc, h2, ← H'.meets] at h3
    have h4 := Who.few_last h3
    have h5 := (List.getElem?_eq_some_iff.1 h1).1
    rw [Who.few_len] at h5
    have h6 : (Who.few 0)[6]? = some 4179 ∧ (Who.few 1)[6]? = some 4179 := ⟨rfl, rfl⟩
    rw [show (W.who u).past (l + (W.who u).skip) + x.1.met it.o = 6 by omega] at h1
    have h7 : it.pc = 4179 := by
      rcases (show (W.who u).w = 0 ∨ (W.who u).w = 1 by omega) with e | e <;> rw [e] at h1 <;> [exact Option.some.inj (h1.symm.trans h6.1); exact Option.some.inj (h1.symm.trans h6.2)]
    exact Tag.no_last (W.tag_ok u H.tag) hb (h7 ▸ List.mem_of_getElem? H.site)
  · have h1 := (W.who v).past_mono (show l + (W.who u).skip + 1 ≤ l' + (W.who v).skip by rw [← Who.turns_alike M (by omega)] at hc; omega)
    have h3 : (W.who u).past (l + (W.who u).skip + 1) = (W.who u).past (l + (W.who u).skip) + x.1.sites.length := by
      change _ + _ = _; rw [show (W.who u).sched (l + (W.who u).skip) = some x from H.tag]; rfl
    simp only [Who.past_alike M (by omega)] at h3 hle
    omega

/-- **Whoever holds a seat where a thread halts** has arrived there in the phases before, or a thread halts that waits for less. -/
theorem ahead (st : X.Stops κ) (after : ∀ {v i j a}, v.1 = κ → X.Halts v i j a → W.gate v < i) {m : Mark} (hu : u.1 = κ) (H : W.HaltsAt u i m) (hv : v.1 = u.1) (hc : v.2.1.val = u.2.1.val) (hh : holds m.a (W.who v).w (W.who v).el = true) :
    (∃ i' ≤ (X.all v).length, X.Here v i' ∧ W.hops u m.a (i + 1) ≤ W.arrs v m.a i') ∨ ∃ v' i' m', v'.1 = κ ∧ W.HaltsAt v' i' m' ∧ due m'.a (W.hops v' m'.a (i' + 1)) < due m.a (W.hops u m.a (i + 1)) := by
  have hx := W.marks_word u H.marks
  obtain ⟨p1, p2, p3⟩ := W.hopped H.marks H.hops
  have h16 : (W.who v).w < 16 := (seat_kind hx (W.fits v).w hh).2.1
  generalize hn : W.hops u m.a (i + 1) = n at p2 ⊢
  by_cases h0 : n = 0
  · exact .inl ⟨0, Nat.zero_le _, fun i' h => absurd h (Nat.not_lt_zero _), by omega⟩
  -- past its loop a thread has all its arrivals
  have done : ∀ {l i' x'}, W.tag v l = some x' → 7 + (W.who v).turns ≤ l + (W.who v).skip → W.base v l ≤ i' → n ≤ W.arrs v m.a i' := fun {l i' x'} h1 h2 h3 => by
    have h4 := W.spent h1 h2 h3 hx hh
    have h5 := p2 (by omega)
    rw [W.splits_same hv hc] at h4
    by_contra h6
    have := part_mono m.a (show W.arrs v m.a i' ≤ n - 1 by omega)
    omega
  rcases st.stands v (hv.trans hu) with hL | ⟨iv, jv, av, h⟩
  · obtain ⟨n', l, x, o, h1, h2, h3, rfl, h4, h5⟩ := W.left_leg hL
    exact .inl ⟨_, h4.le, h5, done h1 (Who.exit_late h16 (show (W.who v).sched _ = some x from h1) h2) (Nat.le_add_right ..)⟩
  by_cases hle : n ≤ W.arrs v m.a iv
  · exact .inl ⟨iv, h.lt.le, h.here, hle⟩
  right
  obtain ⟨l, x, o, k1, k2, k3, k4⟩ := W.leg_of h
  have hg := after (hv.trans hu) h
  have hl : l + (W.who v).skip < 7 + (W.who v).turns := by
    by_contra hc
    exact hle (done k1 (by omega) (by omega))
  have big : ∀ {t : Nat}, t ≤ per m.a * (W.arrs v m.a iv) + dawn m.a → t < due m.a n := fun h => by
    unfold due
    rw [show Nat.beq n 0 = false from by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega, Bool.cond_false]
    have := Nat.mul_le_mul_left (per m.a) (show W.arrs v m.a iv ≤ n - 1 by omega)
    omega
  by_cases hat : W.AtMeet v iv av
  · obtain ⟨l0, x0, it, H0⟩ := W.halts_met h hat
    obtain ⟨rfl, rfl⟩ := W.leg_one v k1 H0.tag k2 (W.stops_lt v H0.tag it H0.mem) (k3.symm.trans H0.step)
    cases k1.symm.trans H0.tag
    have h6 : 6 ≤ l + (W.who v).skip := by
      by_contra hc
      have := W.base_lt v k1 (j' := 6 - (W.who v).skip) (by omega)
      unfold gate at hg; omega
    obtain ⟨v', i', j', a', mt, h', hno, hle'⟩ := W.behind st _ (hv.trans hu) h hat rfl
    have hle' : (W.st v' i').meets ≤ (W.st v iv).meets := by rcases hle' with h | h <;> omega
    have M := W.who_mate mt
    obtain ⟨l', x', o', q1, q2, q3, q4⟩ := W.leg_of h'
    have hu' := mt.launch.trans (hv.trans hu)
    obtain ⟨m', H'⟩ := W.calm h' hno (after hu' h') (by rw [M.w]; exact h16) q1 q2 q3 (W.in_loop mt h16 H0 h6 hl h' hno hle' q1 q2 q3)
    refine ⟨v', i', m', hu', H', big ?_⟩
    -- the same wait of `v`
    obtain ⟨l1, x1, g1, g2, g3⟩ := H'.marks
    obtain ⟨rfl, g4⟩ := W.leg_one v' q1 g1 q2 (Tag.mark_in (W.tag_ok v' g1) g2).1 (q3.symm.trans g3)
    cases q1.symm.trans g1
    obtain ⟨y, k', r1, r2, r3, r4, r5, r6⟩ : ∃ y k', W.tag v l' = some y ∧ k' ∈ y.1.marks ∧ k'.a = m'.a ∧ k'.k = m'.k ∧ (W.who v).past (l' + (W.who v).skip) + y.1.met k'.o = (W.st v' i').meets ∧ W.hops v m'.a (W.base v l' + k'.o + 1) = W.hops v' m'.a (i' + 1) := by
      by_cases hw : (W.who v').w < 2
      · have ini : ∀ {k : Mk}, k.hops = true → k.inits = false := fun {k} h => by cases k <;> first | rfl | cases h
        have e' := Who.el_of (W.fits v') hw (show (W.who v').sched _ = some x' from q1) g2 (ini H'.hops)
        have e : (W.who v).el = true := by
          obtain ⟨-, -, ⟨h3, -⟩ | ⟨-, h3, -⟩⟩ := seat_kind hx (W.fits v).w hh
          · have := holds_a h3 hh; rw [M.w] at hw; omega
          · exact h3
        obtain rfl := W.maker_one mt.launch mt.cta M.w e' e
        exact ⟨x', m', q1, g2, rfl, rfl, by rw [q4, g4], by rw [g3]⟩
      · obtain ⟨y, k', r1, r2, r3, r4, r5, r6⟩ := W.twin mt.symm (by omega) q1 g2 H'.hops
        exact ⟨y, k', r1, r2, r3, r4, by rw [r5, q4, g4, Who.past_alike M.symm (by omega), W.skip_same mt], by rw [r6, g3]⟩
    have Mk : W.Marks v (W.base v l' + k'.o) k' := ⟨l', y, r1, r2, rfl⟩
    have hlt : W.base v l' + k'.o < iv := by
      rw [k3]
      rcases Nat.lt_trichotomy l' l with hj | rfl | hj
      · have := W.base_lt v r1 hj
        have := (Tag.mark_in (W.tag_ok v r1) r2).1; omega
      · cases k1.symm.trans r1
        have h1 : k'.o ≠ it.o := Tag.hop_stop (W.tag_ok v k1) H0.mem r2 (by rw [r4]; exact H'.hops)
        by_contra hc
        have h2 := x.1.met_mono (show it.o + 1 ≤ k'.o by omega)
        rw [(x.1.site_at (W.tag_ok v k1) H0.mem).2] at h2
        omega
      · have h1 := (W.who v).past_mono (show l + (W.who v).skip + 1 ≤ l' + (W.who v).skip by omega)
        have h3 : (W.who v).past (l + (W.who v).skip + 1) = (W.who v).past (l + (W.who v).skip) + x.1.sites.length := by
          change _ + _ = _; rw [show (W.who v).sched (l + (W.who v).skip) = some x from k1]; rfl
        have h4 := (List.getElem?_eq_some_iff.1 H0.site).1
        omega
    have h1 := ((W.hopped Mk (by rw [r4]; exact H'.hops)).2.2 m.a hx hh).1
    rw [r3, r6] at h1
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (W.cnt_mono v m.a hlt).1) _)
  · obtain ⟨m', H'⟩ := W.calm h hat hg h16 k1 k2 k3 hl
    refine ⟨v, iv, m', hv.trans hu, H', big ?_⟩
    have := ((W.hopped H'.marks H'.hops).2.2 m.a hx hh).1
    have e : W.arrs v m.a (iv + 1) = W.arrs v m.a iv := by
      unfold arrs; rw [W.cnt_at v H'.marks]
      have hk := H'.hops
      rcases Cnt.step_cases m.a (W.cnt v m.a iv) m' with ⟨e, -⟩ | ⟨-, ⟨e, -⟩ | ⟨b, e, -⟩⟩
      · exact e
      · cases e' : m'.k <;> rw [e'] at hk e <;> first | (cases hk; done) | (cases e; done)
      · rw [e] at hk; cases hk
    rwa [e] at this

/-- What a halting thread has done and has not. -/
theorem none_after (H : W.HaltsAt u i m) {i' k : Nat} {e : X.E} {z : Ev Loc} (he : X.H.ev e = .own u (u, i') k z) : i' ≤ i := by
  obtain ⟨v, h⟩ := H.halts
  rcases h.last he with h | ⟨h, -⟩ <;> omega

/-- **Nobody halts at an mbarrier**, once all are past the first bar. -/
theorem no_hop (st : X.Stops κ) (after : ∀ {v i j a}, v.1 = κ → X.Halts v i j a → W.gate v < i) : ∀ (n : Nat) {u i m}, u.1 = κ → W.HaltsAt u i m → due m.a (W.hops u m.a (i + 1)) = n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u i m hu H hn
  have hx := W.marks_word u H.marks
  obtain ⟨p1, p2, p3⟩ := W.hopped H.marks H.hops
  obtain ⟨v0, h⟩ := H.halts
  have hw24 := (W.fits u).w
  -- the phases before are full
  have full_ : ∀ n' < W.hops u m.a (i + 1), W.ringP.Filled ⟨u.1, u.2.1.val, m.a⟩ n' := fun n' hn' => W.filled hx fun v h1 h2 h3 => by
    rcases W.ahead st after hu H h1 h2 h3 with ⟨i', g1, g2, g3⟩ | ⟨v', i', m', g1, g2, g3⟩
    · exact ⟨i', g1, g2, by omega⟩
    · exact (ih _ (hn ▸ g3) g1 g2 rfl).elim
  -- so the one it waits for is too
  have hr := List.getElem?_eq_getElem h.lt
  have hh := h.here
  obtain ⟨e0, he0⟩ : ∃ e0 y, X.H.ev e0 = .own u (u, i) 0 y := by
    have R := W.mark_rec u H.marks hr hh
    obtain ⟨o, x, k⟩ := m
    cases k with
    | hop b =>
      obtain ⟨v, v', R⟩ := R
      obtain ⟨e, he⟩ := h.before (j' := 0) (m := 0) (by omega) (by rw [Guide.own_rec h.lt, R]; rfl)
      exact ⟨e, _, he⟩
    | _ => cases H.hops
  obtain ⟨y0, he0⟩ := he0
  have hini : m.k.inits = false := by have := H.hops; cases e : m.k <;> rw [e] at this <;> first | rfl | cases this
  obtain ⟨z, hz, Z⟩ := W.begun_at H.marks hini he0
  have F : W.ringP.Filled ⟨u.1, u.2.1.val, m.a⟩ (W.hops u m.a (i + 1)) := by
    rcases h.parity st W.begun.rules Z rfl (fun l => by rw [wd_byte]; exact (hz l).symm) with ⟨m', h1, h2⟩ | h1
    · exact (h2 (full_ m' (by omega))).elim
    · exact h1
  have hw' := (back_ok hx hw24 p1)
  have own : (∀ {k : Mk}, k.hops = true → k.inits = false) := fun {k} h => by cases k <;> first | rfl | cases h
  -- the lane that holds the word at the end of the chain, and its own wait
  obtain ⟨e, me, hhe, he⟩ : ∃ e, Mate u e ∧ holds (back m.a (W.who u).w).1 (W.who u).w (W.who e).el = true ∧ (e = u ∨ 2 ≤ (W.who u).w) := by
    by_cases h1 : holds (back m.a (W.who u).w).1 (W.who u).w (W.who u).el = true
    · exact ⟨u, ⟨rfl, rfl, rfl⟩, h1, .inl rfl⟩
    · obtain ⟨e, g1, g2, g3, g4⟩ := W.maker_there u.2.1 hw24
      refine ⟨e, ⟨g1, g2, by rw [← W.isW, ← W.isW, g3]⟩, by rw [g4]; exact hw'.2.1, .inr ?_⟩
      by_contra hc
      obtain ⟨l, x, k1, k2, -⟩ := H.marks
      refine h1 ?_
      rw [Who.el_of (W.fits u) (by omega) (show (W.who u).sched _ = some x from k1) k2 hini]; exact hw'.2.1
  have M := W.who_mate me
  obtain ⟨l, x, k1, k2, k3⟩ := H.marks
  have hmet : (W.st u i).meets = (W.who u).past (l + (W.who u).skip) + x.1.met m.o := by
    rw [k3]; exact W.count u k1 (Tag.mark_in (W.tag_ok u k1) k2).1.le (k3 ▸ h.lt.le) (k3 ▸ W.paid_at h)
  obtain ⟨y, k', r1, r2, r3, r4, r5, r6, r7⟩ : ∃ y k', W.tag e l = some y ∧ k' ∈ y.1.marks ∧ k'.a = m.a ∧ k'.k = m.k ∧ (W.who e).past (l + (W.who e).skip) + y.1.met k'.o = (W.st u i).meets ∧ W.hops e m.a (W.base e l + k'.o + 1) = W.hops u m.a (i + 1) ∧ (e = u → W.base e l + k'.o = i) := by
    by_cases h1 : e = u
    · subst h1; exact ⟨x, m, k1, k2, rfl, rfl, hmet.symm, by rw [k3], fun _ => k3.symm⟩
    · have hw2 := he.resolve_left h1
      obtain ⟨y, k', r1, r2, r3, r4, r5, r6⟩ := W.twin me hw2 k1 k2 H.hops
      exact ⟨y, k', r1, r2, r3, r4, by rw [r5, hmet, Who.past_alike M hw2, W.skip_same me], by rw [r6, k3], fun h => absurd h h1⟩
  have Mk : W.Marks e (W.base e l + k'.o) k' := ⟨l, y, r1, r2, rfl⟩
  have hb := ((W.hopped Mk (by rw [r4]; exact H.hops)).2.2 _ hw'.1 (by rw [M.w]; exact hhe)).2 (by rw [r3, M.w])
  rw [r3, r6, M.w] at hb
  -- its arrival, which comes after
  have hp := seat_lt hw'.1 hw24 (W.fits e).l hhe
  obtain ⟨a, u', ib, mb, q1, q2, q3, q4, q5, q6, q7, q8⟩ := W.chase hx hw24 p1 F (by omega) hp
  dsimp only at q1 q2 q3 q6
  have hends : mb.k.ends = true ∧ W.seatOf u' ib mb = seat mb.a (W.who u').w (W.who u').l := by
    unfold seatOf at q7 ⊢
    cases e : mb.k <;> rw [e] at q5 q7 <;> first | exact ⟨rfl, rfl⟩ | (cases q5; done) | (exfalso; simp only [q3] at q7; omega)
  obtain rfl : u' = e := by
    have h1 := (W.arrives u' q4 q5).1
    refine W.seat_thread (q1.trans me.launch.symm) (q2.trans me.cta.symm) hw'.1 (q3 ▸ h1) (by rw [M.w]; exact hhe) ?_
    rw [← q3, ← hends.2, ← q7, q3, M.w]
  have hlt : W.base u' l + k'.o < ib := by
    by_contra hc
    have h1 := (W.cnt_mono u' (back m.a (W.who u).w).1 (show ib + 1 ≤ W.base u' l + k'.o + 1 by omega)).1
    have h2 := W.arr_next q4 hends.1
    rw [q3] at h2; omega
  obtain ⟨h1, h2⟩ := q8.here
  by_cases heu : u' = u
  · subst heu
    obtain ⟨i0, k, z, h3, -⟩ := q8.root
    have := W.none_after H h3
    have := r7 rfl; omega
  · have hw2 := he.resolve_left heu
    obtain ⟨l', x', g1, g2, g3⟩ := q4
    have h3 := W.apart_met (by rw [M.w]; exact hw2) r1 g1 r2 g2 (by rw [r4]; exact H.hops) q5 (by omega) (fun h => by rw [q3]; exact hw'.2.2 (r3 ▸ h))
    have h4 := W.count u' g1 (Tag.mark_in (W.tag_ok u' g1) g2).1.le (g3 ▸ h1.le) (g3 ▸ W.paid u' ib h1.le h2)
    rw [r5, ← h4, ← g3] at h3
    obtain ⟨i', hi', h5, h6, lw, ow, yw, h7⟩ := Guide.mates_met (W := W.toGuide) st.fine h1.le h2 (W.paid u' ib h1.le h2) h3 me.symm
    have hstep : ∀ {i'}, (hi' : i' < (X.all u).length) → (∃ l o y, Warp.MeetR ((X.all u)[i']'hi') l o y) → (W.st u (i' + 1)).meets = (W.st u i').meets + 1 := fun {i'} hi' h => by
      have := (Warp.next_meets (W.next u hi')).1
      rwa [ite_eq_left h] at this
    have h8 := hstep hi' ⟨lw, ow, yw, h7⟩
    rcases Nat.lt_trichotomy i' i with hj | rfl | hj
    · have := W.meets_mono u (show i' + 1 ≤ i from hj) h.lt.le
      omega
    · have R := W.mark_rec u ⟨l, x, k1, k2, k3⟩ hr hh
      obtain ⟨o, x, k⟩ := m
      cases k with
      | hop b =>
        obtain ⟨v, v', R⟩ := R
        rw [R] at h7
        obtain ⟨k, j, h7⟩ := h7
        rcases k with _ | _ | k <;> rcases j with _ | j <;> simp at h7
      | _ => cases H.hops
    · have R := W.mark_rec u ⟨l, x, k1, k2, k3⟩ hr hh
      obtain ⟨o, x, k⟩ := m
      cases k with
      | hop b =>
        obtain ⟨v, v', R⟩ := R
        obtain ⟨n, hn⟩ := h.at_
        rw [Guide.own_rec h.lt, R] at hn
        obtain rfl : n = 0 := by rcases n with _ | n <;> [rfl; simp at hn]
        obtain ⟨e, he⟩ := h5 i hj 1 0 _ (by rw [Guide.own_rec h.lt, R]; rfl)
        exact h.absent hr (by rw [R]; simp at hn; simp [hn]) he
      | _ => cases H.hops
end Ways
end Lachesis.MegaMhc
