import Kernels.MegaMhc.Entry
import Kernels.MegaMhc.Tickets

/-! # Nobody stops

A launch that has stopped for good has a thread that halts. All of its block have come to the first barrier (`Ways.entered`). A warp below 16 is through its loop, for there it waits only at mbarriers (`Ways.through`); so the groups' barriers have their 128 lanes (`Ways.no_group`), and each counter that a poll waits for has all that is added to it (`Ways.no_poll`). What is left is the last barrier, and all of the block come there. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000

/-- The lines that wait by themselves, past the first barrier. -/
private theorem late_waits : (Tag.all.all fun t => t.log.items.all fun it => !waitK (lines it.pc).2 || t.opens || (t.goes && Nat.beq it.o 0) || Nat.beq it.pc 4183 || Nat.beq it.pc 4179 ||
    (isBar (lines it.pc).2 && match t with | .postOut _ => true | _ => false) || it.asked.isSome || t.marks.any fun m => Nat.beq m.o it.o && m.k.hops) = true := by decide +kernel
private theorem block_lines : (Tag.all.all fun t => t.log.items.all fun it => !meetsAll it.pc || (isBar (lines it.pc).2 && it.args == [.lit 0, .lit 0]) && (Nat.beq it.pc 4179 || t.goes && Nat.beq it.o 0) && (!Nat.beq it.pc 4179 || !t.goes)) = true := by decide +kernel
private theorem group_all : (Tag.all.all fun t => match t with
    | .postOut _ => Nat.beq t.sites.length 3 && t.log.items.all fun it => !Nat.beq it.pc 4179 && (!isBar (lines it.pc).2 || (lines it.pc).2.mask.isSome && (Nat.beq it.o 0 && Nat.beq (t.met it.o) 0 || Nat.beq it.o 2 && Nat.beq (t.met it.o) 2))
    | _ => true) = true := by decide +kernel
private theorem last_meets : (lines 4179).2.mask.isSome = true ∧ isBar (lines 4179).2 = true := by decide +kernel
private theorem exit_last : (Tag.all.all fun t => !t.next .exit || t.log.items.any fun it => Nat.beq it.pc 4179) = true := by decide +kernel

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) {κ : Fin S.launches.length} {u v : Threads S} {i j : Nat} {a : Access Loc Empty .thread}

/-- **A thread that has a step at the block's barrier, or halts at its own wait there, has arrived.** -/
theorem comes_there (hi : i < (X.all v).length) {l : Nat} {x : Tag × Spot} (hx : W.tag v l = some x) {it : Item} (hit : it ∈ x.1.log.items) (hb : W.base v l + it.o = i) (hp : meetsAll it.pc = true)
    (h : X.Here v (i + 1) ∨ ∃ j a, X.Halts v i j a ∧ ¬W.AtMeet v i a) : ∃ e y, X.H.ev e = .own v (v, i) 2 (Guide.comes v y) := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 block_lines _ (Tag.mem_all _ (W.tag_ok v hx))) it hit
  rw [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h1
  obtain ⟨b, n, h3, h4, -⟩ := Tag.bar_item (W.tag_ok v hx) hit h1
  rw [h2] at h4; cases h4
  have I : it.Is (S.prog.env v) (W.val v l) (lines it.pc) (W.st v i) := by
    have hh : X.Here v i := by rcases h with h | ⟨j, a, h, -⟩ <;> [exact h.mono (Nat.le_succ i); exact h.here]
    exact hb ▸ (W.leg v hx (m := it.o) (by omega) (by rw [hb]; exact W.paid v i hi.le hh)).item it hit le_rfl (by omega)
  rcases h with h | ⟨j, a, h, hno⟩
  · obtain ⟨b, n, h16, h5, w, w', e, -, he, -⟩ := W.bar_good hx hit h1 hi h I
    rw [h3] at h5; cases h5
    exact ⟨e, w, he⟩
  · obtain ⟨b, n, w, w', e, h16, h5, he, -⟩ := W.halts_bar h hno (by rw [I.pc]; exact h1)
    rw [I.pc, h3] at h5; cases h5
    exact ⟨e, w, he⟩

/-- A thread comes to the first barrier for the first time. -/
theorem crossed_gate (hi : W.gate v < (X.all v).length) (hh : X.Here v (W.gate v)) : crossed (W.st v) (W.gate v) = 0 := by
  by_contra h
  obtain ⟨g, h1, h2, h3⟩ := crossed_at (Nat.pos_of_ne_zero h)
  obtain ⟨w, y, h5, -⟩ := W.came h2 (by omega)
  obtain ⟨e, he⟩ := hh g h1 _ _ _ h5
  exact absurd (W.gate_one he h2 h3) (by omega)
theorem goes_len : 0 < (W.who v).goes.log.len := by
  have hs := W.skip_le v
  have hx : W.tag v (6 - (W.who v).skip) = some ((W.who v).goes, (W.who v).start) := by unfold Guide.tag; rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega]; rfl
  have h1 := W.gate_first (v := v) (j := 6 - (W.who v).skip + 1) (by omega)
  have h2 := W.base_next v hx
  unfold gate at h1; dsimp only at h2; omega
/-- And to the last for the second. -/
theorem crossed_last {k : Nat} {e : X.E} {z : Ev Loc} (he : X.H.ev e = .own v (v, i) k z) (hp : (W.st v i).pc = 4179) : crossed (W.st v) i = 1 := by
  have place : ∀ {i k : Nat} {e : X.E} {z : Ev Loc}, X.H.ev e = .own v (v, i) k z → meetsAll (W.st v i).pc = true → (W.st v i).pc ≠ 4179 → i = W.gate v := fun {i k e z} he hm hn => by
    obtain ⟨l, x, h1, it, h2, h3, hI⟩ := W.of_event v he
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 block_lines _ (Tag.mem_all _ (W.tag_ok v h1))) it h2
    rw [← hI.pc, hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, or_iff_right hn, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h4
    have h5 := Who.goes_at (show (W.who v).sched _ = some x from h1) h4.1.2.1
    have : l = 6 - (W.who v).skip := by omega
    subst this; unfold gate; omega
  have hl := Guide.lt_of he
  have hm : meetsAll (W.st v i).pc = true := by rw [hp]; rfl
  obtain ⟨l, x, h1, it, h2, h3, hI⟩ := W.of_event v he
  have hpc := hI.pc.symm.trans hp
  rcases Nat.lt_trichotomy (crossed (W.st v) i) 1 with h | h | h
  · exfalso
    have h4 := W.gate_one he hm (by omega)
    have hs := W.skip_le v
    have hx : W.tag v (6 - (W.who v).skip) = some ((W.who v).goes, (W.who v).start) := by unfold Guide.tag; rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega]; rfl
    obtain ⟨cfg, f, hf⟩ := (W.route_ok v).checked (W.route_some v h1)
    obtain ⟨rfl, -⟩ := W.leg_one v h1 hx ((walk_o hf).2 it h2).2 (o' := 0) W.goes_len (by unfold gate at h4; omega)
    cases h1.symm.trans hx
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 block_lines _ (Tag.mem_all _ (W.tag_ok v h1))) it h2
    rw [hpc] at h4
    simp [(W.who v).goes_go, meetsAll] at h4
  · exact h
  · exfalso
    obtain ⟨g, h4, h5, h6⟩ := crossed_at h
    obtain ⟨w, y, h7, -⟩ := W.came h5 (by omega)
    obtain ⟨e', he'⟩ := X.back he (.inl h4) h7
    by_cases hq : (W.st v g).pc = 4179
    · obtain ⟨l', x', h1', it', h2', h3', hI'⟩ := W.of_event v he'
      obtain ⟨h8, h9⟩ := Who.last_one (W.fits v) (show (W.who v).sched _ = some x from h1) (show (W.who v).sched _ = some x' from h1') h2 h2' hpc (hI'.pc.symm.trans hq)
      obtain rfl : l = l' := by omega
      omega
    · obtain rfl := place he' h5 hq
      have := W.crossed_gate (by omega) (Run.here he')
      omega

variable (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n))
include hT

/-- **All that halt have the first barrier behind them.** -/
theorem entered (st : X.Stops κ) (hu : u.1 = κ) (h : X.Halts u i j a) : W.gate u < i := by
  have item : ∀ v : Threads S, W.tag v (6 - (W.who v).skip) = some ((W.who v).goes, (W.who v).start) ∧ ∃ it ∈ (W.who v).goes.log.items, it.o = 0 ∧ it.pc = 462 := fun v => by
    have hs := W.skip_le v
    have hx : W.tag v (6 - (W.who v).skip) = some ((W.who v).goes, (W.who v).start) := by unfold Guide.tag; rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega]; rfl
    refine ⟨hx, ?_⟩
    have h1 : (Tag.all.all fun t => !t.goes || t.log.items.any fun it => Nat.beq it.o 0 && Nat.beq it.pc 462) = true := by decide +kernel
    have h2 := List.all_eq_true.1 h1 _ (Tag.mem_all _ (W.tag_ok v hx))
    rw [show (W.who v).goes.goes = true from (W.who v).goes_go, Bool.not_true, Bool.false_or] at h2
    obtain ⟨it, h3, h4⟩ := List.any_eq_true.1 h2
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h4
    exact ⟨it, h3, h4⟩
  have pc : ∀ {v : Threads S} {i j a}, X.Halts v i j a → i = W.gate v → (W.st v i).pc = 462 := fun {v i j a} h hi => by
    obtain ⟨hx, it, h1, h2, h3⟩ := item v
    subst hi
    have := (W.leg v hx (m := 0) h.lt.le (W.paid_at h)).item it h1 (by omega) (by rw [h2]; exact h.lt)
    rw [h2, Nat.add_zero] at this
    rw [← h3]; exact this.pc
  have count : ∀ {v : Threads S} {i j a}, X.Halts v i j a → W.gate v ≤ i → (W.st v (W.gate v)).meets = (W.who v).past 6 := fun {v i j a} h hi => by
    have hs := W.skip_le v
    have h7 := Guide.count (W := W.toGuide) v (item v).1 (o := 0) (Nat.zero_le _) (hi.trans h.lt.le) ((W.paid_at h).mono hi)
    rw [show 6 - (W.who v).skip + (W.who v).skip = 6 by omega, show ((W.who v).goes, (W.who v).start).1.met 0 = 0 by unfold Tag.met; simp] at h7
    exact h7
  -- nobody waits there for its warp
  have ready : ∀ {v : Threads S} {i j a}, v.1 = κ → X.Halts v i j a → i = W.gate v → ¬W.AtMeet v i a := fun {v i j a} hv h hi hat => by
    obtain ⟨v', i', j', a', m, h1, h2, h3⟩ := W.behind st _ hv h hat rfl
    have h4 := W.no_early hT st (m.launch.trans hv) h1
    have h5 := count h1 h4
    have h6 := count h hi.ge
    rw [← hi] at h6
    have h7 := W.meets_mono v' h4 h1.lt.le
    rw [h5, Who.past_6, (W.who_mate m).w, ← Who.past_6, ← h6] at h7
    rcases h3 with h3 | ⟨h3, h8⟩
    · omega
    · rcases Nat.lt_or_eq_of_le h4 with h4 | h4
      · have h9 := W.meets_mono v' (show W.gate v' + 1 ≤ i' from h4) h1.lt.le
        obtain ⟨hx, it, k1, k2, k3⟩ := item v'
        have hs : it ∈ (W.who v').goes.stops := List.mem_filter.2 ⟨k1, by
          have : (lines 462).2.mask.isSome = true := by decide +kernel
          rw [Item.stop, k3]; exact this⟩
        have hc := Guide.count (W := W.toGuide) v' hx (o := 1) W.goes_len (show W.gate v' + 1 ≤ _ from h4.trans_le h1.lt.le) ((W.paid_at h1).mono h4)
        have hm : 0 < (W.who v').goes.met 1 := by
          unfold Tag.met; exact List.length_pos_of_mem (List.mem_filter.2 ⟨hs, by rw [k2]; rfl⟩)
        rw [show 6 - (W.who v').skip + (W.who v').skip = 6 by have := W.skip_le v'; omega, Who.past_6, (W.who_mate m).w, ← Who.past_6, ← h6] at hc
        change (W.st v' (W.gate v' + 1)).meets = _ + (W.who v').goes.met 1 at hc
        omega
      · rw [pc h1 h4.symm] at h8
        have : (lines 462).2.mask.isSome = true := by decide +kernel
        rw [h8] at this; cases this
  refine Nat.lt_of_le_of_ne (W.no_early hT st hu h) fun hi => ?_
  have hpc := pc h hi.symm
  refine W.no_block st h (ready hu h hi.symm) (by rw [hpc]; rfl) fun v hv hc => ?_
  obtain ⟨hx, it, h1, h2, h3⟩ := item v
  have go : W.gate v < (X.all v).length ∧ X.Here v (W.gate v) ∧ (X.Here v (W.gate v + 1) ∨ ∃ j a, X.Halts v (W.gate v) j a ∧ ¬W.AtMeet v (W.gate v) a) := by
    rcases st.stands v (hv.trans hu) with hL | ⟨i', j', a', h'⟩
    · obtain ⟨n, l, x, o, k1, k2, k3, k4, k5, k6⟩ := W.left_leg hL
      have : W.gate v < n := by
        have h7 : 7 ≤ l + (W.who v).skip := by
          by_contra hc
          have k1 : (W.who v).sched (l + (W.who v).skip) = some x := k1
          unfold Who.sched at k1; rw [ite_eq_left (by omega)] at k1; cases k1
          rcases Nat.lt_or_eq_of_le (show l + (W.who v).skip ≤ 6 by omega) with h | h
          · have := (W.who v).early_opens h; change (W.who v).early _ = _ at k2; rw [k2] at this; cases this
          · have := (W.who v).goes_go; rw [h] at k2; change (W.who v).goes = _ at k2; rw [k2] at this; cases this
        have := W.gate_first h7; omega
      exact ⟨by omega, k6.mono this.le, .inl (k6.mono this)⟩
    · have h4 := W.no_early hT st (hv.trans hu) h'
      refine ⟨h4.trans_lt h'.lt, h'.here.mono h4, ?_⟩
      rcases Nat.lt_or_eq_of_le h4 with h4 | rfl
      · exact .inl (h'.here.mono h4)
      · exact .inr ⟨_, _, h', ready (hv.trans hu) h' rfl⟩
  obtain ⟨e, y, he⟩ := W.comes_there go.1 hx h1 (i := W.gate v) (by rw [h2]; rfl) (by rw [h3]; rfl) go.2.2
  exact ⟨_, e, y, by rw [W.crossed_gate go.1 go.2.1, ← hi, W.crossed_gate (hi ▸ h.lt) (hi ▸ h.here)], he⟩

/-- **A warp below 16 is through its loop** where it halts. -/
theorem through (st : X.Stops κ) (hu : u.1 = κ) (h : X.Halts u i j a) (h16 : (W.who u).w < 16) : W.base u (7 + (W.who u).turns - (W.who u).skip) ≤ i := by
  have after : ∀ {v i j a}, v.1 = κ → X.Halts v i j a → W.gate v < i := fun hv h => W.entered hT st hv h
  have hs := W.skip_le u
  by_contra hc
  obtain ⟨l, x, o, h1, h2, h3, -⟩ := W.leg_of h
  have hl : l + (W.who u).skip < 7 + (W.who u).turns := by
    by_contra hl
    have := W.base_mono u (show 7 + (W.who u).turns - (W.who u).skip ≤ l by omega)
    omega
  have key : ∀ {v : Threads S} {i j a}, v.1 = κ → (W.who v).w < 16 → X.Halts v i j a → ¬W.AtMeet v i a → ∀ {l x o}, W.tag v l = some x → o < x.1.log.len → i = W.base v l + o → l + (W.who v).skip < 7 + (W.who v).turns → False := fun {v i j a} hv hw h hno {l x o} h1 h2 h3 h4 => by
    obtain ⟨m, H⟩ := W.calm h hno (after hv h) hw h1 h2 h3 h4
    exact W.no_hop st after _ hv H rfl
  by_cases hno : W.AtMeet u i a
  · obtain ⟨l', x', it, H⟩ := W.halts_met h hno
    obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u H.tag)
    have hit := (walk_o hf).2 it (List.mem_filter.1 H.mem).1
    obtain ⟨rfl, -⟩ := W.leg_one u h1 H.tag h2 hit.2 (h3.symm.trans H.step)
    have h6 : 6 ≤ l + (W.who u).skip := by
      by_contra hc
      have := W.base_lt u h1 (j' := 6 - (W.who u).skip) (by omega)
      have := after hu h
      unfold gate at this; omega
    obtain ⟨v, i', j', a', m, k1, k2, k3⟩ := W.behind st _ hu h hno rfl
    obtain ⟨l', x', o', g1, g2, g3, -⟩ := W.leg_of k1
    exact key (m.launch.trans hu) ((W.who_mate m).w ▸ h16) k1 k2 g1 g2 g3 (W.in_loop m h16 H h6 hl k1 k2 (by omega) g1 g2 g3)
  · exact key hu h16 h hno h1 h2 h3 hl

/-- Each addition to a counter of the launch is there. -/
theorem all_counted (st : X.Stops κ) (hv : v.1 = κ) {j : Nat} {b : Spot} {o : Nat} {c : Which} (h : W.Counting v j b o c) : ∃ e, W.Fills v.1.val (c.word (W.who v) b) ((W.who v).seat b c) e := by
  rcases st.stands v hv with hL | ⟨i, k, a, H⟩
  · obtain ⟨e, he, -⟩ := W.left_there hL h; exact ⟨e, he⟩
  · obtain ⟨t, h1, -, h2⟩ := h.within
    have hs := W.skip_le v
    have h3 := W.base_next v h1
    have h4 := h.told.turn.2
    have hi : W.base v j + o + 1 ≤ i := by
      by_cases h16 : (W.who v).w < 16
      · have h5 := W.through hT st hv H h16
        have h6 := W.base_mono v (show j + 1 ≤ 7 + (W.who v).turns - (W.who v).skip by omega)
        dsimp only at h3; omega
      · have h5 : j + (W.who v).skip < 6 := by
          have h7 := h.told
          generalize j + (W.who v).skip = q at h7
          cases h7 <;> omega
        have h6 := W.base_mono v (show j + 1 ≤ 6 - (W.who v).skip by omega)
        have h7 := W.entered hT st hv H
        unfold gate at h7; dsimp only at h3; omega
    obtain ⟨e, he, -⟩ := h.there (by have := H.lt; omega) (H.here.mono hi)
    exact ⟨e, he⟩

/-- **Nobody stops at a poll.** -/
theorem no_poll (st : X.Stops κ) (hu : u.1 = κ) (h : X.Halts u i j a) {l : Nat} {x : Tag × Spot} (hx : W.tag u l = some x) {it : Item} (hit : it ∈ x.1.log.items) (hi : i = W.base u l + it.o) (hp : it.asked.isSome = true) : False := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hp
  have h1 := of_decide_eq_true (List.all_eq_true.1 asks_all _ (Tag.mem_all _ (W.tag_ok u hx)))
  have h2 := List.mem_filterMap.2 ⟨it, hit, hy⟩
  rw [h1] at h2
  obtain ⟨c, h3, rfl⟩ := List.mem_map.1 h2
  have A : W.Asks u l x it c := ⟨hx, Option.mem_toList.1 h3, hit, hy⟩
  subst hi
  exact A.no_halt (A.small h.lt.le h.here) (fun v j' b o c' hv hc _ => by
    obtain ⟨e, he⟩ := W.all_counted hT st (hv.trans hu) hc
    rename_i hw
    rw [hv, hw] at he; exact ⟨e, he⟩) h

/-- Where a thread halts past the first barrier, and not for its warp: at a group's barrier or at the block's last. -/
theorem where_left (st : X.Stops κ) (hu : u.1 = κ) (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) :
    (W.st u i).pc = 4179 ∨ ∃ l x g it, W.tag u l = some x ∧ x.1 = .postOut g ∧ it ∈ x.1.log.items ∧ i = W.base u l + it.o ∧ isBar (lines it.pc).2 = true ∧ (W.st u i).pc = it.pc := by
  obtain ⟨l, x, it, h1, h2, h3, hI, -⟩ := W.halts_step h
  have hg := W.entered hT st hu h
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 late_waits _ (Tag.mem_all _ (W.tag_ok u h1))) it h2
  rw [← hI.pc, (W.halts_wait h hno).1, Bool.not_true, Bool.false_or, hI.pc] at h4
  simp only [Bool.or_eq_true, Nat.beq_eq] at h4
  have hs := W.skip_le u
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u h1)
  have hlen : it.o < x.1.log.len := ((walk_o hf).2 it h2).2
  rcases h4 with ((((((h4 | h4) | h4) | h4) | h4) | h4) | h4)
  · exfalso
    have h5 : l + (W.who u).skip < 6 := by
      have h5 := Who.at_of (W.fits u).w h1
      obtain ⟨t, b⟩ := x
      cases t <;> first | (cases h4; done) | (simp only [Who.At] at h5; omega)
    have := W.base_lt u h1 (j' := 6 - (W.who u).skip) (by omega)
    unfold gate at hg; omega
  · exfalso
    rw [Bool.and_eq_true, Nat.beq_eq] at h4
    have := Who.goes_at (show (W.who u).sched _ = some x from h1) h4.1
    have : l = 6 - (W.who u).skip := by omega
    subst this; unfold gate at hg; omega
  · exact (W.no_free h hno (hI.pc.trans h4)).elim
  · exact .inl (hI.pc.trans h4)
  · rw [Bool.and_eq_true] at h4
    obtain ⟨h4, h5⟩ := h4
    refine .inr ⟨l, x, ?_⟩
    split at h5
    · next g hx => exact ⟨g, it, h1, hx, h2, h3, h4, hI.pc⟩
    · cases h5
  · exact (W.no_poll hT st hu h h1 h2 h3 h4).elim
  · obtain ⟨m, h5, h6⟩ := List.any_eq_true.1 h4
    rw [Bool.and_eq_true, Nat.beq_eq] at h6
    exact (W.no_hop st (fun hv h => W.entered hT st hv h) _ hu (W.halts_hop h ⟨l, x, h1, h5, by omega⟩ h6.2) rfl).elim

omit hT in
/-- The leg of the groups' barriers. -/
theorem post_leg (h4 : 4 ≤ (W.who v).w) (h12 : (W.who v).w < 12) : W.tag v (7 + (W.who v).turns - (W.who v).skip) = some (.postOut ((W.who v).w / 4 - 1), (W.who v).done) := by
  have hs := W.skip_le v
  unfold Guide.tag
  rw [show 7 + (W.who v).turns - (W.who v).skip + (W.who v).skip = 7 + (W.who v).turns + 0 by omega, Who.sched_tail]
  unfold Who.tail
  rw [ite_eq_right (by omega), ite_eq_left h12]; rfl

omit hT in
private theorem group_item {g : Nat} (hg : g < 2) {it : Item} (hit : it ∈ (Tag.postOut g).log.items) : it.pc ≠ 4179 ∧ (isBar (lines it.pc).2 = true → (lines it.pc).2.mask.isSome = true ∧ ∃ n < 2, it.o = 2 * n ∧ (Tag.postOut g).met it.o = 2 * n) := by
  have h1 := List.all_eq_true.1 group_all (.postOut g) (Tag.mem_all _ (by interval_cases g <;> rfl))
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 it hit
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h2
  refine ⟨fun e => by rw [e] at h2; exact absurd h2.1 (by decide), fun hb => ?_⟩
  rcases h2.2 with h3 | ⟨h3, h4 | h4⟩
  · rw [hb] at h3; cases h3
  · exact ⟨h3, 0, by omega, h4⟩
  · exact ⟨h3, 1, by omega, h4⟩

omit hT in
/-- What a step at a group's barrier is, and how often the warp has met. -/
theorem at_line {b : BarId} {n : Nat} (hA : W.At u b i n) (hi : i < (X.all u).length) (hh : X.Here u i) : (lines (W.st u i).pc).2 = .bar (.imm b.val) (.imm 128) .sync ∧ (lines (W.st u i).pc).2.mask.isSome = true ∧ (W.st u i).pc ≠ 4179 ∧
    (W.st u i).meets = (W.who u).past (7 + (W.who u).turns) + 2 * n ∧ i = W.base u (7 + (W.who u).turns - (W.who u).skip) + 2 * n ∧ 2 * n < (Tag.postOut (b.val - 1)).log.len := by
  obtain ⟨j, x, h1, it, h2, h3, h4, h5⟩ := hA.item
  obtain ⟨j', x', h1', ⟨g, h6, h7, h8⟩, h9, h10⟩ := id hA
  obtain ⟨p1, p2, p3, p4⟩ := (W.who u).post_at h1' h7
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u h1)
  have hlen : it.o < x.1.log.len := ((walk_o hf).2 it h2).2
  obtain ⟨b', m, h11, h12, -, h13⟩ := Tag.bar_item (W.tag_ok u h1) h2 h4
  rw [h5] at h12; cases h12
  obtain ⟨g', h14, h15, h16, -⟩ : ∃ g < 2, x.1 = .postOut g ∧ b.val = g + 1 ∧ ∃ m < 2, it.o = 2 * m := by
    rcases h13 with ⟨-, h13⟩ | ⟨-, h13⟩
    · cases h13
    · exact h13
  have hs := W.skip_le u
  have q1 := ((W.who u).post_at h1 h15).1
  obtain rfl : j = j' := by omega
  have ho : it.o = 2 * n := by omega
  have I := (W.leg u h1 (m := it.o) (by omega) (by rw [← h3]; exact W.paid u i hi.le hh)).item it h2 le_rfl (by omega)
  rw [← h3] at I
  obtain ⟨r1, r2⟩ := group_item h14 (h15 ▸ h2)
  obtain ⟨r3, n', -, r4, r5⟩ := r2 h4
  have hc := Guide.count (W := W.toGuide) u h1 (o := it.o) hlen.le (h3 ▸ hi.le) (h3 ▸ W.paid u i hi.le hh)
  rw [← h3, q1, h15, r5, ← r4, ho] at hc
  rw [I.pc]
  refine ⟨h11, r3, r1, hc, by rw [show 7 + (W.who u).turns - (W.who u).skip = j by omega]; exact h10, ?_⟩
  rw [show b.val - 1 = g' by omega, ← h15, ← ho]; exact hlen

omit hT in
/-- A lane that has the step, or halts there at its own wait, has arrived. -/
theorem group_there {b : BarId} {n : Nat} (hA : W.At v b i n) (hi : i < (X.all v).length) (h : X.Here v (i + 1) ∨ ∃ j a, X.Halts v i j a ∧ ¬W.AtMeet v i a) :
    ∃ e y, X.H.ev e = .own v (v, i) 2 (bArr v.1.val v.2.1.val b 128 y) := by
  rcases h with h | ⟨j, a, h, hno⟩
  · obtain ⟨y, -, e, -, he, -⟩ := hA.events hi h; exact ⟨e, y, he⟩
  · have hl := (W.at_line hA hi h.here).1
    obtain ⟨b', m, y, -, e, h16, h1, he, -⟩ := W.halts_bar h hno (by rw [hl]; rfl)
    rw [hl] at h1; cases h1
    exact ⟨e, y, he⟩

/-- Where a halt past the loop is at a group's barrier, or after them. -/
theorem group_or (st : X.Stops κ) (hu : u.1 = κ) (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) (h4 : 4 ≤ (W.who u).w) (h12 : (W.who u).w < 12) :
    (∃ (b : BarId) (n : Nat), W.At u b i n) ∨ (W.st u i).pc = 4179 ∧ (W.who u).past (7 + (W.who u).turns) + 3 ≤ (W.st u i).meets := by
  rcases W.where_left hT st hu h hno with h1 | ⟨l, x, g, it, h1, h2, h3, h5, h6, -⟩
  · refine .inr ⟨h1, ?_⟩
    obtain ⟨l, x, o, k1, k2, k3, k4⟩ := W.leg_of h
    have hs := W.skip_le u
    have hx := W.post_leg h4 h12
    have hb := W.through hT st hu h (by omega)
    have hg : (W.who u).w / 4 - 1 < 2 := by omega
    have hl : 7 + (W.who u).turns - (W.who u).skip < l := by
      by_contra hc
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h | h
      · have := W.base_lt u k1 h; omega
      · subst h
        cases hx.symm.trans k1
        obtain ⟨l', x', it, g1, g2, g3, hI, -⟩ := W.halts_step h
        obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u g1)
        obtain ⟨rfl, -⟩ := W.leg_one u k1 g1 k2 ((walk_o hf).2 it g2).2 (k3.symm.trans g3)
        cases k1.symm.trans g1
        exact (group_item hg g2).1 (hI.pc.symm.trans h1)
    have h7 := (W.who u).past_mono (show 7 + (W.who u).turns + 1 ≤ l + (W.who u).skip by omega)
    have h8 : (W.who u).past (7 + (W.who u).turns + 1) = (W.who u).past (7 + (W.who u).turns) + 3 := by
      change _ + _ = _
      have : (W.who u).sched (7 + (W.who u).turns) = some (.postOut ((W.who u).w / 4 - 1), (W.who u).done) := by
        have : (W.who u).sched (7 + (W.who u).turns - (W.who u).skip + (W.who u).skip) = _ := hx
        rwa [show 7 + (W.who u).turns - (W.who u).skip + (W.who u).skip = 7 + (W.who u).turns by omega] at this
      rw [this]
      generalize (W.who u).w / 4 - 1 = g at hg
      interval_cases g <;> rfl
    omega
  · left
    have hg : g < 2 := by
      have := (W.who u).post_at h1 h2; omega
    obtain ⟨-, r⟩ := group_item hg (h2 ▸ h3)
    obtain ⟨-, n, hn, h7, -⟩ := r h6
    exact ⟨⟨g + 1, by omega⟩, n, l, x, h1, ⟨g, hg, h2, rfl⟩, hn, by omega⟩

/-- **Nobody stops at a group's barrier.** -/
theorem no_group (st : X.Stops κ) : ∀ (n : Nat) {u : Threads S} {i j : Nat} {a : Access Loc Empty .thread} {b : BarId}, u.1 = κ → X.Halts u i j a → ¬W.AtMeet u i a → W.At u b i n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u i j a b hu h hno hA
  have hl := (W.at_line hA h.lt h.here).1
  obtain ⟨b', m', w, w', e, h16, q1, he, rfl, -⟩ := W.halts_bar h hno (by rw [hl]; rfl)
  rw [hl] at q1; cases q1
  have arr : W.barP.arr ⟨u.1, u.2.1.val, b⟩ n (u.2.2.val % 128) e := ⟨u, i, w, rfl, rfl, hA, rfl, he⟩
  obtain ⟨z, hz⟩ := W.bar_word ⟨e, .inl ⟨_, _, arr⟩⟩
  have hrv : X.H.rv e = w := by simp [Exec.rv, Exec.acc?, he, Op.rv?]
  refine Run.Halts.phase (u := u) (i := i) (j := j) st W.bar_rules hz rfl (x := e) arr (fp := [barOf u.1.val u.2.1.val b]) (sm := .strong .acquire .cta) (v := w') (by rw [hrv]; exact h) (fun l => by
    rw [← (hz.arr e ⟨_, _, arr⟩) l]; unfold Exec.In; rw [fp_own he]; rfl) fun p hp => ?_
  have hp : p < 128 := hp
  have hwb := hA.warp
  let v : Threads S := ⟨u.1, u.2.1, ⟨128 * b.val + p, by rw [show S.launches[u.1].ℓ.nthreads = 768 from (X.setup u.1).nthreads]; omega⟩⟩
  have hv : v.1 = κ := hu
  have hwv : (W.who v).w = (128 * b.val + p) / 32 := W.isW v
  have hs := W.skip_le v
  have h4 : 4 ≤ (W.who v).w ∧ (W.who v).w < 12 ∧ (W.who v).w / 4 - 1 = b.val - 1 := by rw [hwv]; omega
  have hx := W.post_leg h4.1 h4.2.1
  obtain ⟨iv, hiv⟩ : ∃ iv, iv = W.base v (7 + (W.who v).turns - (W.who v).skip) + 2 * n := ⟨_, rfl⟩
  have hn : n < 2 := by obtain ⟨_, _, _, _, h, _⟩ := hA; exact h
  have hAv : W.At v b iv n := ⟨_, _, hx, ⟨b.val - 1, by omega, by rw [h4.2.2], by omega⟩, hn, hiv⟩
  have hlen := (W.at_line hA h.lt h.here).2.2.2.2.2
  suffices H : iv < (X.all v).length ∧ (X.Here v (iv + 1) ∨ ∃ j a, X.Halts v iv j a ∧ ¬W.AtMeet v iv a) by
    obtain ⟨e', y, he'⟩ := W.group_there hAv H.1 H.2
    exact ⟨e', v, iv, y, rfl, rfl, hAv, by change p = (128 * b.val + p) % 128; omega, he'⟩
  rcases st.stands v hv with hL | ⟨i', j', a', h'⟩
  · obtain ⟨n', l, x, o, k1, k2, k3, k4, k5, k6⟩ := W.left_leg hL
    have h5 := Who.exit_late (by omega) (show (W.who v).sched _ = some x from k1) k2
    have : 7 + (W.who v).turns - (W.who v).skip < l := by
      rcases Nat.lt_or_eq_of_le (show 7 + (W.who v).turns - (W.who v).skip ≤ l by omega) with h | h
      · exact h
      · subst h; cases hx.symm.trans k1; cases k2
    have h6 := W.base_lt v hx this
    dsimp only at h6; rw [h4.2.2] at h6
    exact ⟨by omega, .inl (k6.mono (by omega))⟩
  · by_cases hlt : iv < i'
    · exact ⟨hlt.trans h'.lt, .inl (h'.here.mono hlt)⟩
    have hle := Nat.le_of_not_lt hlt
    have hb := W.through hT st hv h' (by omega)
    -- whoever halts before is at the barrier's earlier phase, or waits for one who is
    by_cases hat : W.AtMeet v i' a'
    · exfalso
      obtain ⟨v', i2, j2, a2, m, k1, k2, k3⟩ := W.behind st _ hv h' hat rfl
      have M := W.who_mate m
      have hpast : (W.who v').past (7 + (W.who v').turns) = (W.who v).past (7 + (W.who v).turns) := by
        rw [Who.turns_alike M (by omega), Who.past_alike M (by omega)]
      -- the halting lane has met at most as often as at the barrier
      have hup : (W.st v i').meets ≤ (W.who v).past (7 + (W.who v).turns) + 2 * n := by
        obtain ⟨l, x, o, g1, g2, g3, g4⟩ := W.leg_of h'
        obtain rfl : l = 7 + (W.who v).turns - (W.who v).skip := by
          rcases Nat.lt_trichotomy l (7 + (W.who v).turns - (W.who v).skip) with h | h | h
          · have := W.base_lt v g1 h; omega
          · exact h
          · have := W.base_lt v hx h; dsimp only at this; rw [h4.2.2] at this; omega
        cases hx.symm.trans g1
        obtain ⟨_, _, r1, it, r2, r3, r4, -⟩ := hAv.item
        obtain ⟨cfg, f, hf⟩ := (W.route_ok v).checked (W.route_some v r1)
        obtain ⟨rfl, r5⟩ := W.leg_one v hx r1 (o := 2 * n) (by dsimp only; rw [h4.2.2]; exact hlen) ((walk_o hf).2 it r2).2 (hiv.symm.trans r3)
        cases hx.symm.trans r1
        obtain ⟨-, n', -, r6, r7⟩ := (group_item (by omega) r2).2 r4
        have := Tag.met_mono (.postOut ((W.who v).w / 4 - 1)) (show o ≤ it.o by omega)
        rw [show 7 + (W.who v).turns - (W.who v).skip + (W.who v).skip = 7 + (W.who v).turns by omega] at g4
        dsimp only at g4; omega
      rcases W.group_or hT st (m.launch.trans hv) k1 k2 (by rw [M.w]; omega) (by rw [M.w]; omega) with ⟨b2, n2, hA2⟩ | ⟨-, h7⟩
      · obtain ⟨-, r1, -, r2, -⟩ := W.at_line hA2 k1.lt k1.here
        by_cases h8 : n2 < n
        · exact ih n2 h8 (m.launch.trans hv) k1 k2 hA2
        · rcases k3 with k3 | ⟨-, k3⟩
          · omega
          · rw [k3] at r1; cases r1
      · rcases k3 with k3 | ⟨k3, -⟩ <;> omega
    · rcases W.group_or hT st hv h' hat h4.1 h4.2.1 with ⟨b2, n2, hA2⟩ | ⟨h7, -⟩
      · obtain ⟨-, r1, -, r2, r3, -⟩ := W.at_line hA2 h'.lt h'.here
        by_cases h8 : n2 < n
        · exact (ih n2 h8 hv h' hat hA2).elim
        · obtain rfl : i' = iv := by omega
          exact ⟨h'.lt, .inr ⟨_, _, h', hat⟩⟩
      · exfalso
        obtain ⟨l, x, it, g1, g2, g3, hI, -⟩ := W.halts_step h'
        obtain ⟨cfg, f, hf⟩ := (W.route_ok v).checked (W.route_some v g1)
        have hl' : it.o < x.1.log.len := ((walk_o hf).2 it g2).2
        obtain rfl : l = 7 + (W.who v).turns - (W.who v).skip := by
          rcases Nat.lt_trichotomy l (7 + (W.who v).turns - (W.who v).skip) with h | h | h
          · have := W.base_lt v g1 h; omega
          · exact h
          · have := W.base_lt v hx h; dsimp only at this; rw [h4.2.2] at this; omega
        cases hx.symm.trans g1
        exact (group_item (by omega) g2).1 (hI.pc.symm.trans h7)

/-- **Nobody stops.** -/
theorem no_stop (st : X.Stops κ) : False := by
  -- one halts at the last barrier
  have down : ∀ {v : Threads S} {i j a}, v.1 = κ → X.Halts v i j a → ¬W.AtMeet v i a → (W.st v i).pc = 4179 := fun {v i j a} hv h hno => by
    rcases W.where_left hT st hv h hno with h1 | ⟨l, x, g, it, h1, h2, h3, h5, h6, -⟩
    · exact h1
    · exfalso
      have hg : g < 2 := by
        have := (W.who v).post_at h1 h2; omega
      obtain ⟨-, n, hn, h7, -⟩ := (group_item hg (h2 ▸ h3)).2 h6
      exact W.no_group hT st n hv h hno (b := ⟨g + 1, by omega⟩) ⟨l, x, h1, ⟨g, hg, h2, rfl⟩, hn, by omega⟩
  obtain ⟨u, hu, i, j, a, h, hno⟩ : ∃ u, u.1 = κ ∧ ∃ i j a, X.Halts u i j a ∧ ¬W.AtMeet u i a := by
    obtain ⟨u, hu, i, j, a, h⟩ := st.some_
    by_cases hat : W.AtMeet u i a
    · obtain ⟨v, i', j', a', m, h1, h2, -⟩ := W.behind st _ hu h hat rfl
      exact ⟨v, m.launch.trans hu, i', j', a', h1, h2⟩
    · exact ⟨u, hu, i, j, a, h, hat⟩
  have hp := down hu h hno
  obtain ⟨_, _, _, _, e, _, -, he, -⟩ := W.halts_bar h hno (by rw [hp]; exact last_meets.2)
  refine W.no_block st h hno (by rw [hp]; rfl) fun v hv hc => ?_
  have hv := hv.trans hu
  suffices H : ∃ i' l x it, W.tag v l = some x ∧ it ∈ x.1.log.items ∧ W.base v l + it.o = i' ∧ it.pc = 4179 ∧ i' < (X.all v).length ∧ (X.Here v (i' + 1) ∨ ∃ j a, X.Halts v i' j a ∧ ¬W.AtMeet v i' a) by
    obtain ⟨i', l, x, it, h1, h2, h3, h4, h5, h6⟩ := H
    obtain ⟨e', y, he'⟩ := W.comes_there h5 h1 h2 h3 (by rw [h4]; rfl) h6
    have I := (W.leg v h1 (m := it.o) (by omega) (by rw [h3]; exact W.paid v i' h5.le (Run.here he'))).item it h2 le_rfl (by omega)
    rw [h3] at I
    exact ⟨i', e', y, by rw [W.crossed_last he hp, W.crossed_last he' (I.pc.trans h4)], he'⟩
  rcases st.stands v hv with hL | ⟨i', j', a', h'⟩
  · obtain ⟨n, l, x, o, k1, k2, k3, rfl, k5, k6⟩ := W.left_leg hL
    have hs := W.skip_le v
    have h1 : 7 ≤ l + (W.who v).skip := by
      have h5 := Who.at_of (W.fits v).w k1
      obtain ⟨t, b⟩ := x
      dsimp only at k2; subst k2
      simp only [Who.At] at h5; omega
    obtain ⟨y, h2, h3⟩ := Who.linked (W.fits v) (j := l - 1 + (W.who v).skip) (show (W.who v).sched _ = some x by rw [show l - 1 + (W.who v).skip + 1 = l + (W.who v).skip by omega]; exact k1)
    have h4 := List.all_eq_true.1 exit_last _ (Tag.mem_all _ (Who.okay (W.fits v) h2))
    rw [← k2, h3.next, Bool.not_true, Bool.false_or] at h4
    obtain ⟨it, h5, h6⟩ := List.any_eq_true.1 h4
    have h7 := W.base_next v (show W.tag v (l - 1) = some y from h2)
    rw [show l - 1 + 1 = l by omega] at h7
    obtain ⟨cfg, f, hf⟩ := (W.route_ok v).checked (W.route_some v (show W.tag v (l - 1) = some y from h2))
    have h8 : it.o < y.1.log.len := ((walk_o hf).2 it h5).2
    exact ⟨_, l - 1, y, it, h2, h5, rfl, Nat.eq_of_beq_eq_true h6, by omega, .inl (k6.mono (by omega))⟩
  · by_cases hat : W.AtMeet v i' a'
    · obtain ⟨v', i2, j2, a2, m, k1, k2, k3⟩ := W.behind st _ hv h' hat rfl
      have hp' := down (m.launch.trans hv) k1 k2
      rcases k3 with k3 | ⟨-, k3⟩
      · obtain ⟨m0, h1, h2, x, it, l, H⟩ := Guide.met_at (W := W.toGuide) h'.lt.le (W.paid_at h') k3
        obtain ⟨l2, x2, it2, H2⟩ := W.halts_stop k1 (by rw [hp']; exact last_meets.1)
        have h3 := Who.one_site (W.who_mate m) (show (W.who v).sched _ = some x from H.tag) (show (W.who v').sched _ = some x2 from H2.tag) H.site H2.site (by rw [← H.meets, ← H2.meets, h2])
        have h4 : it2.pc = 4179 := H2.at_.pc.symm.trans hp'
        exact ⟨m0, l, x, it, H.tag, (List.mem_filter.1 H.mem).1, H.step.symm, h3.trans h4, h1.trans h'.lt, .inl (h'.here.mono h1)⟩
      · rw [hp'] at k3; have := last_meets.1; rw [k3] at this; cases this
    · obtain ⟨l, x, it, h1, h2, h3, hI, -⟩ := W.halts_step h'
      exact ⟨i', l, x, it, h1, h2, h3.symm, hI.pc.symm.trans (down hv h' hat), h'.lt, .inr ⟨_, _, h', hat⟩⟩
end Ways
end Lachesis.MegaMhc
