import Kernels.GemmListener.LawsEvents

/-! # Whatever reaches a barrier has a seat there of its own -/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded}

/-- Brings the barriers' places down to numbers. -/
macro "spots" : tactic => `(tactic| (simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt, lead, mate, Entry.InSq, Entry.InStep, Wd.blk, Wd.Ok] at *))

theorem mate_lt {r : Nat} (h : r < 4) : mate r < 4 := by unfold mate; split <;> omega

/-- **What reaches a barrier in use takes a seat**, and does what the seat's update is. -/
theorem seat_of (S : Setup k d) {w : Wd} (hw : w.Ok k) {t : Thread k} {x : Entry} {W V : Nat} (hx : Stand k t.1 (wp t) (ln t) W V x) {up : Upd} (h : Reaches k t.1 x.act (w.place) up) :
    ∃ m p, w.Seat m p t x ∧ up = (w.mode k).upd p ∧ p < (w.mode k).slots := by
  have hc := t.1.isLt
  have hk := S.rk_lt t.1
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have h8 : wp t < 8 := S.wp_lt t
  have near {r c : Nat} (hr : r < 4) (h : bl k t.1 r = c) : bl k t.1 0 = bl k c 0 ∧ rk k c = r := by
    subst h; exact ⟨(S.bl_bl hc hr (by decide)).symm, S.rk_bl hc hr⟩
  have own {c : Nat} (h : bl k t.1 0 = c) (h0 : rk k t.1 = 0) : t.1 = c := by rw [← h, ← h0, S.bl_rk hc]
  unfold Stand at hx
  generalize ha : x.act = a at h hx
  generalize hf : w.place = fp at h
  cases h with
  | @arrive r o tx wr s =>
    dsimp only at hx
    have hr : r < 4 := by
      have h1 := mate_lt hk
      have h2 : lead (rk k t.1) < 4 := by unfold lead; omega
      omega
    cases w <;> simp only [Wd.place] at hf <;> first | exact (by_bar hf.symm).elim | (obtain ⟨hb, ho⟩ := mb_inj hf; obtain ⟨n1, n2⟩ := near hr hb.symm)
    all_goals rcases hx with h | h | h | h | h | h | h | h
    all_goals first | (exfalso; spots; omega) | skip
    case arrive.full.inl c s =>
      obtain ⟨h1, -, rfl, rfl, ⟨⟨h3, -⟩, h4, -⟩, h5, -⟩ := h
      exact ⟨x.g k / 8, 0, ⟨n1, h3, h4, by unfold Entry.g at *; spots; omega, .inl ⟨rfl, h1, n2.symm, _, _, by rw [ha, ho]⟩⟩, rfl, by simp only [Wd.mode, Mode.slots]; omega⟩
    case arrive.full.inr.inr.inr.inr.inr.inr.inr c s =>
      obtain ⟨h1, -, h5, rfl, ⟨⟨h3, -⟩, h4, -⟩, ⟨rfl, -, h6⟩ | ⟨-, h6⟩⟩ := h
      · have e2 : rk k c % 2 = 0 := by rw [n2]; unfold lead; omega
        refine ⟨x.g k / 8, 1, ⟨n1, h3, h4, by unfold Entry.g at *; spots; omega, .inr (.inl ⟨rfl, e2, h1, by change _ = rk k c + 1; rw [n2]; unfold lead; omega, _, _, by rw [ha, ho]; exact congrArg (Act.arrive · _ _ _ _) n2.symm⟩)⟩, ?_, by simp only [Wd.mode, Mode.slots]; omega⟩
        simp [Wd.mode, Mode.upd, e2]
      · exfalso; spots; omega
    case arrive.empty.inr.inr.inr.inr.inr.inr.inr c s =>
      obtain ⟨h1, -, h0, rfl, ⟨⟨h3, -⟩, h4, -⟩, ⟨-, -, h6⟩ | ⟨h5, h6⟩⟩ := h
      · exfalso; spots; omega
      · have h7 : 2 + rk k t.1 / 2 < 2 + 2 * (rk k c % 2) := by omega
        exact ⟨x.g k / 8, _, ⟨n1, h3, h4, by unfold Entry.g at *; spots; omega, .inr ⟨h1, ⟨_, _, by rw [ha, ho]; exact congrArg (Act.arrive · _ _ _ _) n2.symm⟩, by change _ = rk k c % 2; rw [n2]; omega, rfl⟩⟩, (Mode.upd_ring h7).symm, h7⟩
    case arrive.tempty.inr.inr.inr.inr.inr.inl c s =>
      obtain ⟨h1, h2, rfl, ⟨h3, -⟩, -, -, h5⟩ := h
      have h6 : 128 * (rk k t.1 - rk k c) + 32 * (wp t - 4) + ln t < 256 := by rw [n2, h2]; unfold lead; omega
      exact ⟨(x.v - 1) / 4, _, ⟨n1, h1, h3, by spots; omega, h2.symm.trans n2.symm, rfl, _, _, by rw [ha, ho]; exact congrArg (Act.arrive · _ _ _ _) n2.symm⟩, (Mode.upd_ring h6).symm, h6⟩
    case arrive.ans.inr.inr.inr.inl c s =>
      obtain ⟨h1, h2, h3, h4, rfl, ⟨h5, -⟩, -, -, h6⟩ := h
      exact ⟨(x.v - 1) / 2, 0, ⟨n1, h2, h1, h5, by spots; omega, .inl ⟨rfl, h4.symm.trans n2.symm, _, _, by rw [ha, ho, h4]⟩⟩, rfl, show 0 < 2 by decide⟩
    case arrive.back.inr.inr.inr.inr.inl c s =>
      obtain ⟨rfl, rfl, ⟨h3, -⟩, h4, h5⟩ := h
      have h6 : Wd.readAt (rk k t.1) (wp t) (ln t) < 802 := by
        unfold Wd.readAt; split_ifs <;> omega
      exact ⟨(x.v - 1) / 2, _, ⟨n1, h3, by spots; omega, rfl, _, _, by rw [ha, ho]⟩, (Mode.upd_ring h6).symm, h6⟩
    case arrive.go.inr.inl c s =>
      obtain ⟨h1, h2, rfl, rfl, ⟨h3, -⟩, -, -, h4⟩ := h
      exact ⟨(x.v - 1) / 2, ln t, ⟨own hb.symm h2, h1, h3, by spots; omega, rfl, _, _, by rw [ha, ho]⟩, (Mode.upd_ring hln).symm, hln⟩
    case arrive.asked.inr.inr.inl c s =>
      obtain ⟨h1, h2, rfl, rfl, ⟨h3, -⟩, -, -, h4⟩ := h
      exact ⟨(x.v - 1) / 2, ln t, ⟨own hb.symm h2, h1, h3, by spots; omega, rfl, _, _, by rw [ha, ho]⟩, (Mode.upd_ring hln).symm, hln⟩
    case arrive.gone.inr.inr.inr.inr.inr.inr.inl c =>
      obtain ⟨h1, h2, rfl, -, -, -, h4⟩ := h
      refine ⟨0, ln t, ⟨n1, h1, rfl, ?_, rfl, _, _, by rw [ha, h4]; exact congrArg (Act.arrive · _ _ _ _) n2.symm⟩, (Mode.upd_ring hln).symm, hln⟩
      show _ = mate (rk k c)
      rw [n2, h2]; unfold mate; split <;> split <;> omega
  | @barArr b n =>
    obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := hx
    cases w <;> simp only [Wd.place] at hf <;> first | exact (by_bar hf).elim | skip
    cases hf
    exact ⟨0, ln t, ⟨rfl, .inl ⟨rfl, rfl, by rw [ite_eq_left h1], .inl ha⟩⟩, rfl, by simp [Wd.mode, Mode.slots]; omega⟩
  | @barSync b n =>
    cases w <;> simp only [Wd.place] at hf <;> first | exact (by_bar hf).elim | skip
    cases hf
    obtain ⟨h1, h2, ⟨rfl, rfl, h3, h4⟩ | ⟨rfl, rfl, h3, h4⟩⟩ := hx
    · exact ⟨0, 32 * (wp t - 3) + ln t, ⟨rfl, .inl ⟨rfl, rfl, by rw [ite_eq_right (by omega)], .inr ha⟩⟩, rfl, by simp [Wd.mode, Mode.slots]; omega⟩
    · exact ⟨_, 32 * (wp t - 4) + ln t, ⟨rfl, .inr ⟨rfl, h1, rfl, ha, rfl⟩⟩, rfl, by simp [Wd.mode, Mode.slots]; omega⟩
  | @ask r s hr =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
    cases w <;> simp only [Wd.place] at hf <;> first | exact (by_bar hf.symm).elim | (obtain ⟨hb, ho⟩ := mb_inj hf; obtain ⟨n1, n2⟩ := near hr hb.symm)
    all_goals first | (exfalso; spots; omega) | skip
    case ask.ans c s' =>
      exact ⟨(x.v - 1) / 2, 1, ⟨n1, h2, h1, h4.1, by spots; omega, .inr ⟨rfl, by rw [ha]; congr 1; spots; omega⟩⟩, rfl, show 1 < 2 by decide⟩
  | @load ds r o o' a X Y Z hr =>
    obtain ⟨-, h1, -, ⟨⟨h2, -⟩, h3, -⟩, h4, h5⟩ := hx
    have hds : ∀ r ∈ ds, r < 4 := by
      rcases h5 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp <;> omega
    have hr4 := hds r hr
    cases w <;> simp only [Wd.place] at hf <;> first | exact (by_bar hf.symm).elim | (obtain ⟨hb, ho⟩ := mb_inj hf; obtain ⟨n1, n2⟩ := near hr4 hb.symm)
    all_goals first | (exfalso; spots; omega) | skip
    case load.full c s =>
      suffices h : ∃ q < 3, (Wd.sources r)[q]? = some (rk k t.1, Wd.part x.i) by
        obtain ⟨q, hq, h⟩ := h
        refine ⟨x.g k / 8, 2 - rk k c % 2 + q, ⟨n1, h2, h3, by unfold Entry.g at *; spots; omega, .inr (.inr ⟨q, rfl, h1, ⟨_, _, _, _, _, _, by rw [ha, ho]⟩, by show (Wd.sources (rk k c))[q]? = _; rw [n2]; exact h⟩)⟩, (Wd.upd_full hq).symm, by simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega⟩
      clear ha hf ho h4 hds
      have p0 : x.i = (if x.j ≤ 8 then 471 else 529) → Wd.part x.i = 0 := fun h => by rw [h]; split <;> rfl
      have p1 : x.i = (if x.j ≤ 8 then 477 else 535) → Wd.part x.i = 1 := fun h => by rw [h]; split <;> rfl
      generalize rk k t.1 = R at *
      rcases h5 with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [p0 h]; exact ⟨R / 2, by omega, by simp at hr; interval_cases R <;> rcases hr with rfl | rfl <;> rfl⟩
      · rw [p1 h]; simp at hr; subst hr; exact ⟨2, by decide, rfl⟩
  | @commit ds r o hr =>
    obtain ⟨h1, h2, -, h⟩ := hx
    have hr4 : r < 4 := by
      rcases h with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩
      · simp at hr; omega
      · simp at hr; omega
    cases w <;> simp only [Wd.place] at hf <;> first | exact (by_bar hf.symm).elim | (obtain ⟨hb, ho⟩ := mb_inj hf; obtain ⟨n1, n2⟩ := near hr4 hb.symm)
    all_goals rcases h with ⟨h3, h4, h5, h6⟩ | ⟨h3, h4, -, h5, h6⟩
    all_goals first | (exfalso; spots; omega) | skip
    case commit.empty.inl c s =>
      subst h6
      have h7 : (rk k t.1 = 0 ∨ rk k t.1 = 2) := by omega
      have h8 : rk k t.1 / 2 < 2 + 2 * (rk k c % 2) := by omega
      exact ⟨x.g k / 8, _, ⟨n1, h3.1.1, h3.2.1, by unfold Entry.g at *; spots; omega, .inl ⟨h1, by rw [ha, ho], by omega, by omega⟩⟩, (Mode.upd_ring h8).symm, h8⟩
    case commit.tfull.inr c s =>
      subst h6
      refine ⟨(x.v - 1) / 4, 0, ⟨n1, h1, h3.1, by spots; omega, ?_, rfl, _, by rw [ha, ho]⟩, rfl, by simp [Wd.mode, Mode.slots]⟩
      simp only [Wd.blk, n2]; simp at hr; unfold lead; omega

/-- An entry has one seat at a barrier. -/
theorem seat_det {w : Wd} (hw : w.Ok k) {t : Thread k} {x : Entry} {m p m' p' : Nat} (h : w.Seat m p t x) (h' : w.Seat m' p' t x) : m = m' ∧ p = p' := by
  cases w <;> simp only [Wd.Seat, Wd.Ok] at h h' hw
  case full c s =>
    obtain ⟨-, -, -, h1, h2⟩ := h
    obtain ⟨-, -, -, h1', h2'⟩ := h'
    refine ⟨by omega, ?_⟩
    rcases h2 with ⟨rfl, _, -, _, _, h2⟩ | ⟨rfl, -, _, -, _, _, h2⟩ | ⟨q, rfl, _, ⟨_, _, _, _, _, _, h2⟩, h4⟩ <;> rcases h2' with ⟨rfl, _, -, _, _, h2'⟩ | ⟨rfl, -, _, -, _, _, h2'⟩ | ⟨q', rfl, _, ⟨_, _, _, _, _, _, h2'⟩, h4'⟩ <;>
      first | rfl | omega | (rw [h2] at h2'; cases h2'; done) | skip
    have nd : (Wd.sources (rk k c)).Nodup := by
      have := Nat.mod_lt (rk k c) (by decide : 0 < 2); unfold Wd.sources; simp
    rw [(nd.getElem?_inj (List.getElem?_eq_some_iff.1 h4).1).1 (h4.trans h4'.symm)]
  case ans c s =>
    refine ⟨by omega, ?_⟩
    rcases h.2.2.2.2.2 with ⟨h1, -, _, _, h2⟩ | ⟨h1, h2⟩ <;> rcases h'.2.2.2.2.2 with ⟨h1', -, _, _, h2'⟩ | ⟨h1', h2'⟩ <;> first | omega | (rw [h2] at h2'; cases h2')
  case bar c i =>
    rcases h.2 with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -, h4⟩ <;> rcases h'.2 with ⟨h1', h2', h3', -⟩ | ⟨h1', h2', h3', -, h4'⟩
    · exact ⟨h2.trans h2'.symm, h3.trans h3'.symm⟩
    · rw [h1] at h1'; cases h1'
    · rw [h1] at h1'; cases h1'
    · exact ⟨h4.symm.trans h4', h3.trans h3'.symm⟩
  all_goals exact ⟨by omega, by omega⟩

/-- A step has one number. -/
theorem step_eq {x y : Entry} {V V' : Nat} (hx : x.InStep k V) (hy : y.InStep k V') (h : x.g k = y.g k) : x.v = y.v ∧ x.j = y.j := by
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := hx
  obtain ⟨⟨h1', -⟩, h2', h3'⟩ := hy
  unfold Entry.g at h
  have hS : 0 < steps k := by omega
  have e {v j : Nat} (hj : j < steps k) : (v * steps k + j) / steps k = v ∧ (v * steps k + j) % steps k = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hS, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; exact ⟨rfl, rfl⟩
  have a := e (v := x.v - 1) (j := x.j - 1) (by omega)
  have b := e (v := y.v - 1) (j := y.j - 1) (by omega)
  rw [h] at a
  have := a.1.symm.trans b.1; have := a.2.symm.trans b.2
  omega

/-- The seat of a reader at `back` is no other's; the warp that listens has one reader. -/
theorem seat_inj {r r' w w' l l' : Nat} (hl : l < 32) (hl' : l' < 32) (hr : r < 4) (hr' : r' < 4) (hw : w < 8) (hw' : w' < 8) (h3 : w = 1 → r = 0) (h3' : w' = 1 → r' = 0) (h5 : w = 3 → r % 2 = 1) (h5' : w' = 3 → r' % 2 = 1) (h : Wd.readAt r w l = Wd.readAt r' w' l') : r = r' ∧ w = w' ∧ (w ≠ 3 → l = l') := by
  unfold Wd.readAt at h; split_ifs at h <;> omega

/-- A lap names one place of the list. -/
theorem lap_inj {x y : Entry} (hx : 0 < x.v ∧ x.i ∈ laps k) (hy : 0 < y.v ∧ y.i ∈ laps k) (h : Wd.lap k x = Wd.lap k y) : x.v = y.v ∧ x.i = y.i := by
  have lt {i : Nat} (hi : i ∈ laps k) : (laps k).idxOf i < (laps k).length := List.idxOf_lt_length_iff.2 hi
  change (x.v - 1) * (laps k).length + (laps k).idxOf x.i = (y.v - 1) * (laps k).length + (laps k).idxOf y.i at h
  have h1 := lt hx.2; have h2 := lt hy.2
  have e1 : x.v - 1 = y.v - 1 := by
    have := congrArg (· / (laps k).length) h
    simpa [Nat.mul_comm _ (laps k).length, Nat.mul_add_div (by omega : 0 < (laps k).length), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] using this
  rw [e1] at h
  exact ⟨by omega, List.idxOf_inj hx.2 |>.1 (Nat.add_left_cancel h)⟩

/-- **A seat is one thread's, for one entry of its list.** -/
theorem seat_one (S : Setup k d) {w : Wd} (hw : w.Ok k) {t u : Thread k} {x y : Entry} {L : Nat → Nat → Nat} {V : Nat → Nat} {m p : Nat} (hx : Stand k t.1 (wp t) (ln t) (L t.1 (wp t)) (V (bl k t.1 0)) x) (hy : Stand k u.1 (wp u) (ln u) (L u.1 (wp u)) (V (bl k u.1 0)) y)
    (dx : x.lead = true → ln t = L t.1 (wp t)) (dy : y.lead = true → ln u = L u.1 (wp u)) (h : w.Seat m p t x) (h' : w.Seat m p u y) : t = u ∧ x.v = y.v ∧ x.j = y.j ∧ x.i = y.i := by
  have kt := S.rk_lt t.1; have ku := S.rk_lt u.1
  have lt : ln t < 32 := Nat.mod_lt _ (by decide)
  have lu : ln u < 32 := Nat.mod_lt _ (by decide)
  have wt : wp t < 8 := S.wp_lt t
  have wu : wp u < 8 := by have := S.tid u; change u.2.val / 32 < 8; omega
  have thr (h1 : bl k t.1 0 = bl k u.1 0) (h2 : rk k t.1 = rk k u.1) (h3 : wp t = wp u) (h4 : t.1 = u.1 → ln t = ln u) : t = u := by
    have h5 : t.1 = u.1 := Fin.ext (block_ext S t.1.isLt u.1.isLt h1 h2)
    have h6 := h4 h5
    exact Prod.ext h5 (Fin.ext (by change t.2.val / 32 = u.2.val / 32 at h3; change t.2.val % 32 = u.2.val % 32 at h6; omega))
  have elect (h1 : t.1 = u.1) (h2 : wp t = wp u) (h3 : ln t = L t.1 (wp t)) (h4 : ln u = L u.1 (wp u)) : ln t = ln u := by rw [h3, h4, h1, h2]
  unfold Stand at hx hy
  cases w <;> simp only [Wd.Seat, Wd.Ok] at h h' hw
  case full c s =>
    obtain ⟨n1, -, -, h2, h3⟩ := h
    obtain ⟨n1', -, -, h2', h3'⟩ := h'
    have hg : x.g k = y.g k := h2.trans h2'.symm
    rcases h3 with ⟨e0, h1, r1, _, _, a1⟩ | ⟨e0, e2, h1, r1, _, _, a1⟩ | ⟨p0, e0, h1, ⟨_, _, _, _, _, _, a1⟩, r1⟩ <;> rcases h3' with ⟨p0', h1', r1', _, _, a1'⟩ | ⟨p0', e2', h1', r1', _, _, a1'⟩ | ⟨p1, p0', h1', ⟨_, _, _, _, _, _, a1'⟩, r1'⟩ <;> try omega
    all_goals rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    · obtain ⟨-, e, -, -, q, -, l⟩ := hx.resolve_right (by spots; omega)
      obtain ⟨-, e', -, -, q', -, l'⟩ := hy.resolve_right (by spots; omega)
      obtain ⟨g1, g2⟩ := step_eq q q' hg
      obtain rfl := thr (n1.trans n1'.symm) (r1.trans r1'.symm) (h1.trans h1'.symm) fun h => elect h (h1.trans h1'.symm) e e'
      exact ⟨rfl, g1, g2, by rw [l, l', g2]⟩
    · rcases hx with hx | hx | hx | hx | hx | hx | hx | ⟨-, e, -, -, q, l⟩ <;> try (exfalso; spots; omega)
      rcases hy with hy | hy | hy | hy | hy | hy | hy | ⟨-, e', -, -, q', l'⟩ <;> try (exfalso; spots; omega)
      obtain ⟨g1, g2⟩ := step_eq q q' hg
      obtain rfl := thr (n1.trans n1'.symm) (r1.trans r1'.symm) (h1.trans h1'.symm) fun h => elect h (h1.trans h1'.symm) e e'
      exact ⟨rfl, g1, g2, by spots; omega⟩
    · obtain rfl : p0 = p1 := by omega
      obtain ⟨-, -, e, q, -, l⟩ := hx
      obtain ⟨-, -, e', q', -, l'⟩ := hy
      obtain ⟨g1, g2⟩ := step_eq q q' hg
      obtain ⟨r2, r3⟩ := Prod.mk.inj (Option.some.inj (r1.symm.trans r1'))
      obtain rfl := thr (n1.trans n1'.symm) r2 (h1.trans h1'.symm) fun h => elect h (h1.trans h1'.symm) (dx e) (dy e')
      refine ⟨rfl, g1, g2, ?_⟩
      rw [g2] at l
      by_cases h8 : y.j ≤ 8 <;> simp only [h8, ↓reduceIte] at l l' <;>
        rcases l with ⟨l, -⟩ | ⟨l, -⟩ <;> rcases l' with ⟨l', -⟩ | ⟨l', -⟩ <;> rw [l, l'] at r3 ⊢ <;> revert r3 <;> decide
  case empty c s =>
    obtain ⟨n1, -, -, h2, h3⟩ := h
    obtain ⟨n1', -, -, h2', h3'⟩ := h'
    have hg : x.g k = y.g k := h2.trans h2'.symm
    rcases h3 with ⟨h1, a1, r1, p1⟩ | ⟨h1, ⟨_, _, a1⟩, r1, p1⟩ <;> rcases h3' with ⟨h1', a1', r1', p1'⟩ | ⟨h1', ⟨_, _, a1'⟩, r1', p1'⟩ <;> try omega
    all_goals rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    · obtain ⟨-, -, e, ⟨q, l, -⟩ | ⟨-, -, -, l, -⟩⟩ := hx
      · obtain ⟨-, -, e', ⟨q', l', -⟩ | ⟨-, -, -, l', -⟩⟩ := hy
        · obtain ⟨g1, g2⟩ := step_eq q q' hg
          obtain rfl := thr (n1.trans n1'.symm) (by omega) (h1.trans h1'.symm) fun h => elect h (h1.trans h1'.symm) (dx e) (dy e')
          exact ⟨rfl, g1, g2, l.trans l'.symm⟩
        · spots; omega
      · spots; omega
    · rcases hx with hx | hx | hx | hx | hx | hx | hx | ⟨-, e, -, -, q, l⟩ <;> try (exfalso; spots; omega)
      rcases hy with hy | hy | hy | hy | hy | hy | hy | ⟨-, e', -, -, q', l'⟩ <;> try (exfalso; spots; omega)
      obtain ⟨g1, g2⟩ := step_eq q q' hg
      have r2 : rk k t.1 = rk k u.1 := by omega
      obtain rfl := thr (n1.trans n1'.symm) r2 (h1.trans h1'.symm) fun h => elect h (h1.trans h1'.symm) e e'
      exact ⟨rfl, g1, g2, by spots; omega⟩
  case tfull c s =>
    obtain ⟨n1, h1, -, h2, h3, -, _, a1⟩ := h
    obtain ⟨n1', h1', -, h2', h3', -, _, a1'⟩ := h'
    rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    obtain ⟨-, -, e, ⟨q, -, l, -⟩ | ⟨q, j1, l, -⟩⟩ := hx
    · spots; omega
    · obtain ⟨-, -, e', ⟨q', -, l', -⟩ | ⟨q', j2, l', -⟩⟩ := hy
      · spots; omega
      · obtain rfl := thr (n1.trans n1'.symm) (h3.trans h3'.symm) (h1.trans h1'.symm) fun h => elect h (h1.trans h1'.symm) (dx e) (dy e')
        exact ⟨rfl, by have := q.1; have := q'.1; omega, j1.trans j2.symm, l.trans l'.symm⟩
  case tempty c s =>
    obtain ⟨n1, h1, h2, h3, h4, h5, _, _, a1⟩ := h
    obtain ⟨n1', h1', h2', h3', h4', h5', _, _, a1'⟩ := h'
    rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> first | (exfalso; spots; omega) | skip
    rcases hy with hy | hy | hy | hy | hy | hy | hy | hy <;> first | (exfalso; spots; omega) | skip
    obtain rfl := thr (n1.trans n1'.symm) (by unfold lead at h4 h4'; omega) (by unfold lead at h4 h4'; omega) fun _ => by omega
    exact ⟨rfl, by omega, by omega, by omega⟩
  case ans c s =>
    obtain ⟨n1, h0, h1, h2, h3, h4⟩ := h
    obtain ⟨n1', h0', h1', h2', h3', h4'⟩ := h'
    rcases h4 with ⟨p1, l1, _, _, a1⟩ | ⟨p1, a1⟩ <;> rcases h4' with ⟨p1', l1', _, _, a1'⟩ | ⟨p1', a1'⟩ <;> try omega
    all_goals rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    · rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> first | (exfalso; spots; omega) | skip
      rcases hy with hy | hy | hy | hy | hy | hy | hy | hy <;> first | (exfalso; spots; omega) | skip
      obtain rfl := thr (n1.trans n1'.symm) (h0.trans h0'.symm) (h1.trans h1'.symm) fun _ => l1.trans l1'.symm
      exact ⟨rfl, by omega, by omega, by omega⟩
    · obtain rfl := thr (n1.trans n1'.symm) (h0.trans h0'.symm) (h1.trans h1'.symm) fun h => elect h (h1.trans h1'.symm) (dx hx.2.2.1) (dy hy.2.2.1)
      exact ⟨rfl, by omega, by omega, by omega⟩
  case back c s =>
    obtain ⟨n1, h2, h3, h4, _, _, a1⟩ := h
    obtain ⟨n1', h2', h3', h4', _, _, a1'⟩ := h'
    rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> first | (exfalso; spots; omega) | skip
    rcases hy with hy | hy | hy | hy | hy | hy | hy | hy <;> first | (exfalso; spots; omega) | skip
    obtain ⟨k1, k2, k3⟩ := seat_inj lt lu kt ku wt wu (by omega) (by omega) (by omega) (by omega) (h4.symm.trans h4')
    obtain rfl := thr (n1.trans n1'.symm) k1 k2 fun h => by
      by_cases h9 : wp t = 3
      · exact elect h k2 (by omega) (by omega)
      · exact k3 h9
    exact ⟨rfl, by omega, by omega, by omega⟩
  case go c s | asked c s =>
    obtain ⟨n1, h1, h2, h3, h4, _, _, a1⟩ := h
    obtain ⟨n1', h1', h2', h3', h4', _, _, a1'⟩ := h'
    rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> first | (exfalso; spots; omega) | skip
    rcases hy with hy | hy | hy | hy | hy | hy | hy | hy <;> first | (exfalso; spots; omega) | skip
    obtain rfl := thr (by rw [n1, n1']) (by rw [n1, n1']) (h1.trans h1'.symm) fun _ => h4.symm.trans h4'
    exact ⟨rfl, by omega, by omega, by omega⟩
  case gone c =>
    obtain ⟨n1, h1, h2, h3, h4, _, _, a1⟩ := h
    obtain ⟨n1', h1', h2', h3', h4', _, _, a1'⟩ := h'
    rw [a1] at hx; rw [a1'] at hy; dsimp only at hx hy
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> first | (exfalso; spots; omega) | skip
    rcases hy with hy | hy | hy | hy | hy | hy | hy | hy <;> first | (exfalso; spots; omega) | skip
    obtain rfl := thr (n1.trans n1'.symm) (h3.trans h3'.symm) (h1.trans h1'.symm) fun _ => h4.symm.trans h4'
    exact ⟨rfl, by omega, by omega, by omega⟩
  case bar c i =>
    obtain ⟨n1, h⟩ := h
    obtain ⟨n1', h'⟩ := h'
    rcases h with ⟨rfl, -, h1, h2⟩ | ⟨rfl, h0, h1, h2, h3⟩ <;> rcases h' with ⟨h, -, h1', h2'⟩ | ⟨h, h0', h1', h2', h3'⟩ <;> try cases h
    · have a : x.v = 0 ∧ x.j = 0 ∧ (wp t = 0 ∧ x.i = 822 ∨ 4 ≤ wp t ∧ x.i = 1094) := by
        rcases h2 with h2 | h2 <;> rw [h2] at hx <;> dsimp only at hx
        · exact ⟨hx.2.2.2.1, hx.2.2.2.2.1, .inl ⟨hx.2.2.1, hx.2.2.2.2.2⟩⟩
        · obtain ⟨a1, a2, ⟨-, -, a3, a4⟩ | ⟨a3, -⟩⟩ := hx
          · exact ⟨a3, a2, .inr ⟨a1, a4⟩⟩
          · cases a3
      have b : y.v = 0 ∧ y.j = 0 ∧ (wp u = 0 ∧ y.i = 822 ∨ 4 ≤ wp u ∧ y.i = 1094) := by
        rcases h2' with h2 | h2 <;> rw [h2] at hy <;> dsimp only at hy
        · exact ⟨hy.2.2.2.1, hy.2.2.2.2.1, .inl ⟨hy.2.2.1, hy.2.2.2.2.2⟩⟩
        · obtain ⟨a1, a2, ⟨-, -, a3, a4⟩ | ⟨a3, -⟩⟩ := hy
          · exact ⟨a3, a2, .inr ⟨a1, a4⟩⟩
          · cases a3
      have c : wp t = wp u ∧ ln t = ln u := by split at h1 <;> split at h1' <;> omega
      obtain rfl := thr (by rw [n1, n1']) (by rw [n1, n1']) c.1 fun _ => c.2
      exact ⟨rfl, by omega, by omega, by omega⟩
    · rw [h2] at hx; rw [h2'] at hy; dsimp only at hx hy
      obtain ⟨-, j1, ⟨h, -⟩ | ⟨-, -, q, l⟩⟩ := hx
      · cases h
      obtain ⟨-, j2, ⟨h, -⟩ | ⟨-, -, q', l'⟩⟩ := hy
      · cases h
      obtain rfl := thr (by rw [n1, n1']) (by rw [n1, n1']) (by omega) fun _ => by omega
      obtain ⟨g1, g2⟩ := lap_inj ⟨q.1, mem_laps.2 l⟩ ⟨q'.1, mem_laps.2 l'⟩ (h3.trans h3'.symm)
      exact ⟨rfl, g1, j1.trans j2.symm, g2⟩

end Lachesis.GemmListener
