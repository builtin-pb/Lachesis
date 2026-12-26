import Kernels.MegaMoe.OwnLastR

/-! # The barriers of the last copy keep the ring's rules -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem inits_last {i : Nat} (h : i < 16) : (199 + 2 * i, 205776 + 8 * i, 1, 1) ∈ inits := by
  unfold inits; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩))
theorem lastSeat {p q a1 : Nat} {x : Int} (h : (p, q, a1, x) ∈ [(5508, 0, 1, (4096 : Int)), (5507, 1, 0, -4096)]) : p = 5508 ∧ q = 0 ∧ a1 = 1 ∧ x = 4096 ∨ p = 5507 ∧ q = 1 ∧ a1 = 0 ∧ x = -4096 := by
  simpa using h

namespace World
/-- **The barriers of the last copy keep the ring's rules.** -/
theorem last_rules {N : Nat → Nat} (TN : Totals W N) {c i : Nat} (hi16 : i < 16) {e : W.E} {t0 : Thread k} {i0 j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t0 (t0, i0) j y) (h242 : 242 ≤ W.pc t0 i0) (hc : t0.1.val = c) : ∃ z, Lone W c (205776 + 8 * i) (lastP W c i) z := by
  have hx := inits_last hi16
  obtain ⟨uz, iz, z, n, z1, -, z3, z4, z5, z6, z7, -⟩ := inited he h242 (c := c) (by rw [hc]) hx
  have z7 : n.1 = 1 := by rw [z7]; split <;> rfl
  have only : ∀ {u : Thread k} {q : Nat} {z' : W.E} {n' : MbCount}, u.1.val = c → W.pc u q = 199 + 2 * i → q < (W.runs u).length → W.Past u q → W.H.ev z' = .own u (u, q) 0 (.acc ⟨mb c (205776 + 8 * i), .fresh n'⟩) → z' = z := fun h1 h3 h4 h5 h6 => by
    obtain ⟨rfl, rfl⟩ := init_once hx (Fin.ext (h1.trans z1.symm)) h4 h5 h3 z4 z5 z3
    obtain ⟨-, n, -, hrec⟩ := init_at hx z4 z5 z3
    exact own_one (List.getElem?_eq_getElem z4) (by rw [hrec]; rfl) h6 z6
  -- what is before an event past the turn before
  have back : ∀ {m j' iq : Nat} {t : Thread k} {e' : W.E} {y' : Ev Loc}, t.1.val = c → wp t = 8 + i / 2 → W.H.ev e' = .own t (t, iq) j' y' → W.H.tcgen05 e' = false → 2 * m + i % 2 < trnL W t iq → ∃ q, (lastP W c i).wait () (m + 1) q ∧ W.H.Before q e' ∧ W.H.BasePath q e' := fun {m j' iq t e' y'} h1 h2 h3 h4 h5 => by
    have := late_back TN h3 h4 (Nat.mod_lt i (by decide)) h5 (by omega)
    rw [h1, show 2 * (wp t - 8) + i % 2 = i by omega] at this
    exact this
  refine ⟨z, { mode := fun m => ⟨_, rfl, by decide, by decide⟩, zev := ⟨uz, iz, n, z6, z7, z1⟩, zfirst := ?_, writes := ?_, reads := ?_, arr := ?_, wait := ?_, unique := ?_, seat := ?_, reuse := ?_, floor := ?_ }⟩
  · intro e' t i' j' y' he' h' hc'
    obtain ⟨u, iu, z', n', g1, -, g3, g4, g5, g6, g7, b, ib, v', g8, g9, g10, g11⟩ := inited he' h' (c := c) (by rw [hc']) hx
    obtain rfl := only g1 g3 g4 g5 g6
    exact ⟨b, ib, v', g8, g10, g11⟩
  · intro a o' hi hwr h1 h2 hl
    rcases last_writes TN hi16 hi hwr h1 h2 hl with ⟨t, i, n', g1, g3, g4, g5, g6⟩ | h
    · exact .inl (only g1 g3 g4 g5 g6)
    · exact .inr h
  · intro a o' hi hrd hnw h1 h2 hl
    exact last_reads TN hi16 hi hrd hnw h1 h2 hl
  · rintro m p a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩
    rcases lastSeat hs with ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩
    · exact ⟨show 0 < 1 + [4096].length by decide, t, i, _, _, i0, hA, rfl, by omega, h1⟩
    · exact ⟨show 1 < 1 + [4096].length by decide, t, i, _, _, i0, hA, rfl, by omega, h1⟩
  · rintro m q ⟨t, i, v, h1, h2, h3, h4, h5, h6⟩
    exact ⟨t, i, v, h6, by omega, h1⟩
  · rintro m p a b ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩ ⟨u, j, a2, x2, j0, g1, g2, g3, g4, g5, gs, gA⟩
    have hm : Mate t u := ⟨Fin.ext (h1.trans g1.symm), h2.trans g2.symm⟩
    have hr := List.getElem?_eq_getElem h3
    rcases lastSeat hs with ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩ <;> rcases lastSeat gs with ⟨g', q1, rfl, rfl⟩ | ⟨g', q1, rfl, rfl⟩ <;> cases q1
    · obtain ⟨rfl, rfl⟩ := late_lone hm (.inr rfl) h3 g3 h4 g4 g g' (h5.trans g5.symm)
      obtain ⟨u, hrec⟩ := last_arr h3 h4 g (by obtain ⟨_, _, h⟩ := hA.hit.root; exact valid_ev TN h)
      have hr1 := hr.trans (congrArg some hrec)
      rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, -⟩
      · rcases gA with ⟨rfl, v', g6⟩ | ⟨v', g6, -⟩
        · exact own_one hr (by rw [hrec]; rfl) h6 g6
        · cases (only_ev hr1 g6).2.1
      · cases (only_ev hr1 h6).2.1
    · obtain ⟨rfl, rfl⟩ := late_lone hm (.inl rfl) h3 g3 h4 g4 g g' (h5.trans g5.symm)
      rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
      · cases (last_events TN g h6).2.1
      · rcases gA with ⟨rfl, v', g6⟩ | ⟨v', g6, g7⟩
        · cases (last_events TN g g6).2.1
        · obtain ⟨-, -, q0, ls, ld, r, w', u0, u1, -, -, -, -, -, -, q7⟩ := last_events TN g h6
          obtain rfl := q0 g6
          rw [h1, h2, show trnL W t i % 2 = _ from by rw [h5, Nat.mul_add_mod, Nat.mod_mod], lastMb_at] at q7
          exact q7 h7 g7
  · rintro m p j r a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩ ⟨u, i', a2, x2, j0, g1, g2, g3, g4, g5, gs, gA⟩
    obtain ⟨rfl, rfl⟩ := hit_one hA.hit gA.hit
    refine ⟨by omega, ?_⟩
    rcases lastSeat hs with ⟨g, rfl, -⟩ | ⟨g, rfl, -⟩ <;> rcases lastSeat gs with ⟨g', rfl, -⟩ | ⟨g', rfl, -⟩ <;> first | rfl | (rw [g] at g'; cases g')
  · rintro m p a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩
    obtain ⟨j', y', hroot⟩ := hA.hit.root
    obtain ⟨q, q1, q2, -⟩ := back h1 h2 hroot hA.plain (m := m) (by omega)
    refine ⟨q, q1, ?_⟩
    rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
    · exact q2
    · exact q2.trans (.single (.inl (.inr (.inl (by simp [Exec.issueOf, h7])))))
  · rintro j q ⟨t, i, v, h1, h2, h3, h4, h5, h6⟩
    exact back h1 h2 h6 (tc_read h6) (by omega)

/-- **The barriers of the last copy are safe**, and their updates wait for the phase before. -/
theorem last_mb {N : Nat → Nat} (TN : Totals W N) : SafeMb W 205776 205904 := by
  have key : ∀ {c o : Nat}, 205776 ≤ o → o < 205904 → Safe W (sm c o) ∧ ∀ a, W.H.mbUpdate a → W.H.In a (sm c o) → Waited W a := fun {c o} h1 h2 => by
    obtain ⟨i, hi16, h3, h4⟩ : ∃ i < 16, 205776 + 8 * i ≤ o ∧ o < 205776 + 8 * i + 8 := ⟨(o - 205776) / 8, by omega, by omega, by omega⟩
    refine lone_mb (P := lastP W c i) (fun he h242 hc => last_rules TN hi16 he h242 hc) (fun {a o'} hi hm h5 h6 hl => ?_) (fun {a a'} ha ha' => ?_) h3 h4
    · by_cases hwr : W.H.Writes a
      · rcases last_writes TN hi16 hi hwr h5 h6 hl with ⟨t, i, n, g1, -, -, -, g6⟩ | ⟨m, p, t, i, a1, x, i0, g1, -, -, -, -, g6, g7⟩
        · exact .inl ⟨t, i, n, g1, g6⟩
        · exact .inr (Adds.past g7 g1 (by rcases lastSeat g6 with h | h <;> omega))
      · exact .inr (Asks.past (last_reads TN hi16 hi (hm.resolve_right hwr) hwr h5 h6 hl))
    · have at_ : ∀ {a : W.E}, Sets W c (205776 + 8 * i) a → ∃ (t : Thread k) (j : Nat) (n : MbCount), t.1.val = c ∧ W.pc t j = 199 + 2 * i ∧ j < (W.runs t).length ∧ W.Past t j ∧ W.H.ev a = .own t (t, j) 0 (.acc ⟨mb c (205776 + 8 * i), .fresh n⟩) := fun {a} ⟨t, i', n, g1, g2⟩ => by
        rcases last_writes TN hi16 (o := 205776 + 8 * i) (not_init_own g2) (by simp [Exec.Writes, Exec.acc?, g2, Op.writes, Op.mapR]) le_rfl (by omega) (by unfold Exec.In Exec.fp; rw [g2]; exact mem_mb.2 ⟨rfl, le_rfl, by omega⟩) with h | ⟨m, p, t', i', a1, x, i0, -, -, -, -, -, -, g7⟩
        · exact h
        · have := g7.hit.reads.1
          simp [Exec.Reads, Exec.acc?, g2, Op.reads, Op.mapR] at this
      obtain ⟨t, j, n, g1, g3, g4, g5, g6⟩ := at_ ha
      obtain ⟨u, j', n', k1, k3, k4, k5, k6⟩ := at_ ha'
      obtain ⟨rfl, rfl⟩ := init_once (inits_last hi16) (Fin.ext (g1.trans k1.symm)) g4 g5 g3 k4 k5 k3
      obtain ⟨-, n, -, hrec⟩ := init_at (inits_last hi16) g4 g5 g3
      exact own_one (List.getElem?_eq_getElem g4) (by rw [hrec]; rfl) g6 k6
  exact ⟨fun c o h1 h2 => (key h1 h2).1, fun c o a h1 h2 hmb hl => (key h1 h2).2 a hmb hl⟩

/-- **Where a lane waits for its turn's row, the arrival and the copy have been made.** -/
theorem last_filled {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5626) :
    ∀ p < ((lastP W t.1 (2 * (wp t - 8) + trnL W t i % 2)).mode () (trnL W t i / 2)).slots, ∃ a, (lastP W t.1 (2 * (wp t - 8) + trnL W t i % 2)).arr () (trnL W t i / 2) p a := by
  have T := W.way t
  have h8 := tail_warp hi hp (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s7, s8, s9⟩ := last_sole
  have x1 := (late_is hi.le hp).busy (by omega)
  have x2 := T.pot k5486 hi.le (a := 0) (T.pc_lt hi) (by rw [show (W.st t i).pc = 5626 from hpc]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at x2
  obtain ⟨i', j1, j2, j3⟩ := visit_no (st := W.st t) (K := 5509) (n := trnL W t i) (i := i) (by omega)
  have j2 : W.pc t i' = 5509 := j2
  have x3 := T.pot k5486 (i := i') (by omega) (a := 1) (T.pc_lt (by omega)) (by rw [show (W.st t i').pc = 5509 from j2]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at x3
  have x4 := (late_is (W := W) (t := t) (i := i') (by omega) (hp.mono j1.le)).picked (by omega)
  have x5 : trnL W t i' = trnL W t i := by omega
  have e0 : ∀ {u : Thread k}, wp u = wp t → wp u = 8 + (2 * (wp t - 8) + trnL W t i % 2) / 2 := fun h => by omega
  have em : 205776 + 8 * (2 * (wp t - 8) + trnL W t i % 2) = lastMb (wp t) (trnL W t i % 2) := rfl
  have ch : ∀ {p : Nat}, soleOk 5486 p = true → straightOk 5486 p = true → 5487 < p → p < 5509 → flat p 5509 = true → ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = p ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ trnL W u j = trnL W t i := fun {p} o1 o2 o3 o4 o5 => by
    obtain ⟨u, J, b1, b2, b3, b4, b5, b6⟩ := chosen_at o1 o2 o3 o4 s5 s7 o5 k5486 (β := 1) (by decide) (show i' < _ by omega) (hp.mono (by omega)) j2 (by omega)
    exact ⟨u, J, b1, b2, b3, b4, b5, (b6 5801 (by decide +kernel) (.inr (by decide))).trans x5⟩
  intro p hps
  change p < 1 + [4096].length at hps
  have : p = 0 ∨ p = 1 := by simp only [List.length_singleton] at hps; omega
  rcases this with rfl | rfl
  · obtain ⟨u, J, b1, b2, b3, b4, b5, b6⟩ := ch s3 s4 (by decide) (by decide) s9
    obtain ⟨u1, hrec⟩ := last_arr b3 b4 b2 (done_valid TN b3 b5)
    obtain ⟨a, ha⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.runs u J 0 0 = some _)
    exact ⟨a, u, J, 1, 4096, a, congrArg Fin.val b1.1, e0 b1.2, b3, b4, by rw [b6]; omega, by rw [b2]; decide, .inl ⟨rfl, u1, by rw [ha, em, congrArg Fin.val b1.1, b1.2, b6]⟩⟩
  · obtain ⟨u, J, b1, b2, b3, b4, b5, b6⟩ := ch s1 s2 (by decide) (by decide) s8
    obtain ⟨ls, ld, u0, u1, hrec, -⟩ := late_rec b3 b4 b2 (done_valid TN b3 b5)
    have hr := List.getElem?_eq_getElem b3
    obtain ⟨e0', h0⟩ := b5 ((own_of hr).2 (by rw [hrec]; rfl) : ownAt W.runs u J 0 0 = some (.issue .bulkMb))
    obtain ⟨s, v, h4⟩ := copy_signal (hr.trans (congrArg some hrec)) h0
    exact ⟨s, u, J, 0, -4096, e0', congrArg Fin.val b1.1, e0 b1.2, b3, b4, by rw [b6]; omega, by rw [b2]; decide, .inr ⟨v, h0, by rw [h4, em, congrArg Fin.val b1.1, b1.2, b6]⟩⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.last_mb
