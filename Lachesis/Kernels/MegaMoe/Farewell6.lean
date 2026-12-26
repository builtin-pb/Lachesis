import Kernels.MegaMoe.Farewell5

/-! # The word's bit, and who has heard whom when it has turned -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
variable {o p : Nat}

theorem adds_one (hg : (o, p) ∈ gates) {a b : W.E} (ha : a ∈ W.adds o) (hb : b ∈ W.adds o) (h : W.H.ctaOf a = W.H.ctaOf b) : a = b := by
  obtain ⟨t, i, n, h1, h2, h3, h4⟩ := (gate_adds hg).1 ha
  obtain ⟨u, j, m, g1, g2, g3, g4⟩ := (gate_adds hg).1 hb
  rw [cta_own h1, cta_own g1] at h
  have w1 := gate_who hg h3 h4 h2
  have w2 := gate_who hg g3 g4 g2
  obtain rfl : t = u := thr_ext h (w1.1.trans w2.1.symm) (w1.2.trans w2.2.symm)
  obtain rfl := gate_once hg h3 g3 h2 g2
  have hr := List.getElem?_eq_getElem h3
  obtain ⟨v, pk, hrec, -⟩ := gate_rec hg h3 h4 h2 (valid_of_ev h1 (by simp) hr)
  exact own_one hr (by rw [hrec]; rfl) h1 g1
theorem adds_cta (hg : (o, p) ∈ gates) {a : W.E} (ha : a ∈ W.adds o) : W.H.ctaOf a < 148 := by
  obtain ⟨t, i, n, h1, -⟩ := (gate_adds hg).1 ha
  rw [cta_own h1]; exact W.set.cta t

open Classical in
/-- **What an atom finds, and what it leaves**: the bit of the launches before, and the numbers of the blocks before it. -/
theorem gate_holds (hg : (o, p) ∈ gates) {a : W.E} (ha : a ∈ W.adds o) :
    (∃ n, W.H.rv a = .num n ∧ n % 2 ^ 32 = turned C (∑ e ∈ (W.adds o).filter (W.H.co · a), inc (W.H.ctaOf e))) ∧
    ∃ n, W.H.wv a = .num n ∧ n % 2 ^ 32 = turned C (∑ e ∈ insert a ((W.adds o).filter (W.H.co · a)), inc (W.H.ctaOf e)) := by
  have hc := gate_counted hg W
  have step : ∀ a ∈ W.adds o, (∃ n, W.H.rv a = .num n ∧ n % 2 ^ 32 = turned C (∑ e ∈ (W.adds o).filter (W.H.co · a), inc (W.H.ctaOf e))) →
      ∃ n, W.H.wv a = .num n ∧ n % 2 ^ 32 = turned C (∑ e ∈ insert a ((W.adds o).filter (W.H.co · a)), inc (W.H.ctaOf e)) := by
    rintro a ha ⟨n, h1, h2⟩
    obtain ⟨t, i, m, h, -⟩ := (gate_adds hg).1 ha
    obtain rfl : m = n := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using h1
    have ni : a ∉ (W.adds o).filter (W.H.co · a) := fun h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
    rw [Finset.sum_insert ni, ← turned_add h2]
    refine ⟨(m % 2 ^ 32 + inc (W.H.ctaOf a)) % 2 ^ 32 % 2 ^ 32, ?_, by rw [Nat.mod_mod, Nat.mod_mod]⟩
    rw [cta_own h]
    simp only [Exec.wv, Exec.acc?, h, Op.mapR, Upd.eval]; rfl
  have all := CountedFp.count W.ha hc (P := fun S v => ∃ n, v = .num n ∧ n % 2 ^ 32 = turned C (∑ e ∈ S, inc (W.H.ctaOf e))) (fun a ha h0 => by
    obtain ⟨t, i, n, h, -⟩ := (gate_adds hg).1 ha
    have f1 : W.H.fp a = gl k (bufA k + o) 4 := by simp only [Exec.fp, h, Ev.fp]
    have f2 : W.H.Reads a := by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]
    have f3 : W.H.rv a = .num n := by simp [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR]
    obtain ⟨g1, g2, -⟩ := gate_room hg W
    refine ⟨n, f3, ?_⟩
    rw [Finset.sum_empty, turned, Nat.add_zero]
    have byte : ∀ j < 4, n / 256 ^ j % 256 = 2 ^ 31 * (C.before % 2) / 256 ^ j % 256 := fun j hj => by
      obtain ⟨e, l, hrf, hal, h1⟩ := byte_from W f1 f2 f3 g1 g2 hj
      rcases h1 with ⟨-, h1⟩ | ⟨u, j1, j2, b, rc, h1, -⟩
      · have hw := W.set.host.words.1 (o, 2 ^ 31 * (C.before % 2)) (by rcases gate_o hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [after])
        rw [h1 _ (KLaunch.Holds.init W.set.admits hw hj hal), Nat.mod_mod]
      · exact absurd (h0 _ _ hrf) (not_init_own h1)
    exact four_bytes (byte 0 (by decide)) (byte 1 (by decide)) (byte 2 (by decide)) (byte 3 (by decide))) step
  exact ⟨all a ha, step a ha (all a ha)⟩

/-- **What a thread that polls has added, and which bit it found.** -/
theorem gate_found (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p + 3 ∨ W.pc t i = p + 5) :
    ∃ (i0 n : Nat) (a : W.E), i0 < i ∧ W.pc t i0 = p ∧ W.H.ev a = .own t (t, i0) 0 (gateE k o t.1 (.num n)) ∧ (W.pc t i = p + 3 → 2 ^ 31 ≤ n % 2 ^ 32) ∧ (W.pc t i = p + 5 → n % 2 ^ 32 < 2 ^ 31) := by
  obtain ⟨hl, -, -, hbr, -⟩ := gate_lines _ hg
  obtain ⟨-, -, hlk, hh3, hh2, hcut, hpre, -⟩ := gate_terms _ hg
  simp only at hl hbr hlk hh3 hh2 hcut hpre
  have hlen : p + 5 < len := by rcases gate_o hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  -- the atom, seen from a line of its block
  have key : ∀ {j q}, j < (W.runs t).length → W.Past t j → W.pc t j = q → headOf q ≤ p → p < q → ∃ (i0 n : Nat) (a : W.E), i0 < j ∧ W.pc t i0 = p ∧ W.H.ev a = .own t (t, i0) 0 (gateE k o t.1 (.num n)) ∧ W.ρ t j (ans p 0) = n % 2 ^ 32 := fun {j q} hj hp h h1 h2 => by
    obtain ⟨a1, a2, a3, a4⟩ := ans_seen W hj h h1 h2
    generalize j - (q - p) = i0 at a1 a2 a3 a4
    have hv := g_valid a1 (by rw [a3, hl]; rfl) (by
      intro x hx
      rw [a3, hl] at hx
      obtain rfl := List.mem_singleton.1 hx
      obtain ⟨g1, g2, g3⟩ := gate_room hg W
      exact ⟨_, gate_addr hg a1 (hp.mono a2.le) (by rw [a3]; simp), g1, g2.trans (by omega), g3, show 0 < 4 by decide⟩)
    obtain ⟨v, pk, h3, h4⟩ := gate_rec hg a1 (hp.mono a2.le) a3 hv
    obtain ⟨a, ha⟩ := hp i0 a2 ((own_of (List.getElem?_eq_getElem a1)).2 (by rw [h3]; rfl) : ownAt W.runs t i0 0 0 = some (gateE k o t.1 v))
    obtain ⟨l, h5, -⟩ := gate_byte hg W (j := 0) (by decide)
    have h5 := List.mem_of_getElem? h5
    obtain ⟨t', i', n, h6, -⟩ := gate_writer hg h5 (by simp only [Exec.In, Exec.fp, ha]; exact h5) (by simp [Exec.Writes, Exec.acc?, ha, Op.writes, Op.mapR]) (not_init_own ha)
    rw [ha] at h6
    obtain ⟨rfl, -, -, h8⟩ : t = t' ∧ (t = t' ∧ i0 = i') ∧ inc t.1 = inc t'.1 ∧ v = .num n := by simpa using h6
    subst h8
    refine ⟨i0, n, a, a2, a3, ha, ?_⟩
    rw [a4 0 (by decide), h4]; rfl
  rcases hpc with h | h
  · obtain ⟨i0, n, a, a1, a2, a3, a4⟩ := key hi hp h hh3 (by omega)
    have c := passed_br (W := W) (q := p + 2) hi.le h (by omega) (hh3.trans (Nat.le_add_right p 2)) (by omega) hbr hlk (by
      simp only [Term.avoids, Bool.or_eq_true, Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, and_true]; left; unfold ans; omega) (by omega)
    simp only [Term.eval, a4, sgn_gt, Nat.mod_mod] at c
    refine ⟨i0, n, a, a1, a2, a3, fun _ => ?_, fun h' => by omega⟩
    by_contra h'
    rw [ite_eq_left (by omega)] at c; cases c
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
      cases i with
      | zero => have := (W.way t).pc0; have h : (W.st t 0).pc = p + 5 := h; omega
      | succ m => exact ⟨m, rfl⟩
    have hm : m < (W.runs t).length := by omega
    have h0 := came_from W hm h hlen hcut
    rw [hpre, List.mem_singleton] at h0
    obtain ⟨i0, n, a, a1, a2, a3, a4⟩ := key hm (hp.mono (Nat.le_succ m)) h0 hh2 (by omega)
    have c := (took_br hm h0 hbr hlk).1 (by rw [h]; omega)
    simp only [Term.eval, a4, sgn_gt, Nat.mod_mod] at c
    refine ⟨i0, n, a, by omega, a2, a3, fun h' => by omega, fun _ => ?_⟩
    by_contra h'
    rw [ite_eq_right h'] at c; exact c rfl

open Classical in
/-- **A poll that has returned has heard every block's atom.** -/
theorem gate_heard (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = p + 3 ∨ W.pc t i = p + 5) :
    ∃ (r : W.E) (c : Cond) (m : Nat), W.H.ev r = .own t (t, i) 1 (.acc ⟨gl k (bufA k + o) 4, .read (.strong .acquire .gpu) (.wait c) (.num m)⟩) ∧
      ∀ b < 148, ∃ (u : Thread k) (j n : Nat) (a : W.E), u.1.val = b ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.pc u j = p ∧ W.H.ev a = .own u (u, j) 0 (gateE k o u.1 (.num n)) ∧ W.H.Sync a r := by
  have hp' := hp.mono (Nat.le_succ i)
  obtain ⟨-, l3, l5, -, x3, x5⟩ := gate_lines _ hg
  simp only at l3 l5 x3 x5
  obtain ⟨g1, g2, g3⟩ := gate_room hg W
  have ha := gate_addr hg hi hp' (by rcases hpc with h | h <;> rw [h] <;> simp)
  have hn : W.pc t i ≠ 2674 ∧ W.pc t i ≠ 2677 := by rcases gate_o hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  obtain ⟨i0, n, a0, a1, a2, a3, a4, a5⟩ := gate_found hg hi hp' hpc
  -- the poll, and its number's bit
  obtain ⟨r, m, c, hr, hbit⟩ : ∃ (r : W.E) (m : Nat) (c : Cond), W.H.ev r = .own t (t, i) 1 (.acc ⟨gl k (bufA k + o) 4, .read (.strong .acquire .gpu) (.wait c) (.num m)⟩) ∧ ¬(2 ^ 31 ≤ m % 2 ^ 32 ↔ 2 ^ 31 ≤ n % 2 ^ 32) := by
    rcases hpc with h | h
    · have hl := (congrArg line h).trans l3
      obtain ⟨r, m, c, h1, h2⟩ := spin_sign hi hp hl x3 ha g1 (g2.trans (by omega)) g3 (by decide) (spin_valid hi hl hn ⟨_, ha, g1, g2.trans (by omega), g3, by decide⟩)
      refine ⟨r, m, c, h1, ?_⟩
      have := a4 h
      rw [sgn_lt] at h2
      split at h2
      · cases h2
      · omega
    · have hl := (congrArg line h).trans l5
      obtain ⟨r, m, c, h1, h2⟩ := spin_sign hi hp hl x5 ha g1 (g2.trans (by omega)) g3 (by decide) (spin_valid hi hl hn ⟨_, ha, g1, g2.trans (by omega), g3, by decide⟩)
      refine ⟨r, m, c, h1, ?_⟩
      have := a5 h
      rw [sgn_gt] at h2
      split at h2
      · cases h2
      · omega
  refine ⟨r, c, m, hr, ?_⟩
  have hc := gate_counted hg W
  have inj : ∀ S ⊆ W.adds o, ∀ a ∈ S, ∀ b ∈ S, W.H.ctaOf a = W.H.ctaOf b → a = b := fun S hS a ha b hb => adds_one hg (hS ha) (hS hb)
  -- its own atom has found the bit of the launches before
  have ha0 : a0 ∈ W.adds o := (gate_adds hg).2 ⟨t, i0, n, a3, a2, by omega, hp.mono (by omega)⟩
  have hn0 : 2 ^ 31 ≤ n % 2 ^ 32 ↔ C.before % 2 = 1 := by
    obtain ⟨⟨n', h1, h2⟩, -⟩ := gate_holds hg ha0
    obtain rfl : n = n' := by simpa [Exec.rv, Exec.acc?, a3, Op.rv?, Op.mapR] using h1
    rcases inc_sum (inj _ (Finset.filter_subset (W.H.co · a0) _)) (fun a ha => adds_cta hg (Finset.mem_filter.1 ha).1) with h3 | ⟨-, h3⟩
    · rw [h2]; exact turned_bit h3
    · obtain ⟨e, h4, h5⟩ := h3 _ (adds_cta hg ha0)
      obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h4
      exact absurd (adds_one hg h6 ha0 h5 ▸ h7) (W.ha.wf.co_irrefl _)
  -- the bit that it polls is in the last byte
  obtain ⟨f1, f2, f3⟩ := read_facts hr
  obtain ⟨e, l, hrf, hal, h1⟩ := byte_from W f1 f2 f3 g1 g2 (i := 3) (by decide)
  obtain ⟨l', h2, h3⟩ := gate_byte hg W (j := 3) (by decide)
  obtain rfl : l' = l := Option.some.inj (h3.symm.trans hal)
  have he : e ∈ W.adds o := by
    rcases h1 with ⟨-, h1⟩ | ⟨u, j1, j2, b, rc, h1, -⟩
    · exfalso
      have hw := W.set.host.words.1 (o, 2 ^ 31 * (C.before % 2)) (by rcases gate_o hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [after])
      have h4 := h1 _ (KLaunch.Holds.init W.set.admits hw (show 3 < 4 by decide) hal)
      rw [Nat.mod_mod] at h4
      have h5 := high_byte h4
      apply hbit
      rw [h5, hn0]; omega
    · obtain ⟨h4, -, h5, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      exact (gate_adds hg).2 (gate_writer hg (List.mem_of_getElem? h2) h5 h4 (not_init_own h1))
  obtain ⟨-, z, h4, h5⟩ := gate_holds hg he
  have h6 : 2 ^ 31 ≤ m % 2 ^ 32 ↔ 2 ^ 31 ≤ z % 2 ^ 32 := by
    rcases h1 with ⟨h1, -⟩ | ⟨u, j1, j2, b, rc, h1, -, -, -, -, h7, -⟩
    · obtain ⟨_, _, _, h8, -⟩ := (gate_adds hg).1 he
      exact absurd h1 (not_init_own h8)
    · obtain ⟨t', _, _, h8, -⟩ := (gate_adds hg).1 he
      have h9 : b.fp = gl k (bufA k + o) 4 := by rw [h1] at h8; simp only [Event.own.injEq, Ev.acc.injEq] at h8; rw [h8.2.2.2]
      exact high_byte (h7 z h4 3 (by rw [h9]; exact h2))
  have hsub : insert e ((W.adds o).filter (W.H.co · e)) ⊆ W.adds o := Finset.insert_subset he (Finset.filter_subset _ _)
  rcases inc_sum (inj _ hsub) (fun a ha => adds_cta hg (hsub ha)) with h7 | ⟨-, h7⟩
  · exact absurd (by rw [h6, h5, hn0]; exact turned_bit h7) hbit
  intro b hb
  obtain ⟨a, h8, h9⟩ := h7 b hb
  have h10 := hsub h8
  obtain ⟨u, j, n', b1, b2, b3, b4⟩ := (gate_adds hg).1 h10
  obtain ⟨_, _, _, b5, -⟩ := (gate_adds hg).1 he
  refine ⟨u, j, n', a, (cta_own b1).symm.trans h9, b3, b4, b2, b1, ?_⟩
  have s1 := gate_strong b1 hr rfl rfl
  have s2 : a = e ∨ W.H.co a e := by
    rcases Finset.mem_insert.1 h8 with h | h
    · exact .inl h
    · exact .inr (Finset.mem_filter.1 h).2
  have whole : W.H.ReadsFrom e r := W.ha.readsFrom hrf (gate_strong b5 hr rfl rfl).atomic fun v l' hv => by
    obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf _ _ _ hv
    by_cases hi : W.H.IsInit v
    · exact .inl hi
    · obtain ⟨_, _, _, h, -⟩ := gate_writer hg (f1 ▸ g4) g3 g1 hi
      exact .inr (.inl (gate_strong h hr rfl rfl).atomic)
  refine CountedFp.sync_read W.ha hc h10 he s2 whole (gate_strong b5 hr rfl rfl).atomic s1 ⟨by simp [Exec.rel, Exec.acc?, b1, Op.rel, Op.mapR], .inl rfl⟩ ⟨Exec.heads_own hr rfl (by simp [Op.query, Op.blocks]), by simp [Exec.acq, Exec.acc?, hr, Op.acq, Op.mapR], .inl rfl⟩ s1 ?_
  rintro rfl; rw [b1] at hr; cases hr
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.gate_heard
