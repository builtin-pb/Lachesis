import Kernels.MegaMoe.Slices2

/-! # Who has heard a mark -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
/-- A mark on block `b`'s word, or a poll of it. -/
def Reader (W : World k d C) (b : Nat) (e : W.E) : Prop := (∃ u m, W.MarkAt b e u m) ∨ ∃ t i n, W.PollAt b e t i n

/-- It is an access of the word in the device's scope, before the farewell: so it reads no clearing. -/
theorem Reader.how {b : Nat} {e : W.E} (he : W.Reader b e) : ∃ (t : Thread k) (i j : Nat) (op : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨W.marks b, op⟩) ∧ op.scope? = some .gpu ∧ W.H.Reads e ∧ W.H.fp e = W.marks b ∧
    ∀ {z : W.E} {l : Loc}, W.H.rf z l e → (∃ (t' : Thread k) (i' j' : Nat) (v' : Nat), W.H.ev z = .own t' (t', i') j' (.acc ⟨gl k v' 8, .write .weak 0⟩) ∧ Aft W t' i') → False := by
  have go : ∀ {t : Thread k} {i j : Nat} {op : Op Empty .thread}, W.H.ev e = .own t (t, i) j (.acc ⟨W.marks b, op⟩) → op.scope? = some .gpu → W.H.tcgen05 e = false → Fore W t i → ∀ {z : W.E} {l : Loc}, W.H.rf z l e → (∃ (t' : Thread k) (i' j' : Nat) (v' : Nat), W.H.ev z = .own t' (t', i') j' (.acc ⟨gl k v' 8, .write .weak 0⟩) ∧ Aft W t' i') → False := fun {t i j op} g1 g2 g3 g4 {z l} hrf ⟨t', i', j', v', g5, g6⟩ => by
    obtain ⟨cz, pz⟩ := write_ordinary g5
    exact W.ha.not_cause_rf hrf (W.ha.base_cause (grid_cross g1 g5 g4 g6 g3 cz) (proxy_own g1 (by rintro fp v h; injection h with h; injection h with _ h; subst h; cases g2)) pz)
  have lt : ∀ {t : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own t (t, i) j y → i < (W.runs t).length := fun h => by obtain ⟨_, _, _, e, hr, -⟩ := own_pos h; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  rcases he with ⟨u, m, g1, x, z, g2⟩ | ⟨t, i, n', g1, c, g2⟩
  · exact ⟨u, m, 0, _, g2, rfl, (atom_facts g2).2.1, (atom_facts g2).1, go g2 rfl (by simp [Exec.tcgen05, g2]) (fore_epi (lt g2) (past_of g2) (by omega))⟩
  · exact ⟨t, i, 1, _, g2, rfl, (read_facts g2).2.1, (read_facts g2).1, go g2 rfl (by simp [Exec.tcgen05, g2]) (fore_la (lt g2) (past_of g2) (by omega))⟩

/-- **Whose write it reads**: the host's zero, or one mark's. -/
theorem Reader.src {b n : Nat} {e : W.E} (hb : b < 88) (he : W.Reader b e) (hn : W.H.rv e = .num n) : n % 2 ^ 64 = 0 ∨ ∃ w u m, W.MarkAt b w u m ∧ ¬W.H.IsInit w ∧ ∀ l, W.H.In e l → W.H.rf w l e := by
  obtain ⟨t, r, j, op, h1, h2, h3, hfp, far⟩ := he.how
  clear he
  have hin : ∀ l, W.H.In e l ↔ l ∈ W.marks b := fun l => by unfold Exec.In; rw [hfp]
  obtain ⟨-, h64, h16⟩ := buf_room W
  -- who wrote it
  have src : ∀ {w l}, W.H.rf w l e → W.H.IsInit w ∨ ∃ u m, W.MarkAt b w u m := fun {w l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hiw : W.H.IsInit w
    · exact .inl hiw
    right
    obtain ⟨j2, k1, k2⟩ := marks_mem hb ((hin l).1 hl')
    obtain ⟨u, m, j', x, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hl hiw hw k2 (by omega)
    · refine (far hrf ?_).elim
      obtain ⟨w', a', x', hln⟩ := zero_form (W.nx g2).lt g6.1
      obtain ⟨sm, k10⟩ := zero_write W g2 g3 g6.1 g5 g5'
      obtain ⟨v', y', k4, -, k5, k6, k7⟩ := one_write W g2 g3 hln g5 g5'
      obtain ⟨y0, v0, m1, m2, m3⟩ := store_fp W.set (W.nx g2) g3 hln rfl g5 g5'
      obtain rfl : ((a', w' * 1) : Src Nat × Nat) = y0 := List.singleton_inj.1 m1
      obtain rfl : v0 = v' := Option.some.inj (m2.symm.trans k4)
      obtain ⟨j3, m4, m5⟩ := m3 l (by simp only [Exec.In, Exec.fp, g1] at hl; exact hl)
      have m5 := KLaunch.allocLoc_inj m5 k2
      simp only [Nat.mul_one] at m4
      obtain ⟨-, -, m6⟩ := zero_split (List.getElem?_eq_some_iff.1 g2).1 g4 g6.1 hln k4 m4 m5
      obtain rfl : w' = 8 := by
        rcases m6 with ⟨m6, -⟩ | ⟨m6, m7⟩
        · exact m6
        · have := m7 (8426240, 8426944) (by decide); simp only at this; omega
      have k6 := k6 (by omega) (by omega)
      rcases x with ⟨fp, op'⟩
      simp only at k6 k7 k10
      subst k6
      obtain rfl : op' = .write .weak 0 := by rw [k7] at k10 ⊢; injection k10 with _ k10 k11; rw [k11]
      exact ⟨u, m, j', v0, g1, g6.2⟩
    · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 8426240 ∨ 8426944 ≤ x.2.1 ∨ x.1 = 4918) y g6
      have hpu : W.pc u m = 4918 := by omega
      obtain ⟨rfl, b', x', n', z, q1, -, q2⟩ := mark_ev g1 (by simp) hpu
      have : l ∈ W.marks b' := (mark_in ⟨hpu, x', n', q2⟩ l).1 hl
      obtain ⟨j3, k3, k4⟩ := marks_mem q1 this
      have := KLaunch.allocLoc_inj k2 k4
      obtain rfl : b' = b := by omega
      exact ⟨u, m, hpu, x', n', q2⟩
    · omega
  rcases one_source W.ha h3 (fun {w l} hrf => (src hrf).imp_right fun ⟨u, m, g⟩ => ⟨by obtain ⟨-, x, n', g⟩ := g; exact atomic_gpu h1 g h2 rfl, fun l' hl' => (mark_in g l').2 ((hin l').1 hl')⟩) with h0 | ⟨w, hwi, hw⟩
  · left
    exact Nat.le_zero.1 (byte_le (w := 8) (b := 0) (Nat.mod_lt _ (by decide)) fun i0 hi0 => .inl (by
      obtain ⟨e0, l, hrf, hal, g1 | ⟨t', j2, j', x, rc, g1, -⟩⟩ := byte_from W hfp h3 hn (by omega) (by omega) hi0
      · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (8426240 + 8 * b + i0) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
          rw [show inBuffer k (8426240 + 8 * b + i0) + 0 = bufA k + 8426240 + 8 * b + i0 by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
        have := g1.2 _ hz
        rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]
        interval_cases i0 <;> omega
      · exact (not_init_own g1 (h0 _ _ hrf)).elim))
  · obtain ⟨l0, hl0⟩ : ∃ l0, l0 ∈ W.marks b := by
      obtain ⟨l0, k3, -⟩ := (gl_at W (v := bufA k + 8426240 + 8 * b) (w := 8) (by omega) (by omega)).2 0 (by decide)
      exact ⟨l0, List.mem_of_getElem? k3⟩
    obtain ⟨u, m, hM⟩ := (src (hw l0 ((hin l0).2 hl0))).resolve_left hwi
    exact .inr ⟨w, u, m, hM, hwi, hw⟩

/-- A reader of one mark follows it, and reads what it wrote. -/
theorem Reader.hop {b n z x : Nat} {e w : W.E} {u : Thread k} {m : Nat} (hb : b < 88) (he : W.Reader b e) (hn : W.H.rv e = .num n) (hev : W.H.ev w = .own u (u, m) 0 (.acc ⟨W.marks b, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.xor 64)) [x] 8) none (.num z)⟩)) (hw : ∀ l, W.H.In e l → W.H.rf w l e) :
    W.H.Hop w e ∧ n = (z % 2 ^ 64 ^^^ x) % 2 ^ 64 % 2 ^ 64 := by
  obtain ⟨t, r, j, op, h1, h2, h3, hfp, -⟩ := he.how
  clear he
  have hlen : (W.marks b).length = 8 := by
    obtain ⟨-, h64, -⟩ := buf_room W
    exact (gl_at W (v := bufA k + 8426240 + 8 * b) (w := 8) (by omega) (by omega)).1
  have hwv : W.H.wv w = .num ((z % 2 ^ 64 ^^^ x) % 2 ^ 64 % 2 ^ 64) := by
    simp only [Exec.wv, hev, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_xor]; rfl
  have hrv : W.H.rv e = W.H.wv w := W.ha.rv_eq h3 hw ((atom_facts hev).1.trans hfp.symm) (.inr ⟨_, 8, hwv, fun l hl => ?_, ?_⟩)
  · rw [hn, hwv] at hrv
    obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil (W.marks b) (by intro h; rw [h] at hlen; cases hlen)
    exact ⟨⟨⟨⟨_, hw l0 (by unfold Exec.In; rw [hfp]; exact hl0)⟩, hw⟩, .of_acc hev h1 (.inr ⟨by simp [ScopeIncludes, scope?, acc?, hev, Op.scope?], by simp [ScopeIncludes, scope?, acc?, h1, h2]⟩) (by simp) (by rintro v rfl; cases h2)⟩, Val.num.inj hrv⟩
  · rw [hfp] at hl
    obtain ⟨j, -, h5⟩ := marks_mem hb hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
    rw [hsp]; rfl
  · rw [hfp, hlen]; exact Nat.mod_lt _ (by decide)

theorem bit_of {n z x q : Nat} (hn : n = (z % 2 ^ 64 ^^^ x) % 2 ^ 64 % 2 ^ 64) (hq : q < 64) : n.testBit q = (z.testBit q ^^ x.testBit q) := by
  rw [hn, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]; simp [hq]
theorem bit_none {n q : Nat} (hn : n % 2 ^ 64 = 0) (hq : q < 64) : n.testBit q = false := by
  have := Nat.testBit_mod_two_pow n 64 q
  rw [hn] at this; simpa [hq] using this.symm

/-- **Whose bits a reader of the word has**: each bit that is up is of a mark that it has heard. -/
theorem bit_heard {b q : Nat} (hb : b < 88) (hq : q < 64) (e : W.E) : W.Reader b e → ∀ n, W.H.rv e = .num n → n.testBit q = true →
    ∃ w u m s, W.MarkAt b w u m ∧ Relation.TransGen W.H.Hop w e ∧ 2 * s + rk u = q ∧ ∃ n', wp u = 8 ∧ rnd W u m = n' + 1 ∧ Job W u.1 n' 1 b s := by
  have TN := told_all_right W
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun e => W.Reader b e → ∀ n, W.H.rv e = .num n → n.testBit q = true →
    ∃ w u m s, W.MarkAt b w u m ∧ Relation.TransGen W.H.Hop w e ∧ 2 * s + rk u = q ∧ ∃ n', wp u = 8 ∧ rnd W u m = n' + 1 ∧ Job W u.1 n' 1 b s) (fun e ih he n hn hbit => ?_) e
  rcases he.src hb hn with h0 | ⟨w, u, m, hM, hwi, hw⟩
  · rw [bit_none h0 hq] at hbit; cases hbit
  · obtain ⟨n', s, z, s1, s2, s3, s4, hev⟩ := mark_is TN hM
    obtain ⟨hop, hv⟩ := he.hop hb hn hev hw
    rw [bit_of hv hq] at hbit
    by_cases hs : 2 * s + rk u = q
    · exact ⟨w, u, m, s, hM, .single hop, hs, n', s2, s3, s4⟩
    · rw [Nat.testBit_two_pow_of_ne hs, Bool.xor_false] at hbit
      obtain ⟨w1, u1, m1, s', t1, t2, t3⟩ := ih w (hops_before (.single hop)) hwi (.inl ⟨u, m, hM⟩) z (atom_facts hev).2.2 hbit
      exact ⟨w1, u1, m1, s', t1, .tail t2 hop, t3⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.bit_heard
