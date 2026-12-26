import Kernels.MegaMoe.PoolG
import Kernels.MegaMoe.LoadI
import Kernels.MegaMoe.PlacesM
import Kernels.MegaMoe.Epi2
import Kernels.MegaMoe.Slices2

/-! # Who reads there, and what he has heard before -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem ld_lines : ((wtLd ++ owLd.map (·.1)).all fun p => (match line p with | (none, .ld .weak (.sp .global) 4 [_] _) => true | _ => false) && Nat.ble 2941 p && Nat.blt p 5395) = true ∧ (wtLd.all fun p => within Epi.path1 p) = true ∧ (owLd.all fun x => within Epi.path2 x.1) = true ∧
    domOk 2924 [(2925, 4923), (4924, 5395)] = true ∧ headOf 2924 ≤ 2923 ∧ (∀ p ∈ poolLs, p ∈ pullSt ∨ p ∈ wtLd ∨ ∃ x ∈ owLd, x.1 = p) := by decide +kernel
theorem and_kind : ∀ x ≤ 2, ((x &&& 4294967293) = 1 → x = 1) ∧ ((x &&& 4294967293) ≠ 1 → x ≠ 0 → x = 2) := by decide

namespace World
/-- **A weight is loaded in a task of the first kind, an origin in one of the second.** -/
theorem load_kind (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h2 : W.ρ t i 23460 ≤ 2) : (W.pc t i ∈ wtLd → W.ρ t i 23460 = 1) ∧ ((∃ c, (W.pc t i, c) ∈ owLd) → W.ρ t i 23460 = 2) := by
  obtain ⟨-, a2, a3, a4, a5, -⟩ := ld_lines
  have hw : W.pc t i ∈ wtLd ∨ (∃ c, (W.pc t i, c) ∈ owLd) → 8 ≤ wp t ∧ wp t < 16 := fun h => ⟨epi_warp hi hp (by
    have h3 := (by decide : ∀ p ∈ wtLd ++ owLd.map (·.1), 2739 ≤ p ∧ p < 5406) (W.pc t i) (List.mem_append.2 (h.imp id fun ⟨c, h⟩ => List.mem_map.2 ⟨_, h, rfl⟩)); exact h3), W.wp_lt t⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hin := List.all_eq_true.1 a2 _ h
    obtain ⟨_, -, -, h3, -⟩ := Epi.kind_of hi hp (hw (.inl h)) (.inl hin)
    exact (and_kind _ h2).1 (h3 hin)
  · obtain ⟨c, hc⟩ := id h
    have hin : within Epi.path2 (W.pc t i) = true := List.all_eq_true.1 a3 _ hc
    obtain ⟨_, -, -, -, h3⟩ := Epi.kind_of hi hp (hw (.inr h)) (.inr hin)
    refine (and_kind _ h2).2 (h3 hin) fun h0 => ?_
    have T := W.way t
    have hrg : within [(2925, 4923), (4924, 5395)] (W.pc t i) = true := by
      have := (by decide : ∀ x ∈ owLd, within [(2925, 4923), (4924, 5395)] x.1 = true) _ hc; exact this
    obtain ⟨m, g1, g2, g3⟩ := T.since_dom a4 hi.le hrg (T.pc_lt hi)
    have g2 : W.pc t m = 2924 := g2
    obtain ⟨-, -, ⟨b1, b2, -⟩, -⟩ := stops
    have hc := T.passed1 (i := m) (p := 2924) (q := 2923) (r := 2288) (u := 5395) (by omega) g2 (by decide) a5 (by decide) b1 b2 (by decide)
    have e1 : W.ρ t i 23460 = W.ρ t m 23460 := T.hold_ans (K := 2920) (k := 0) (by decide) (by decide) g1.le hi.le fun q h1 h2 h3 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · have := g3 q h1 h2.le; rw [h3] at this; revert this; decide
      · subst h1; rw [show (W.st t m).pc = 2924 from g2] at h3; cases h3
    simp only [Term.eval, op_eq, ← e1, h0] at hc
    cases hc

/-- **Who reads a byte that is written for a place has heard the place's add**: a load of the epilogue, of a weight or an origin; or a tile of the tokens' loader's, behind a fence for what the device's memory holds. -/
theorem take_heard {e : W.E} {l : Loc} {o : Nat} (hw : ¬W.H.Writes e) (hi0 : ¬W.H.IsInit e) (hl : W.H.In e l) (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Pooled o) :
    W.H.Data e ∧ ∀ {P p f : Nat}, Seat (rowsOf C (rows k)) P p f → (∃ (t : Thread k) (i : Nat), W.Spot t i p o) → ∃ (u : Thread k) (iu : Nat) (a : W.E), W.AddOf p u iu a ∧ (W.H.proxy e = .generic ∧ ¬(192314112 ≤ o ∧ o < 235567872) ∧ W.H.BasePath a e ∨ ∃ g, W.H.BasePath a g ∧ W.H.ProxyFence g g e ∧ W.H.BasePath g e) := by
  have TN := told_all_right W
  obtain ⟨-, h64, h16⟩ := buf_room W
  -- the place of a byte
  have pre : ∀ {P p f : Nat}, Seat (rowsOf C (rows k)) P p f → (∃ (t : Thread k) (i : Nat), W.Spot t i p o) → p ≤ 21119 ∧ scr (p % 240) < 256 ∧
      ((∃ x < 2048, o = 192314112 + 2048 * p + x) ∨ (∃ c < 16, ∃ x < 4, o = 235567872 + 4 * (168960 * c + 256 * (p / 240) + scr (p % 240)) + x) ∨ (∃ x < 4, o = 246381312 + 4 * p + x) ∨ ∃ c, c ≤ 8 ∧ c % 4 = 0 ∧ ∃ x < 4, o = 155357952 + 12 * p + c + x) := fun hs ⟨t, i, h⟩ => by
    refine ⟨hs.low TN.each (sum_blk TN.small), scr_lt (Nat.mod_lt _ (by decide)), ?_⟩
    rcases h with ⟨-, h⟩ | ⟨-, x, h1, h2⟩ | ⟨-, h⟩ | ⟨c, h, x, h1, h2⟩
    · exact .inl h
    · exact .inr (.inl ⟨_, Nat.mod_lt _ (by decide), x, h1, h2⟩)
    · exact .inr (.inr (.inl h))
    · have := (by decide : ∀ x ∈ owSt, x.2 ≤ 8 ∧ x.2 % 4 = 0) _ h
      exact .inr (.inr (.inr ⟨c, this.1, this.2, x, h1, h2⟩))
  obtain rfl : l = .heap 0 o := Option.some.inj (ho.symm.trans (W.set.arr_loc .buffer (show o < Arr.size k .buffer by change o < 371311872; unfold Pooled at hR; omega)))
  rcases dev_use TN hl hi0 with ⟨t, i, j, b, rc, hev, hr, hv, hp, ⟨st, h1, h2⟩, hg, -, -, y, g1, v, j', g4, g5, g6, g7⟩ | ⟨⟨i0, b, hev⟩, -⟩
  · have hi := (List.getElem?_eq_some_iff.1 hr).1
    have hvo := KLaunch.allocLoc_inj g7 ho
    have hin := own_who TN hi hp g1 g4 g5 hvo hR
    have hld : W.pc t i ∈ wtLd ∨ ∃ c, (W.pc t i, c) ∈ owLd := by
      rcases ld_lines.2.2.2.2.2 _ hin with h | h | ⟨⟨p', c⟩, h, h'⟩
      · exfalso
        have hgw : gwr (line (W.pc t i)).2 = true := (by decide +kernel : ∀ p ∈ pullSt, gwr (line p).2 = true) _ h
        have := gwr_writes hr hv hg hgw h1 h2
        apply hw
        rcases b with ⟨fp, op⟩
        cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR] at this ⊢
      · exact .inl h
      · exact .inr ⟨c, h' ▸ h⟩
    have hm : W.pc t i ∈ wtLd ++ owLd.map (·.1) := List.mem_append.2 (hld.imp id fun ⟨c, h⟩ => List.mem_map.2 ⟨_, h, rfl⟩)
    have hlf := List.all_eq_true.1 ld_lines.1 _ hm
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hlf
    obtain ⟨⟨hlf, hr1⟩, hr2⟩ := hlf
    have hdat : W.H.Data e ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic := by
      split at hlf
      · rename_i hln
        obtain ⟨_, _, _, _, -, -, h7, -⟩ := (W.nx hr).rec_ld hln hv
        rw [h7, List.mem_singleton] at h1; subst h1
        obtain ⟨_, -, h8⟩ := List.mem_map.1 h2
        injection h8 with h8; subst h8
        exact ⟨.read hev, by simp [Exec.tcgen05, hev], proxy_own hev (by simp)⟩
      · cases hlf
    obtain ⟨n, u, iu, k1, k2, k3, k4⟩ := epi_task hi hp (by have := (by decide : ∀ p ∈ wtLd ++ owLd.map (·.1), p ≠ 4923) _ hm; omega)
    have h87 := (word_low TN k3).2.2 rfl
    obtain ⟨kd1, kd2⟩ := load_kind TN hi hp ((word_low TN k2).1 rfl)
    obtain ⟨z, hz, z1, z2⟩ := load_at hi hp hld h87
    refine ⟨hdat.1, fun {P p f} hs hsp => ?_⟩
    obtain ⟨hlow, hsc, spot⟩ := pre hs hsp
    have hj4 : ∀ {q : Prop}, y.2 = 4 ∧ q → j' < 4 := fun h => h.1 ▸ g5
    rcases hld with h | h
    · obtain ⟨e1, e2⟩ := z1 h y g1
      rw [g4] at e2
      have e2 := Option.some.inj e2
      have hpb : p / 240 = W.ρ t i 23468 := by
        generalize W.ρ t i 23468 = b0 at *
        generalize scr (p % 240) = s at *
        rcases spot with ⟨x, x1, x2⟩ | ⟨c, c1, x, x1, x2⟩ | ⟨x, x1, x2⟩ | ⟨c, c1, c2, x, x1, x2⟩ <;> omega
      rw [kd1 h] at k2
      obtain ⟨u', iu', a, d1, -, d2⟩ := first_heard hev hdat.2.1 (epi_warp hi hp (by omega)) (by omega) k1 ⟨_, _, k2⟩ ⟨_, _, k3⟩ hs hpb
      exact ⟨u', iu', a, d1, .inl ⟨hdat.2.2, by omega, d2⟩⟩
    · obtain ⟨e1, e2⟩ := z2 h y g1
      rw [g4] at e2
      have e2 := Option.some.inj e2
      have hpb : p / 240 = W.ρ t i 23468 := by
        generalize W.ρ t i 23468 = b0 at *
        generalize scr (p % 240) = s at *
        rcases spot with ⟨x, x1, x2⟩ | ⟨c, c1, x, x1, x2⟩ | ⟨x, x1, x2⟩ | ⟨c, c1, c2, x, x1, x2⟩ <;> omega
      rw [kd2 h] at k2
      obtain ⟨u', iu', a, d1, -, d2⟩ := second_heard hev hdat.2.1 (epi_warp hi hp (by omega)) (by omega) k1 ⟨⟨_, _, k2⟩, ⟨_, _, k3⟩, ⟨_, _, k4⟩⟩ hs hpb
      exact ⟨u', iu', a, d1, .inl ⟨hdat.2.2, by omega, d2⟩⟩
  · obtain ⟨t, i, y, h1, hi, hp, ⟨-, h3⟩ | ⟨h3, hk, hc⟩⟩ := pool_copy TN hev hl ho hR
    · exfalso; apply hw
      rcases b with ⟨fp, op⟩
      cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes] at h3 ⊢
    have hpc : W.pc t i = 1518 ∨ W.pc t i = 1522 := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hw4 := la_warp hi hp (by omega)
    obtain ⟨j, hx⟩ : ∃ j, (W.pc t i, j) ∈ putCp := by rcases hpc with h | h <;> rw [h] <;> [exact ⟨3, by decide⟩; exact ⟨4, by decide⟩]
    obtain ⟨g, hg⟩ := in_step (List.mem_append_left _ (List.mem_append_left _ (puts_full _ hx).1)) (by omega) hi hp rfl
    obtain ⟨ls, ld, lf, u0, u1, r1, r2, -⟩ := put_rec TN hx hi hp (valid_ev TN h1) hg
    -- the unit is the copy's read
    have hun : y = .issue .bulkMb ∧ b = ⟨ls, .read .weak (.feed .src) u0⟩ := by
      obtain ⟨t', n', w, j2, rc, b0, x, q1, q2, q3, q4, q5, -, -, q6, q7, -⟩ := unit_pos hev
      rw [h1] at q3
      cases q3
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans q1)
      rw [r1] at q2 q4
      have hw0 : w = 0 ∧ y = .issue .bulkMb := by
        match w, q4 with
        | 0, q4 => exact ⟨rfl, by simpa using q4.symm⟩
        | w + 1, q4 => simp at q4
      obtain ⟨rfl, rfl⟩ := hw0
      refine ⟨rfl, ?_⟩
      have hb0 : b0 ∈ [⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩, .signal (mb t.1 (205664 + 8 * (g % 5))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1] ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) := by
        simp only [List.getElem?_cons_zero, Option.bind_some] at q2
        exact List.mem_of_getElem? q2
      rw [h3] at q6
      have : b0 = ⟨ls, .read .weak (.feed .src) u0⟩ := by
        rcases List.mem_append.1 hb0 with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h
          · exact h
          · rw [h] at q6; cases q6
          · rw [h] at q6; cases q6
        · split at h
          · cases h
          · rw [List.mem_singleton.1 h] at q6; cases q6
      subst this
      rcases b with ⟨fp, op⟩
      have q8 := (q7 .weak (.feed .src) u0).1 rfl
      simp only at q5 q8
      rw [q5, q8]
    obtain ⟨rfl, rfl⟩ := hun
    have hspc : ∀ l ∈ ls, W.H.space l = .global := fun l hl => by
      obtain ⟨v, hv⟩ := r2 l hl
      obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
      obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hv
      rw [hsp]; rfl
    have hdat : W.H.Data e := .unit_read hev
    have hrg : 1445 ≤ W.pc t i ∧ W.pc t i < 1555 := by clear * - hpc; omega
    have hedge : W.H.BasePath i0 e := IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, hev, Op.obj], by simp [Exec.issueOf, hev]⟩
    have c0 : W.H.tcgen05 i0 = false := by simp only [Exec.tcgen05, h1]; rfl
    have hfen : ∀ {g0 : W.E} {m : Nat}, W.H.ev g0 = .own t (t, m) 0 (.fence (.proxy (.sp .global))) → W.H.ProxyFence g0 g0 e := fun {g0 m} d2 => by
      refine ⟨?_, ?_⟩
      · have : W.H.originCta e = W.H.ctaOf g0 := by
          rw [cta_own d2]; unfold Exec.originCta; rw [hev]; exact cta_own h1
        rw [this]; simp
      · rw [d2]
        refine ⟨rfl, ?_, fun l hl => ⟨hspc l (by simpa [Exec.In, Exec.fp, hev] using hl), fun h => ?_⟩⟩
        · unfold Exec.proxy
          rw [hev]
          have h6 : ls.all (W.H.space · != .tmem) = true := List.all_eq_true.2 fun l hl => by rw [hspc l hl]; rfl
          simp [Op.operand?, Op.obj, Exec.asyncOp, h1, h6, show AsyncOp.bulkMb.asyncProxy = true from rfl]
        · cases h
    -- the round
    obtain ⟨n, u, iu, k1, k2⟩ := la_word (p := 1379) (x := 0) (by simp) hi hp (by omega)
    obtain ⟨n', u', iu', k3, k4⟩ := la_word (p := 1380) (x := 4) (by simp) hi hp (by omega)
    obtain rfl : n' = n := by omega
    have h87 : W.ρ t i 11140 ≤ 87 := (word_low TN k4).2.2 rfl
    rw [show W.ρ t i (ans 1379 0) = 1 from hk] at k2
    have k2 : Posted W t.1 n' 0 1 := ⟨u, iu, k2⟩
    have e4 : W.ρ t i (ans 1380 0) = W.ρ t i 11140 := rfl
    rw [e4] at k4
    have k4 : Posted W t.1 n' 4 (W.ρ t i 11140) := ⟨u', iu', k4⟩
    refine ⟨hdat, fun {P p f} hs hsp => ?_⟩
    obtain ⟨hlow, hsc, spot⟩ := pre hs hsp
    have hpb : p / 240 = W.ρ t i 11140 := by
      rw [Nat.mod_eq_of_lt (show W.ρ t i 11140 < 88 by omega)] at hc
      generalize W.ρ t i 11140 = b0 at *
      generalize scr (p % 240) = s at *
      rcases hc with ⟨-, z, z1, q, q1, hc⟩ | ⟨-, c0, z0, z, z1, q, q1, hc⟩ <;> rcases spot with ⟨x, x1, x2⟩ | ⟨c, c1, x, x1, x2⟩ | ⟨x, x1, x2⟩ | ⟨c, c1, c2, x, x1, x2⟩ <;> omega
    obtain ⟨v, iv, a, g0, m, d1, -, d2, d3, d4⟩ := loader_heard h1 c0 hw4 hrg k1 k2 k4 hs hpb
    exact ⟨v, iv, a, d1, .inr ⟨g0, d3, hfen d2, d4.trans hedge⟩⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.take_heard
