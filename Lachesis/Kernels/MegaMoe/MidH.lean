import Kernels.MegaMoe.MidG

/-! # The scales of the numbers between the products are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem sca_tile {b s r y z b' s' q z' : Nat} (h : Epi.scaB b s r y z = 289719552 + 4 * (168960 * s' + (256 * b' + z')) + q) (hb : b ≤ 87) (hr : r < 2) (hy : y < 240) (hz : z < 2) (hb' : b' < 88) (hz' : z' < 256) (hq : q < 4) : b = b' ∧ s = s' := by
  have code : 128 * (y / 128) + 4 * (y % 32) + y / 32 % 4 < 256 := by omega
  unfold Epi.scaB at h
  generalize 128 * (y / 128) + 4 * (y % 32) + y / 32 % 4 = f at *
  have h1 : 2 * r + z < 4 := by omega
  have h2 : 168960 * s + (256 * b + f) = 168960 * s' + (256 * b' + z') := by omega
  omega

namespace World
/-- **The scales of the numbers between the products are safe.** -/
theorem safe_scales (TN : Totals W N) : SafeBuf W 289719552 300532992 := by
  intro o l h1 h2 ho
  have hR : Midway o := ⟨by omega, by omega⟩
  obtain ⟨a, _, _, _, _, hla⟩ := allocLoc_byte ho
  have at_ : ∀ {o'}, k.allocLoc 1 (bufA k + o') = some l → o = o' := fun h => by have := KLaunch.allocLoc_inj h ho; omega
  refine safe_dev ho (by change o < 371311872; omega) (fun e => (∃ t i b s x y, PutsMid W e t i b s ∧ x ∈ Epi.scaG ∧ W.pc t i = x.1 ∧ Puts1 W l e t i ∧ 8 ≤ wp t ∧ 120 * ((wp t - 8) / 4) + x.2.1 ≤ y ∧ y < 120 * ((wp t - 8) / 4) + x.2.1 + 40 ∧ (y - (120 * ((wp t - 8) / 4) + x.2.1)) % 32 = ln t ∧ ∃ z < 2, o = Epi.scaB b s (rk t) y z) ∨
    ∃ t i b s, TakesMid W e t i b s ∧ ∃ z < 256, ∃ q < 4, o = 289719552 + 4 * (168960 * s + (256 * b + z)) + q) (fun {e} hi hm hl => ?_) (fun {e} h => ?_) (fun {e} h _ hw => ?_) (fun {e x} h h' hl _ hw hne hu => ?_)
  · rcases mid_use TN hi hl ho hR with ⟨t, i, hil, hp, hm, P⟩ | ⟨i0, c, he⟩
    · left
      obtain ⟨-, hw, -, hob, -, -, hOf, -⟩ := P.facts
      rcases mid_forms.2 _ hm with ⟨h, v, hx⟩ | ⟨br, H, v, c, hx⟩
      · obtain ⟨n, b, s, y, b1, b2, a1, a2, a3, a4, a5, a7, -, a6⟩ := Epi.sca_is TN hOf hx rfl hl
        obtain ⟨z, z1, z2⟩ := a6 l hl
        have hli : ∀ x ∈ Epi.scaG, x.1 ∈ [3605, 4241, 4880, 3622, 4257, 4896] := by decide
        exact ⟨t, i, b, s, _, y, ⟨hil, hp, hOf, hli _ hx, hw, hob, a1, n, b1, b2⟩, hx, rfl, P, a3, a4, a5, a7, z, z1, at_ z2⟩
      · exfalso
        obtain ⟨n, b, s, -, -, -, -, -, -, a6, -⟩ := Epi.out_is TN hOf hx rfl hl
        obtain ⟨z, z1, z2⟩ := a6 l hl
        have := at_ z2
        unfold Epi.outB at this; omega
    · subst hla
      obtain ⟨t, i, y, g1, hil, hp, g⟩ := mid_copy TN he hl ho hR
      rcases g with ⟨g2, g3, -⟩ | ⟨g2, g⟩
      · exfalso
        obtain ⟨n, b, s, -, -, a3, a4, -, a6⟩ := Epi.mid_is TN (x := e) (u := t) ⟨i0, 0, y, g1, .inr (by simp [Exec.issueOf, he])⟩ (by simpa [Exec.Writes, Exec.acc?, he] using g2) g3
        obtain ⟨y, z, b1, b2, b3, b4⟩ := (a6 _).1 hl
        have := at_ b4
        have := (cp_row g3 g3).1
        have := W.wp_lt t; have := rk_lt t
        unfold Epi.midB at *; omega
      · right
        rcases g with ⟨g3, g4, z, z1, q, q1, g5⟩ | ⟨g3, g4, g5⟩ | ⟨-, g5⟩
        · have := step_low hil hp (by omega); omega
        · obtain ⟨rb, ⟨d, s, a, mb, hln⟩, -⟩ := col1522
          obtain ⟨I, v, hop⟩ := bulk_read TN he g1 g2 (g4 ▸ hln) (.inr ⟨_, rfl⟩)
          exact ⟨t, i, _, _, ⟨⟨v, c.fp, by rw [← hop]; exact I⟩, .inr g4, g3, rfl, rfl, step_low hil hp (by omega)⟩, g5⟩
        · omega
  · rcases h with ⟨_, _, _, _, _, _, -, -, -, P, -⟩ | ⟨_, _, _, _, S, -⟩
    · exact P.facts.1
    · obtain ⟨_, _, I⟩ := S.copy; exact I.data
  · rcases h with ⟨_, _, _, _, _, _, -, -, -, P, -⟩ | ⟨_, _, _, _, S, -⟩
    · exact P.facts.2.2.1
    · obtain ⟨_, _, I⟩ := S.copy
      obtain ⟨i0, h, -⟩ := I.ev
      simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · have hwp := fun t => W.wp_lt t
    rcases h with ⟨t, i, b, s, c, y, F, m, hpc, P, w1, y1, y2, y3, z, z1, e1⟩ | ⟨_, _, _, _, S, -⟩
    swap
    · obtain ⟨_, _, I⟩ := S.copy
      obtain ⟨i0, h, -⟩ := I.ev
      simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
    have r1 := sca_row m m
    have y4 : y < 240 := by have := hwp t; omega
    rcases h' with ⟨t', i', b', s', c', y', F', m', hpc', P', w1', y1', y2', y3', z', z1', e1'⟩ | ⟨u, j, b', s', S, z', z1', q, q1, e1'⟩
    · have r1' := sca_row m' m'
      obtain ⟨rfl, rfl, e2, rfl⟩ := scaB_inj (e1.symm.trans e1') F.low (rk_lt t) y4 z1 F'.low (rk_lt t') (by have := hwp t'; omega) z1'
      obtain ⟨a1, a2⟩ := half_row y1 y2 y1' y2' ⟨r1.1, r1.2.1⟩ ⟨r1'.1, r1'.2.1⟩
      obtain ⟨n, n1, n2⟩ := F.job
      obtain ⟨n', n1', n2'⟩ := F'.job
      obtain ⟨b1, rfl⟩ := job_once n2 n2' (by decide)
      have k1 := sca_warp F.lt F.past m hpc
      have k2 := sca_warp F'.lt F'.past m' hpc'
      obtain rfl : t = t' := thr_ext (pair_one b1 (r := rk t) rfl e2.symm) (by omega) (by rw [← y3, ← y3', a1, a2])
      exact (P.order P' hl hne).imp id .inl
    · left
      obtain ⟨rfl, rfl⟩ := sca_tile (e1.symm.trans e1') F.low (rk_lt t) y4 z1 (by rw [← S.block]; exact Nat.mod_lt _ (by decide)) z1' q1
      exact first_second F S hne
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_scales
