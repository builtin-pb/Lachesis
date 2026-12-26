import Kernels.MegaMoe.MidF

/-! # The numbers between the products, and their scales, are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem midB_inj {b s r y z b' s' r' y' z' : Nat} (h : Epi.midB b s r y z = Epi.midB b' s' r' y' z') (hs : s ≤ 15) (hr : r < 2) (hy : y < 240) (hz : z < 64) (hs' : s' ≤ 15) (hr' : r' < 2) (hy' : y' < 240) (hz' : z' < 64) : b = b' ∧ s = s' ∧ r = r' ∧ y = y' := by
  unfold Epi.midB at h; omega
theorem scaB_inj {b s r y z b' s' r' y' z' : Nat} (h : Epi.scaB b s r y z = Epi.scaB b' s' r' y' z') (hb : b ≤ 87) (hr : r < 2) (hy : y < 240) (hz : z < 2) (hb' : b' ≤ 87) (hr' : r' < 2) (hy' : y' < 240) (hz' : z' < 2) : b = b' ∧ s = s' ∧ r = r' ∧ y = y' := by
  have code : ∀ {y : Nat}, y < 240 → 128 * (y / 128) + 4 * (y % 32) + y / 32 % 4 < 256 ∧ (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4) / 128 = y / 128 ∧ (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4) % 128 / 4 = y % 32 ∧ (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4) % 4 = y / 32 % 4 := fun {y} h => (by decide +kernel : ∀ y < 240, 128 * (y / 128) + 4 * (y % 32) + y / 32 % 4 < 256 ∧ (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4) / 128 = y / 128 ∧ (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4) % 128 / 4 = y % 32 ∧ (128 * (y / 128) + 4 * (y % 32) + y / 32 % 4) % 4 = y / 32 % 4) y h
  unfold Epi.scaB at h
  obtain ⟨a1, a2, a3, a4⟩ := code hy
  obtain ⟨b1, b2, b3, b4⟩ := code hy'
  generalize 128 * (y / 128) + 4 * (y % 32) + y / 32 % 4 = f at *
  generalize 128 * (y' / 128) + 4 * (y' % 32) + y' / 32 % 4 = f' at *
  have h1 : 2 * r + z < 4 := by omega
  have h1' : 2 * r' + z' < 4 := by omega
  obtain ⟨h2, h3⟩ : 168960 * s + (256 * b + f) = 168960 * s' + (256 * b' + f') ∧ 2 * r + z = 2 * r' + z' := by omega
  obtain ⟨h4, h5⟩ : s = s' ∧ 256 * b + f = 256 * b' + f' := by omega
  obtain ⟨h6, rfl⟩ : b = b' ∧ f = f' := by omega
  refine ⟨h6, h4, by omega, ?_⟩
  have h7 := a2.symm.trans b2
  have h8 := a3.symm.trans b3
  have h9 := a4.symm.trans b4
  clear h h2 h3 a1 a2 a3 a4 b1 b2 b3 b4
  omega
theorem scaB_room {b s r y z : Nat} (hb : b ≤ 87) (hs : s ≤ 15) (hr : r < 2) (hy : y < 240) (hz : z < 2) : 289719552 ≤ Epi.scaB b s r y z ∧ Epi.scaB b s r y z < 300532992 := by unfold Epi.scaB; omega
theorem cp_row {p p' : Nat} (hp : p ∈ Epi.rowCp) (hp' : p' ∈ Epi.rowCp) : Epi.cpRow p ≤ 80 ∧ 40 ∣ Epi.cpRow p ∧ (Epi.cpRow p = Epi.cpRow p' → p = p') := by
  have : ∀ p ∈ Epi.rowCp, ∀ p' ∈ Epi.rowCp, Epi.cpRow p ≤ 80 ∧ 40 ∣ Epi.cpRow p ∧ (Epi.cpRow p = Epi.cpRow p' → p = p') := by decide
  exact this p hp p' hp'
theorem sca_row {x x' : Nat × Nat × Nat} (hp : x ∈ Epi.scaG) (hp' : x' ∈ Epi.scaG) : x.2.1 ≤ 80 ∧ 40 ∣ x.2.1 ∧ (x.2.1 = x'.2.1 → x = x') := by
  have : ∀ x ∈ Epi.scaG, ∀ x' ∈ Epi.scaG, x.2.1 ≤ 80 ∧ 40 ∣ x.2.1 ∧ (x.2.1 = x'.2.1 → x = x') := by decide
  exact this x hp x' hp'
theorem half_row {a a' c c' y : Nat} (h1 : 120 * a + c ≤ y) (h2 : y < 120 * a + c + 40) (h1' : 120 * a' + c' ≤ y) (h2' : y < 120 * a' + c' + 40) (hc : c ≤ 80 ∧ 40 ∣ c) (hc' : c' ≤ 80 ∧ 40 ∣ c') : a = a' ∧ c = c' := by
  obtain ⟨h3, m, rfl⟩ := hc
  obtain ⟨h3', m', rfl⟩ := hc'
  omega

namespace World
/-- A write of the first epilogue, in its task: of slice `s`, block `b` and the thread's rank. -/
structure PutsMid (W : World k d C) (e : W.E) (t : Thread k) (i b s : Nat) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  of : W.Of e t i
  line : W.pc t i ∈ [3605, 4241, 4880, 3622, 4257, 4896]
  writes : W.H.Writes e
  obj : W.H.obj e = false
  low : b ≤ 87
  job : ∃ n, rnd W t i = n + 1 ∧ Job W t.1 n 1 b s
/-- A read of the tokens' loader, in a task of the second kind: of its block of rows, and of the slice of its step. -/
structure TakesMid (W : World k d C) (e : W.E) (t : Thread k) (i b s : Nat) : Prop where
  copy : ∃ v ls, InDev W e t i ⟨ls, .read .weak (.feed .src) v⟩
  line : W.pc t i = 1518 ∨ W.pc t i = 1522
  kind : W.ρ t i 11132 = 2
  block : W.ρ t i 11140 % 88 = b
  slice : W.ρ t i 123809 = s
  few : s < 16

theorem pair_one {c c' r : Nat} (h : ld c = ld c') (h1 : c % 2 = r) (h2 : c' % 2 = r) : c = c' := by unfold ld at h; omega

/-- **The reader is behind the mark of the writer's slice.** -/
theorem first_second {e x : W.E} {t u : Thread k} {i j b s : Nat} (F : PutsMid W e t i b s) (S : TakesMid W x u j b s) (hne : e ≠ x) : W.H.Cause e x := by
  obtain ⟨n, hn, hj⟩ := F.job
  obtain ⟨v, ls, D⟩ := S.copy
  obtain ⟨i0, h1, y, h2, h3, h4⟩ := D.ev
  obtain ⟨n', w, iw, jw, a, f, yw, m, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := slice_fenced h2 (by simp [Exec.tcgen05, h2, h4]) (by rcases S.line with h | h <;> omega) S.kind (rk_lt t)
  have hb := job_low g1 (by decide)
  rw [S.slice, show W.ρ u j 11140 = b by have := S.block; omega] at g1
  obtain ⟨k1, rfl⟩ := job_once hj g1 (by decide)
  obtain ⟨f0, l1, l2, l3⟩ := Epi.mid_done F.of F.obj F.line g6 g5 (pair_one k1 (r := rk t) rfl g2) (hn.trans g4.symm)
  exact D.behind hne l1 l2 (l3.trans g8) g7 (by simp [Exec.issueOf, h1]) g9

/-- **The numbers between the products are safe.** -/
theorem safe_middle (TN : Totals W N) (front : SafeSm W 0 65536) : SafeBuf W 246465792 289719552 := by
  intro o l h1 h2 ho
  have hR : Midway o := ⟨h1, by omega⟩
  obtain ⟨a, _, _, _, _, hla⟩ := allocLoc_byte ho
  have at_ : ∀ {o'}, k.allocLoc 1 (bufA k + o') = some l → o = o' := fun h => by have := KLaunch.allocLoc_inj h ho; omega
  refine safe_dev ho (by change o < 371311872; omega) (fun e => (∃ t i b s c, PutsMid W e t i b s ∧ W.pc t i ∈ Epi.rowCp ∧ InDev W e t i c ∧ (∃ n, W.H.wv e = .num n) ∧ s ≤ 15 ∧ ∃ y z, 120 * ((wp t - 8) / 4) + Epi.cpRow (W.pc t i) ≤ y ∧ y < 120 * ((wp t - 8) / 4) + Epi.cpRow (W.pc t i) + 40 ∧ z < 64 ∧ o = Epi.midB b s (rk t) y z) ∨
    ∃ t i b s, TakesMid W e t i b s ∧ ∃ z < 240, ∃ q < 128, o = 246465792 + 2048 * (240 * b + z) + (128 * s + q)) (fun {e} hi hm hl => ?_) (fun {e} h => ?_) (fun {e} h _ hw => ?_) (fun {e x} h h' _ _ hw hne hu => ?_)
  · rcases mid_use TN hi hl ho hR with ⟨t, i, hil, hp, hm, P⟩ | ⟨i0, c, he⟩
    · exfalso
      have hOf := P.facts.2.2.2.2.2.2.1
      rcases mid_forms.2 _ hm with ⟨h, v, hx⟩ | ⟨br, H, v, c, hx⟩
      · obtain ⟨n, b, s, y, -, -, a1, a2, a3, a4, a5, -, -, a6⟩ := Epi.sca_is TN hOf hx rfl hl
        obtain ⟨z, z1, z2⟩ := a6 l hl
        have := at_ z2
        have h3 := W.wp_lt t
        have := (scaB_room (y := y) a1 a2 (rk_lt t) (by have := (sca_row hx hx).1; dsimp only at this; omega) z1).1
        omega
      · obtain ⟨n, b, s, -, -, -, -, -, -, a6, -⟩ := Epi.out_is TN hOf hx rfl hl
        obtain ⟨z, z1, z2⟩ := a6 l hl
        have := at_ z2
        unfold Epi.outB at this; omega
    · subst hla
      obtain ⟨t, i, y, g1, hil, hp, g⟩ := mid_copy TN he hl ho hR
      rcases g with ⟨g2, g3, g4⟩ | ⟨g2, g⟩
      · left
        have hOf : W.Of e t i := ⟨i0, 0, y, g1, .inr (by simp [Exec.issueOf, he])⟩
        have hw : W.H.Writes e := by simpa [Exec.Writes, Exec.acc?, he] using g2
        obtain ⟨n, b, s, a1, a2, a3, a4, a5, a6⟩ := Epi.mid_is TN hOf hw g3
        obtain ⟨I, hn⟩ := row_copied front he g1 g3 hw fun l hl => by
          obtain ⟨_, _, _, _, _, h⟩ := (a6 l).1 (by simpa [Exec.In, Exec.fp, he] using hl)
          obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h
          exact ⟨_, _, h⟩
        obtain ⟨y', z, b1, b2, b3, b4⟩ := (a6 _).1 hl
        have hli : ∀ p ∈ Epi.rowCp, p ∈ [3605, 4241, 4880, 3622, 4257, 4896] := by decide
        exact ⟨t, i, b, s, c, ⟨hil, hp, hOf, hli _ g3, hw, I.obj, a3, n, a1, a2⟩, g3, I, hn, a4, y', z, b1, b2, b3, at_ b4⟩
      · right
        rcases g with ⟨g3, g4, g5⟩ | ⟨g3, g4, z, z1, q, q1, g5⟩ | ⟨-, g5⟩
        · obtain ⟨ra, ⟨d, s, b, mb, hln⟩, -⟩ := col1518
          obtain ⟨I, v, hop⟩ := bulk_read TN he g1 g2 (g4 ▸ hln) (.inr ⟨_, rfl⟩)
          exact ⟨t, i, _, _, ⟨⟨v, c.fp, by rw [← hop]; exact I⟩, .inl g4, g3, rfl, rfl, step_low hil hp (by omega)⟩, g5⟩
        · omega
        · omega
  · rcases h with ⟨_, _, _, _, _, -, -, I, -⟩ | ⟨_, _, _, _, S, -⟩
    · exact I.data
    · obtain ⟨_, _, I⟩ := S.copy; exact I.data
  · rcases h with ⟨_, _, _, _, _, -, -, -, h, -⟩ | ⟨_, _, _, _, S, -⟩
    · exact h
    · obtain ⟨_, _, I⟩ := S.copy
      obtain ⟨i0, h, -⟩ := I.ev
      simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · have hwp := fun t => W.wp_lt t
    rcases h with ⟨t, i, b, s, c, F, m, I, -, hs, y, z, y1, y2, z1, e1⟩ | ⟨_, _, _, _, S, -⟩
    swap
    · obtain ⟨_, _, I⟩ := S.copy
      obtain ⟨i0, h, -⟩ := I.ev
      simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
    have r1 := cp_row m m
    have y3 : y < 240 := by have := hwp t; omega
    rcases h' with ⟨t', i', b', s', c', F', m', I', -, hs', y', z', y1', y2', z1', e1'⟩ | ⟨u, j, b', s', S, z', z1', q, q1, e1'⟩
    · exfalso
      have r1' := cp_row m' m'
      obtain ⟨rfl, rfl, e2, rfl⟩ := midB_inj (e1.symm.trans e1') hs (rk_lt t) y3 z1 hs' (rk_lt t') (by have := hwp t'; omega) z1'
      obtain ⟨a1, a2⟩ := half_row y1 y2 y1' y2' ⟨r1.1, r1.2.1⟩ ⟨r1'.1, r1'.2.1⟩
      obtain ⟨n, n1, n2⟩ := F.job
      obtain ⟨n', n1', n2'⟩ := F'.job
      obtain ⟨b1, rfl⟩ := job_once n2 n2' (by decide)
      obtain ⟨rfl, rfl⟩ := Epi.cp_one F.lt F'.lt F.past F'.past m ((cp_row m m').2.2 a2).symm (pair_one b1 (r := rk t) rfl e2.symm) a1 (n1.trans n1'.symm)
      obtain ⟨i0, h3, q, h4, -⟩ := I.ev
      obtain ⟨i0', h3', q', h4', -⟩ := I'.ev
      have : i0 = i0' := by
        have hr := List.getElem?_eq_getElem F.lt
        obtain ⟨r, hr2, hu⟩ := (Epi.dev_lines _ (List.mem_append_left _ (List.mem_append_right _ m))).2.2.2 m
        obtain ⟨_, _, _, hrc, -⟩ := Epi.cp_rec hr F.past (valid_of_ev h4 (by simp) hr) hu rfl
        exact own_one hr (by rw [hrc]; rfl) h4 h4'
      exact not_unit hu F'.writes ⟨i0, by simp [Exec.issueOf, h3], by simp [Exec.issueOf, h3', this]⟩
    · left
      have : b = b' ∧ s = s' := by
        rw [e1] at e1'; unfold Epi.midB at e1'; have := rk_lt t; clear r1 h1 h2 hR ho; have := F.low; have := S.few; omega
      obtain ⟨rfl, rfl⟩ := this
      exact first_second F S hne
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_middle
