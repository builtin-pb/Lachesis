import Kernels.MegaMoe.OwnLastT
import Kernels.MegaMoe.OwnCome

/-! # What the last copy's lines record -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
/-- The results, in the device's memory. -/
def ResultAt (k : KLaunch) (l : Loc) : Prop := ∃ o, 300532992 ≤ o ∧ o < 371311872 ∧ k.allocLoc 1 (bufA k + o) = some l

namespace World
theorem tail_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 5431 ≤ W.pc t i ∧ W.pc t i < 5873) : 8 ≤ wp t := by
  have h1 := role hi hp (by omega)
  have h2 := List.all_eq_true.1 last_role (W.pc t i - 5431) (List.mem_range.2 (by omega))
  rw [show 5431 + (W.pc t i - 5431) = W.pc t i by omega, Bool.and_eq_true, Nat.beq_eq] at h2
  by_contra h3
  have h4 := Nat.testBit_mod_two_pow (roleAt (W.pc t i)) 16 (2 * wp t + rk t)
  have := rk_lt t
  rw [h2.1, h1, Nat.zero_testBit, decide_eq_true (by omega)] at h4; cases h4

theorem slot_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 5507 ∨ W.pc t i = 5508) : W.ρ t i 160417 = trnL W t i % 2 := ((late_is hi.le hp).head (by omega)).1
theorem slot_out {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 5582 ≤ W.pc t i ∧ W.pc t i < 5802) : W.ρ t i 162016 = trnL W t i % 2 ∧ W.ρ t i 162017 = trnL W t i / 2 % 2 := (late_is hi.le hp).turn h
theorem lastMb_ok {w s : Nat} (hw : w < 16) (h8 : 8 ≤ w) (hs : s < 2) : lastMb w s + 8 ≤ smBytes ∧ lastMb w s % 8 = 0 ∧ 205776 ≤ lastMb w s ∧ lastMb w s + 8 ≤ 205904 := by unfold lastMb smBytes; omega

/-- What a wait for the turn's row records. -/
theorem last_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5626) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u0 u1, (W.runs t)[i] = ⟨[[.acc ⟨mb t.1 (lastMb (wp t) (trnL W t i % 2)), .read (.strong .relaxed .cta) (.test (.parity ((trnL W t i / 2 + 1) % 2 == 0))) u0⟩], [.acc ⟨mb t.1 (lastMb (wp t) (trnL W t i % 2)), .read (.strong .acquire .cta) (.wait (.parity ((trnL W t i / 2 + 1) % 2 == 0))) u1⟩]], []⟩ := by
  obtain ⟨x, a, q, body, p0, pos, hint, hl, h⟩ := last_waitL
  have hw := tail_warp hi hp (by omega)
  obtain ⟨s1, s2⟩ := slot_out hi hp (by omega)
  have ok := lastMb_ok (W.wp_lt t) hw (s := trnL W t i % 2) (Nat.mod_lt _ (by decide))
  have v1 := val hi hp hpc (by omega) _ _ h.1 (fun h => by simp only [h _ (.head _)])
  have v2 := val hi hp hpc (by omega) _ _ h.2 (fun h => h _ (.head _))
  obtain ⟨v, l, vq, u0, u1, h1, h2, h3, h4⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_wait (by rw [show (W.st t i).pc = 5626 from hpc]; exact hl) hv
  rw [v1, s1] at h1; cases h1
  rw [mb_own W.set t ok.1 ok.2.1] at h2; cases h2
  rw [v2, s2] at h3
  have h3 := Option.some.inj h3
  have e : Phase.parity.odd vq = ((trnL W t i / 2 + 1) % 2 == 0) := by
    rw [← h3]; change (trnL W t i / 2 % 2 % 2 == 1) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  exact ⟨u0, u1, by rw [h4, e]⟩

/-- What an arrival at the barrier records. -/
theorem last_arr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5508) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨mb t.1 (lastMb (wp t) (trnL W t i % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 4096) (some .ret) u⟩]], []⟩ := by
  obtain ⟨x, a, n', tx, hl, h1, h2, h3⟩ := last_arrL
  have hw := tail_warp hi hp (by omega)
  have s1 := slot_in hi hp (.inr hpc)
  have ok := lastMb_ok (W.wp_lt t) hw (s := trnL W t i % 2) (Nat.mod_lt _ (by decide))
  have v1 := val hi hp hpc (by omega) _ _ h1 (fun h => by simp only [h _ (.head _)])
  have v2 := val hi hp hpc (by omega) _ _ h2 (fun _ => rfl)
  have v3 := val hi hp hpc (by omega) _ _ h3 (fun _ => rfl)
  obtain ⟨v, l, vn, c, vt, u, h1, h2, h3, h4, h5, h6⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_arrive (by rw [show (W.st t i).pc = 5508 from hpc]; exact hl) hv
  rw [v1, s1] at h1; cases h1
  rw [mb_own W.set t ok.1 ok.2.1] at h2; cases h2
  rw [v2] at h3; cases h3
  rw [v3] at h5; cases h5
  have hc : c.1 = 1 := by
    have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl
    rw [this] at h4; cases h4; rfl
  refine ⟨u, ?_⟩
  rw [h6, hc, show (4096 % 2 ^ 32 : Nat) = 4096 from rfl]; rfl

/-- Where the last copy's row stands, and its length. -/
theorem last_src {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5507) {dw sw : Win} {dst src n : Src Nat} {q c : Option (Src Nat)} {f : Bool} {g} (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src (.bytes n) q c f)) :
    ∃ y0, (W.st t i).val (env k d t) src = some (bufA k + y0) ∧ (W.st t i).val (env k d t) n = some 4096 ∧ 300532992 ≤ y0 ∧ y0 ≤ 371311872 - 4096 := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have h := line5507
  rw [← hpc, hl] at h
  split at h
  swap
  · cases h
  rename_i heq
  cases heq
  simp only [Bool.and_eq_true] at h
  obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h.1
  obtain ⟨tn, g3, g4⟩ := (Option.any_eq_true _ _).1 h.2
  obtain rfl := sameT_eq g2
  obtain rfl := sameT_eq g4
  have hrw := row_out hi.le hp (by rw [hpc]; decide)
  have hr' := (out_room W).2.2.2
  have h0 := late_place i hi.le hp
  have hbf := buf hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)
  obtain ⟨hB1, hB2, hB3⟩ := buf_room W
  refine ⟨4096 * W.ρ t i 160416 + 300532992, (rd_ok N0.win N0.lt32 N0.on.2 g1).trans (congrArg some ?_), rd_ok N0.win N0.lt32 N0.on.2 g3, by omega, by omega⟩
  rw [lateT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_wide32, h0, hbf]
  generalize W.ρ t i 160416 = r at *
  generalize bufA k = B at *
  omega

/-- What the last copy records. -/
theorem late_rec {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5507) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ ls ld u0 u1, (W.runs t)[i] = ⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ (some (Access.signal (mb t.1 (lastMb (wp t) (trnL W t i % 2))) (.mb 0 (-4096)) u1)).toList]⟩ ∧ (∀ l ∈ ls, ResultAt k l) ∧
      (∀ l ∈ ld, ∃ o, l = sm t.1 o ∧ lastAt (wp t) (trnL W t i % 2) ≤ o ∧ o < lastAt (wp t) (trnL W t i % 2) + 4096) ∧ ∀ o, lastAt (wp t) (trnL W t i % 2) ≤ o → o < lastAt (wp t) (trnL W t i % 2) + 4096 → sm t.1 o ∈ ld := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨dst, src, n, q, hl, h⟩ := last_in
  have hw := tail_warp hi hp (by omega)
  have hw' := W.wp_lt t
  have s1 := slot_in hi hp (.inl hpc)
  have hs : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
  have ok := lastMb_ok hw' hw hs
  have hsm : smBytes = 205940 := rfl
  have hl' : line (W.pc t i) = _ := (congrArg line hpc).trans hl
  obtain ⟨y0, v1, v2, y1, y2⟩ := last_src hi hp hpc hl'
  have v3 := val hi hp hpc (by omega) _ _ h.1 (fun h => by simp only [h _ (.head _)])
  have v4 := val hi hp hpc (by omega) _ _ h.2 (fun h => by simp only [h _ (.head _)])
  rw [s1] at v3 v4
  obtain ⟨z, hz⟩ : ∃ z, z = 4096 := ⟨_, rfl⟩
  rw [← hz] at v2
  have hmb := mb_own' W t (o := lastMb (wp t) (trnL W t i % 2)) ok.1 ok.2.1
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N0.rec_bytes_mb hl' hv v2 (by omega) v3 v1 v4 hmb
  rw [sa_adr] at a5
  have hzi : (-(z : Int)) = -4096 := by rw [hz]; rfl
  rw [hzi] at a7
  obtain ⟨c1, c2⟩ := run_sm (.inr rfl) (x := lastAt (wp t) (trnL W t i % 2)) (z := z) (by unfold lastAt; omega) a5 W
  refine ⟨ls, ld, u0, u1, a7, fun l hll => ?_, fun l hl => ?_, fun o h1 h2 => c2 o h1 (by omega)⟩
  · obtain ⟨j1, h1, h2⟩ := (mem_run a4).1 hll
    exact ⟨y0 + j1, by omega, by omega, by rw [← Nat.add_assoc]; exact (locGl W.set).1 h2⟩
  · obtain ⟨o, h1, h2, h3⟩ := c1 l hl
    exact ⟨o, h1, h2, by omega⟩

/-- **The last copy's events.** -/
theorem last_events {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc} (hpc : W.pc t i = 5507) (he : W.H.ev e0 = .own t (t, i) j y) :
    j = 0 ∧ y = .issue .bulkMb ∧ (∀ {e : W.E} {j' : Nat} {y' : Ev Loc}, W.H.ev e = .own t (t, i) j' y' → e = e0) ∧ ∃ (ls ld : List Loc) (r w : W.E) (u0 u1 : Val), W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨ld, .copy r⟩ ∧ (∀ l ∈ ls, ResultAt k l) ∧
      (∀ l ∈ ld, ∃ o, l = sm t.1 o ∧ lastAt (wp t) (trnL W t i % 2) ≤ o ∧ o < lastAt (wp t) (trnL W t i % 2) + 4096) ∧ (∀ o, lastAt (wp t) (trnL W t i % 2) ≤ o → o < lastAt (wp t) (trnL W t i % 2) + 4096 → sm t.1 o ∈ ld) ∧
      (∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w ∨ b = .signal (mb t.1 (lastMb (wp t) (trnL W t i % 2))) (.mb 0 (-4096)) u1) ∧
      ∀ {e e' : W.E} {v v' : Val}, W.H.ev e = .unit e0 (.signal (mb t.1 (lastMb (wp t) (trnL W t i % 2))) (.mb 0 (-4096)) v) → W.H.ev e' = .unit e0 (.signal (mb t.1 (lastMb (wp t) (trnL W t i % 2))) (.mb 0 (-4096)) v') → e = e' := by
  have hi := ev_lt he
  obtain ⟨ls, ld, u0, u1, a7, c1, c2, c3⟩ := late_rec hi (past_of he) hpc (valid_ev TN he)
  obtain ⟨b1, b2, b0, ⟨r, w, b', b3, b4, rfl, b5⟩, b6⟩ := bytes_events ((List.getElem?_eq_getElem hi).trans (congrArg some a7)) (m := mb t.1 (lastMb (wp t) (trnL W t i % 2))) (u1 := u1) (fun a ha => by cases ha; rfl) he
  exact ⟨b1, b2, b0, ls, ld, r, w, u0, u1, b3, b4, c1, c2, c3, fun {e b} h => (b5 h).imp id (Or.imp id And.right), b6⟩

/-- **One lane of a warp comes to the copy, or the arrival, in a turn, and once.** -/
theorem late_lone {t u : Thread k} (hm : Mate t u) {i j p : Nat} (hx : p = 5507 ∨ p = 5508) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h1 : W.pc t i = p) (h2 : W.pc u j = p) (hn : trnL W t i = trnL W u j) : t = u ∧ i = j := by
  obtain ⟨c1, -, c2, -⟩ := last_sole
  have ok : soleOk 5486 p = true := by rcases hx with rfl | rfl <;> assumption
  obtain ⟨a1, a2, a3, -⟩ := sole hi h1 (W.clean hp) ok
  obtain ⟨b1, b2, b3, -⟩ := sole hj h2 (W.clean hp') ok
  have cn : ∀ {v : Thread k} {m : Nat}, m < (W.runs v).length → W.Past v m → W.pc v m = p → p - 5486 ≤ m → W.pc v (m - (p - 5486)) = 5486 → cnt (W.st v) 5486 (m - (p - 5486)) = trnL W v m := fun {v m} h1 h2 h3 h4 h5 => by
    have x1 := (late_is h1.le h2).picked (by omega)
    have x2 : trnL W v (m - (p - 5486)) = trnL W v m := (W.way v).cnt_same (Nat.sub_le ..) fun q q1 q2 hq => by
      have y1 := (W.way v).cnt_mono (K := 5486) (show m - (p - 5486) ≤ q by omega)
      obtain ⟨-, g3, -⟩ := (W.way v).at_ (q := 5486 + (q - (m - (p - 5486)))) h1.le h3 (by rcases hx with rfl | rfl <;> decide) (by rcases hx with rfl | rfl <;> exact Nat.le_trans (by decide +kernel) (Nat.le_add_right 5486 _)) (by omega)
      rw [show m - (p - (5486 + (q - (m - (p - 5486))))) = q by omega, hq] at g3
      omega
    have x3 := (late_is (W := W) (t := v) (i := m - (p - 5486)) (by omega) (h2.mono (by omega))).same (by omega)
    omega
  obtain rfl := W.same_lane hm (sole_led hi h1 (W.clean hp) ok) (sole_led hj h2 (W.clean hp') ok)
  have h3 := (W.way t).visit_eq a3 b3 ((cn hi hp h1 a2 a3).trans (hn.trans (cn hj hp' h2 b2 b3).symm))
  exact ⟨rfl, by omega⟩
end World
end Lachesis.MegaMoe
