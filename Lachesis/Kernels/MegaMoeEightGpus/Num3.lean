import Kernels.MegaMoeEightGpus.Num2

/-! # The results are the second product, rounded once -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t v : Thread k} {i j p q x c : Nat} {own : Bool}

/-- **A store of some words to a rank's buffer is there**, word by word, in a run that ends. -/
theorem out_rec (F : Finished W) (hi : i < (W.runs t).length) {a : Src Nat} {xs : List (Src Nat)} {ys : List Nat} (hl : line (W.pc t i) = (none, .st .weak .generic 4 a xs)) {A : Nat} (hq : q < 8) (ha : (W.st t i).val (env k t) a = some (C.buffer k.r q + A)) (h4 : A % 4 = 0) (hA : A + 4 * xs.length ≤ At.size)
    (hy : xs.mapM ((W.st t i).val (env k t)) = some ys) {m : Nat} (hm : m < xs.length) : ∃ e, W.H.ev e = .own t (t, i) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k q (A + 4 * m) 4, .write .weak (ys.getD m 0 % 2 ^ 32)⟩) := by
  have hr := List.getElem?_eq_getElem hi
  have hd : W.Done t i := W.done_of F.runs t i
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl (done_valid F.told hi hd)
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, hv1, h⟩ := h
  rw [ha] at hv1; cases hv1
  replace h := bind_iff.1 h; obtain ⟨ls, h1, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys', h2, h⟩ := h
  have h2 : xs.mapM ((W.st t i).val (env k t)) = some ys' := h2
  rw [hy] at h2; cases h2
  have hrc := (Prod.mk.inj (Option.some.inj h)).1
  have hly : ys.length = xs.length := mapM_len hy
  unfold Env.elems at h1
  replace h1 := bind_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  have hll : ls.length = xs.length := by rw [mapM_len h1, List.length_range]
  have hls := List.getElem?_eq_getElem (show m < ls.length by omega)
  obtain ⟨m', d3, d4⟩ := mapM_nth h1 hls
  obtain rfl : m' = m := by rw [List.getElem?_range hm] at d3; exact (Option.some.inj d3).symm
  have hb := gen_bytes W t (o := A + 4 * m') (w := 4) hq (by omega) (by decide) (by decide) (by omega)
  unfold Env.bytes at hb
  obtain ⟨_, -, hb⟩ := bind_iff.1 hb
  have d4 : (List.range 4).mapM (fun j => (env k t).locate .generic 1 (C.buffer k.r q + A + m' * 4 + j)) = some ls[m'] := d4
  rw [show C.buffer k.r q + A + m' * 4 = C.buffer k.r q + (A + 4 * m') by omega, hb] at d4
  have hget : ys.getD m' 0 = ys[m'] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine hd ((own_of hr).2 ?_ : ownAt W.X.all t i 0 m' = some _)
  rw [← hrc]
  change ((ls.zip ys).map fun (l, x) => Ev.acc ⟨l, .write .weak (x % 2 ^ (8 * 4))⟩)[m']? = _
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip, hget, Option.some.inj d4]; rfl

theorem half_byte (X : Nat) {e β : Nat} (he : e < 2) (hβ : β < 2) : bits (X % 2 ^ 32) (8 * (2 * e + β)) 8 = bits X (16 * e) 16 / 256 ^ β % 256 := by
  unfold bits
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl <;> norm_num <;> omega

/-- **Whoever writes a byte of the results** has it from the lane that loaded that number of the second product and rounded it, in the task of its slice; and in a run that ends it is written. Number `R` of the block's 128. -/
theorem out_lane (F : Finished W) (A : Sits W own p q x c) {sum : Nat → Option Nat} (S : Shows W (kindOf own true) p sum) {c' n s r R : Nat} (J : W.Tasked c' n (kindOf own true) (p / 192) s) (hr : r < 2) (hR : R < 128) {v : Nat} (hv : sum (128 * (2 * s + r) + R) = some v) :
    ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, W.Wrote (bufOf q (resultAt c x (2 * (128 * (2 * s + r) + R) + b))) (a / 256 ^ b % 256) := by
  have Su := F.totals.toSums
  have TN := F.told
  obtain ⟨hs28, -⟩ := slice_few F J
  simp only [ite_true] at hs28
  obtain ⟨h, h5, hfit⟩ := row_fits F A J
  obtain ⟨y, hy⟩ : ∃ y, y = p % 192 := ⟨_, rfl⟩
  have hy' : y < 192 := by omega
  obtain ⟨g, hg, hK, ⟨p0, br, l0', H0, vr, c0⟩, hxo, hx1, hx2⟩ := tail_at (y % 96 / 8) (by omega)
  dsimp only at hx1 hx2
  subst hx1
  have O := Tail.all hg
  have hord := O.ord
  -- the lane
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = 8 + 4 * (y / 96) + y % 8 / 2 := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = 16 * (y % 2) + R / 8 := ⟨_, rfl⟩
  have e4 : w0 % 4 = y % 8 / 2 := by omega
  have e5 : (w0 - 8) / 4 = y / 96 := by omega
  have e6 : l0 % 16 = R / 8 := by omega
  have e7 : l0 / 16 = y % 2 := by omega
  have hrow : owRow w0 l0 (8 * g.K) = y := by unfold owRow; rw [e4, e5, e7, hK]; omega
  obtain ⟨t, v1, v2, v3⟩ := W.thread (ld c' + r) w0 l0 (by
    obtain ⟨us, is, J0⟩ := J.1
    have h1 := W.set.cta us; have h2 : us.1.val = ld c' := J0.2.2.2.1; unfold ld at h2 ⊢; omega) (by omega) (by omega)
  have hld : ld t.1 = ld c' := by rw [v1]; unfold ld; omega
  have hrk : rk t = r := by unfold rk; rw [v1]; unfold ld; omega
  obtain ⟨i, i1, i2, i3, i4⟩ := storer F J (v := t) (by omega) hld h5 hg (by rw [v2, v3, hrow]; omega)
  have hpl := outs_plain _ hxo
  simp only at hpl
  have hrng : 5189 ≤ W.pc t i ∧ W.pc t i < 5766 := by rw [i3]; omega
  have hT : tk W t i = n := by have := turn_tk i1.le (by omega) (.inr hrng); omega
  have Hh : Here W (ld c' + r) w0 l0 n t i := ⟨v1, v2, v3, i1, i2, hT⟩
  -- its task
  obtain ⟨n', a1, a2, a3, -, a4⟩ := epi_task i1 i2 (.inl (by omega))
  obtain rfl : n' = n := by omega
  have f0 := post_pair Su a2 J.1 hld
  have f1 := post_pair Su a3 J.2.1 hld
  have f2 := post_pair Su a4 J.2.2 hld
  -- whose row it stores for
  obtain ⟨-, hwho⟩ := row_known Su TN F.opened F.lone F.totals.count F.slots hxo i1 i2 i3
  rw [v2, v3, hx2, ← hK, hrow, f0, f1, show 192 * (p / 192) + y = p by omega] at hwho
  have whose : W.ρ t i (vr + 2) = q ∧ W.ρ t i vr = x ∧ W.ρ t i (vr + 1) = c ∧ q < 8 ∧ x < k.rows ∧ c ≤ 6 := by
    cases own with
    | true =>
      obtain ⟨rfl, rfl, rfl, hx⟩ : q = k.r ∧ p = x ∧ c = 6 ∧ x < k.rows := A
      rcases hwho with ⟨h1, -⟩ | ⟨-, h1, h2, h3⟩
      · cases h1
      · exact ⟨h1, h2, h3, W.set.gpu, hx, le_rfl⟩
    | false =>
      rcases hwho with ⟨-, h1⟩ | ⟨h1, -⟩
      · have h2 := Sits.stood F A
        obtain ⟨rfl, rfl, rfl⟩ := Stood.who F.slots h2 h1
        exact ⟨rfl, rfl, rfl, h2.low.1, h2.low.2.1, by have := h2.low.2.2; omega⟩
      · exact absurd h1 (by decide)
  obtain ⟨g1, g2, g3, hq, hx, hc⟩ := whose
  have hrows := W.set.host.rows
  obtain ⟨a, x0, x1, x2, x3, hln, hadr⟩ := Out.out_at hxo i1 i2 i3 (by rw [f2]; exact hs28) ⟨by omega, W.wp_lt t⟩ (by omega) (by omega) (by omega)
  rw [g1, g2, g3, f2, hrk, v3, e6] at hadr
  -- what it stores
  obtain ⟨a', xs, hln', hregs⟩ := O.st
  rw [hln] at hln'; cases hln'
  have hys := regs_vals hregs i1 i3
  have hsz : At.size = 3699186432 := rfl
  have hm : R % 8 / 2 < 4 := by omega
  have hA : resultAt c x (256 * (2 * s + r) + 16 * (R / 8)) % 4 = 0 ∧ resultAt c x (256 * (2 * s + r) + 16 * (R / 8)) + 4 * 4 ≤ At.size := by unfold resultAt; omega
  obtain ⟨e, he⟩ := out_rec F i1 (by rw [i3]; exact hln) hq hadr hA.1 (by rw [show ([x0, x1, x2, x3] : List (Src Nat)).length = 4 from rfl]; exact hA.2) hys (m := R % 8 / 2) hm
  obtain ⟨X, hX⟩ : ∃ X, X = W.ρ t i (ans g.sld (R % 8 / 2)) := ⟨_, rfl⟩
  have hval : (([varT g.sld 0, varT g.sld 1, varT g.sld 2, varT g.sld 3] : List Flow.Term).map (Flow.Term.eval (W.ρ t i))).getD (R % 8 / 2) 0 = X := by
    rw [hX]
    rcases (by omega : R % 8 / 2 = 0 ∨ R % 8 / 2 = 1 ∨ R % 8 / 2 = 2 ∨ R % 8 / 2 = 3) with h | h | h | h <;> rw [h] <;> rfl
  rw [hval] at he
  refine ⟨bits X (16 * (R % 2)) 16, Nat.mod_lt _ (by decide), ?_, fun β hβ => ?_⟩
  · rw [hX]
    refine result_value F hg Hh i3 (s := s) S ⟨?_, ?_, ?_⟩ (h := h) ?_ hfit hm (Nat.mod_lt _ (by decide)) (by rw [e4, e5, e7, hK]; omega) ?_
    · rw [← v1, ← f0]; exact a2
    · rw [← v1, ← f1]; exact a3
    · rw [← v1, ← f2]; exact a4
    · obtain ⟨h', h6⟩ := word_all a2 (x' := 5) (by decide)
      rw [← v1, ← post_pair Su h6 h5 hld]; exact h6
    · rw [hrk, e6, ← hv]; congr 1; omega
  · -- the byte
    have hbyte : resultAt c x (2 * (128 * (2 * s + r) + R) + β) = resultAt c x (256 * (2 * s + r) + 16 * (R / 8)) + 4 * (R % 8 / 2) + (2 * (R % 2) + β) := by unfold resultAt; omega
    have ho : 1965103872 ≤ resultAt c x (2 * (128 * (2 * s + r) + R) + β) := by unfold resultAt; omega
    generalize resultAt c x (2 * (128 * (2 * s + r) + R) + β) = o at *
    generalize resultAt c x (256 * (2 * s + r) + 16 * (R / 8)) + 4 * (R % 8 / 2) = B at *
    have hfp : W.H.fp e = (MegaMoeEightGpus.bytesOf k q B 4).map k.byte := by unfold Exec.fp; rw [he]; rfl
    have nth : ∀ z < 4, (W.H.fp e)[z]? = some (bufOf q (B + z)) := fun z hz => by
      rw [hfp, List.getElem?_map]
      unfold MegaMoeEightGpus.bytesOf
      rw [List.getElem?_map, List.getElem?_range hz, Option.map_some, Option.map_some, k.byte_heap, show k.g.memory q = _ from W.set.host.memories q (by omega), ite_eq_left hq]; rfl
    have hin : W.H.In e (bufOf q o) := List.mem_of_getElem? (by rw [hbyte]; exact nth _ (by omega))
    have hwr : W.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes, Op.mapR]
    have me : W.Mine e := mine_own he
    have L : LeavesAt W.X e (bufOf q o) (bits X (16 * (R % 2)) 16 / 256 ^ β % 256) := by
      refine ⟨hwr, hin, fun z hz => ?_⟩
      have hz4 : z < 4 := by have := (List.getElem?_eq_some_iff.1 hz).1; rw [hfp] at this; simpa [MegaMoeEightGpus.bytesOf] using this
      rw [nth z hz4] at hz
      obtain rfl : z = 2 * (R % 2) + β := by
        have h1 := (Prod.mk.inj (Option.some.inj hz)).2
        injection h1 with _ h1; omega
      rw [show W.H.wv e = .num (X % 2 ^ 32) by simp [Exec.wv, Exec.acc?, he, Op.mapR]]
      exact congrArg some (half_byte X (Nat.mod_lt _ (by decide)) hβ)
    refine ⟨⟨e, me, hwr, hin⟩, fun w mw hw hl => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, P⟩ := out_put Su TN F.opened F.lone F.totals.count F.slots me hwr hq ho hin
    obtain ⟨_, _, _, _, _, _, _, _, _, _, P'⟩ := out_put Su TN F.opened F.lone F.totals.count F.slots mw hw hq ho hl
    obtain rfl := P'.one F.uses F.begins Su F.opened hq hl hin P
    exact L
end Lachesis.MegaMoeEightGpus.Num
