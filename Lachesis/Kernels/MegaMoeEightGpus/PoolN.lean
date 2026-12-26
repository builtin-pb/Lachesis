import Kernels.MegaMoeEightGpus.PoolM
import Kernels.MegaMoeEightGpus.OwnFull
import Kernels.MegaMoeEightGpus.CellsV

/-! # What the epilogue reads for a place: whose row it is -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- What lines 746 to 748 store: the rank that the row comes from, its number there, and which of its six places names the expert. -/
def originT : Nat → Term
  | 0 => .ternary .selp (.var 5012) (.lit 0) (.binary (.setp .lt 32 false) (.binary (.sub 32) (.var 107170) (.binary (.mulLo 32) (.var 4948) (.var 4900))) (.unary (.popc 32) (.var 4980)))
  | 1 => .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 5084) (.lit 4294967295)) (.lit 2863311531)) (.lit 2)
  | _ => .binary (.sub 32) (.binary (.add 32) (.var 5084) (.lit 4294967295)) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 5084) (.lit 4294967295)) (.lit 2863311531)) (.lit 2)) (.lit 6))
theorem origin_lines : ((List.range 3).all fun w => match line (746 + w) with
    | (none, .st .weak (.sp .global) 4 _ [s]) => ((rd (bankAt (746 + w)) s).any fun t => sameT t (originT w)) && (originT w).avoids (ans 746 0) (ans (746 + w) 8) && placeT.avoids (ans 746 0) (ans (746 + w) 8)
    | _ => false) = true ∧ headOf 757 ≤ 746 ∧ headOf 746 = 722 ∧ headOf 747 = 722 ∧ headOf 748 = 722 := by decide +kernel

/-- **A private byte that is read behind a write of the launch's own** is read from one of its writes. -/
theorem World.mine_read (U : W.X.Each Uses) {o : Nat} (ho : ¬MegaMoeEightGpus.Shared o) {a r w : W.E} (ma : W.Mine a) (wa : W.H.Writes a) (la : W.H.In a (buf k o)) (hr : W.Mine r) (hrf : W.H.rf w (buf k o) r) (nw : ¬W.H.Writes r) (hb : W.H.Cause a r) : W.Mine w := by
  obtain ⟨g1, -, g3, -⟩ := W.ha.wf.rf_wf w _ r hrf
  by_contra hm
  have gp : k.r < 8 := W.set.gpu
  have hk := W.set.number
  have oa : ∀ {a}, W.Mine a → W.X.Of (kernel k.j k.r) a := fun h => hk ▸ (Run.mine_iff (h := W.set)).1 h
  have low : ¬W.H.co w a := W.ha.no_read_overwritten hrf wa la (fun e => hm (e ▸ ma)) (by rintro rfl; exact nw wa) hb
  have plain : ∀ {e : W.E} {n : Nat}, W.X.Of (kernel n k.r) e → W.H.Writes e → W.H.In e (buf k o) → W.H.Plain e := fun {e n} h1 h2 h3 => by
    obtain ⟨κ', hκ'⟩ := h1.fin
    have mw := (Run.mine_iff (h := W.X.ksetup hκ' gp)).2 (hκ' ▸ h1)
    exact ((U κ' _ ⟨e, mw⟩).plain mw (.inr h2) h3).1
  rcases Run.mine_only U gp ho w g1 g3 with i | ⟨i, hi⟩
  · exact low (W.ha.wf.co_init w a i wa ⟨_, g3, la⟩ fun e => hm (e ▸ ma))
  · rcases Nat.lt_trichotomy i k.j with h | rfl | h
    · exact low (co_of (Run.cause hi (oa ma) (Run.earlier gp h) (no_start la) (plain (oa ma) wa la) wa.proxy_ne) g1 wa g3 la fun e => hm (e ▸ ma))
    · exact hm ((Run.mine_iff (h := W.set)).2 (hk ▸ hi))
    · exact W.ha.not_cause_rf hrf (Run.cause (oa hr) hi (Run.earlier gp h) (no_start g3) (plain hi g1 g3) g1.proxy_ne)

namespace World
/-- **Word `w` of the origin of the row at place `p`**: the rank that it comes from, its number there, its place of six, as the lane has them that stores them in the turn (line 746). -/
def At (W : World k C) (p w x : Nat) : Prop := ∃ (u : Thread k) (iu : Nat), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu = 746 ∧ W.place u iu = p ∧ x = (originT w).eval (W.ρ u iu) % 2 ^ 32

/-- **The store of an origin's word** in the turn whose add a lane has heard. -/
theorem origin_put (S : Sums W) (TN : ToldAll W) {p w iu : Nat} {u : Thread k} {a : W.E} (hd : W.AddOf p u iu a) (ca : W.H.tcgen05 a = false) (hw : w < 3) :
    ∃ (x : Nat) (e : W.E) (v : Thread k) (m : Nat), W.At p w x ∧ x < 2 ^ 32 ∧ W.H.ev e = .own v (v, m) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (155357952 + 12 * p + 4 * w) 4, .write .weak x⟩) ∧ W.H.BasePath e a ∧ m < (W.runs v).length ∧ W.Past v m ∧ W.pc v m = 746 + w ∧ W.place v m = p := by
  obtain ⟨d1, d2, y0, d3⟩ := hd
  have hiu := ev_lt d3
  have hpu := past_of d3
  obtain ⟨v, J, b1, b2, b3, b4, b5, b6⟩ := lone_done (K := 726) (p := 757) (B := 761) (by decide) d3 ca le_rfl (by omega) (by omega)
  have T := W.way v
  obtain ⟨o1, o2, o3⟩ := origin_lines
  have o1 := List.all_eq_true.1 o1 w (List.mem_range.2 hw)
  obtain ⟨n1a, n1, n1', -⟩ := T.at_ (q := 746 + w) b3.le b2 (by decide) (by omega) (by omega)
  obtain ⟨n0a, n0, -, -⟩ := T.at_ (q := 746) b3.le b2 (by decide) (by omega) (by omega)
  generalize hm : J - (757 - (746 + w)) = m at n1 n1'
  have hm0 : J - (757 - 746) = m - w := by omega
  rw [hm0] at n0
  have n1 : W.pc v m = 746 + w := n1
  have n0 : W.pc v (m - w) = 746 := n0
  have hml : m < (W.runs v).length := n1'
  have hpm : W.Past v m := b4.mono (by omega)
  have hst : W.pc v m ∈ pullSt := by rw [n1]; exact (by decide : ∀ w < 3, 746 + w ∈ pullSt) w hw
  obtain ⟨x, hr, ad, s, y, h1, h2, rfl⟩ := turn_rec S hml hpm hst
  obtain ⟨e, he⟩ := there hml (b4 m (by omega)) (Option.some.inj ((List.getElem?_eq_getElem hml).symm.trans hr))
  rw [n1] at h1
  rw [h1] at o1
  simp only [Bool.and_eq_true] at o1
  obtain ⟨⟨o4, o5⟩, o6⟩ := o1
  obtain ⟨tm, o7, o8⟩ := (Option.any_eq_true _ _).1 o4
  have N := W.nx (List.getElem?_eq_getElem hml)
  have hv := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st v m).pc = 746 + w from n1]; exact o7)
  rw [h2, sameT_eq o8] at hv
  have hv := Option.some.inj hv
  have hh : headOf (746 + w) ≤ 746 := by
    have : headOf (746 + w) = 722 := (by decide +kernel : ∀ w < 3, headOf (746 + w) = 722) w hw
    omega
  have k1 : ∀ {t : Term}, t.avoids (ans 746 0) (ans (746 + w) 8) = true → t.eval (W.ρ v m) = t.eval (W.ρ v (m - w)) := fun {t} ht => by
    have := T.still' (q := 746) hml.le n1 (by unfold len; omega) hh (by omega) ht
    rwa [show m - (746 + w - 746) = m - w by omega] at this
  have htr : trn W v m = trn W u iu := by
    rw [← b6]
    refine T.cnt_same (by omega) fun q q1 q2 q3 => ?_
    obtain ⟨-, c1, -⟩ := T.at_ (q := 757 - (J - q)) b3.le b2 (by decide) (by omega) (by omega)
    rw [show J - (757 - (757 - (J - q))) = q by omega, q3] at c1; omega
  have hpl : W.place v m = p := by
    rw [← d2]
    exact place_same S hml hiu hpm hpu (by rw [n1]; unfold Turning; omega) (by rw [d1]; unfold Turning; decide) b1 htr
  have hsub : trn W v (m - w) = trn W v m := by
    refine T.cnt_same (by omega) fun q q1 q2 q3 => ?_
    obtain ⟨-, c1, -⟩ := T.at_ (q := 757 - (J - q)) b3.le b2 (by decide) (by omega) (by omega)
    rw [show J - (757 - (757 - (J - q))) = q by omega, q3] at c1; omega
  refine ⟨y % 2 ^ (8 * 4), e, v, m, ⟨v, m - w, by omega, hpm.mono (by omega), n0, ?_, ?_⟩, Nat.mod_lt _ (by decide), ?_, pulled d3 d1 b1 hst htr he, hml, hpm, n1, hpl⟩
  · rw [← hpl]
    exact place_same S (by omega) hml (hpm.mono (by omega)) hpm (by rw [n0]; unfold Turning; decide) (by rw [n1]; unfold Turning; omega) ⟨rfl, rfl⟩ hsub
  · rw [hv, k1 o5]
  · rw [he, n1, hpl]
    have : putAt (746 + w) (ln v) p = 155357952 + 12 * p + 4 * w := by
      have h : w = 0 ∨ w = 1 ∨ w = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp only [putAt] <;> rfl
    rw [this]

/-- The row whose origin a load asks for is one of its tile's. -/
theorem row_there (S : Sums W) (TN : ToldAll W) {t : Thread k} {i c w : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, c, w) ∈ owLd) : owRow (wp t) (ln t) c < W.ρ t i 27820 := by
  have T := W.way t
  have hw8 := (origin_at TN hi hp hx).1
  have hc : c ≤ 88 := (by decide : ∀ x ∈ owLd, x.2.1 ≤ 88) _ hx
  have g := List.all_eq_true.1 row_gates _ hx
  change rowGate (W.pc t i) c = true at g
  have hrng := List.all_eq_true.1 ld_paths.2 _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hrng
  -- the line before a block that has one
  have back : ∀ {j b h}, j ≤ (W.runs t).length → W.pc t j = h → predT h = [b] → (cutOf h).isSome = true → 3466 < h → h < 6503 → ∃ m, j = m + 1 ∧ m < (W.runs t).length ∧ W.pc t m = b := fun {j b h} h1 h2 h3 h4 h5 h6 => by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1' := T.pc0; rw [h0] at h1'; rw [show (W.st t 0).pc = h from h2] at h1'; omega)
      | succ m => exact ⟨m, rfl⟩
    have hpr := came_from W (show m < _ by omega) h2 h6 (by omega) h4
    rw [h3, List.mem_singleton] at hpr
    exact ⟨m, rfl, by omega, hpr⟩
  have row : ∀ {j}, j < (W.runs t).length → W.Past t j → 24 ≤ W.pc t j ∧ W.pc t j < 6503 → (owRowT c).eval (W.ρ t j) = owRow (wp t) (ln t) c := fun h1 h2 h3 => owRowT_eval (who_num h1.le h2 h3).2 ⟨hw8, W.wp_lt t⟩ (ln_num h1.le) (ln_lt t) hc
  have hlow : owRow (wp t) (ln t) c < 2 ^ 32 := by have := W.wp_lt t; have := ln_lt t; unfold owRow; omega
  generalize hpc : W.pc t i = p at g hrng
  unfold rowGate at g
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at g
  obtain ⟨⟨g1, g2⟩, g3⟩ := g
  have g2 : p < 6503 := g2
  obtain ⟨k1, k2⟩ := at_head W hi.le hpc (by unfold len; omega) rfl g1
  split at g3
  swap
  · cases g3
  rename_i b hb
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at g3
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := g3
  have a3 : b < 6503 := a3
  obtain ⟨m, m1, m2, m3⟩ := back (by omega) k1 hb a4 a5 (by omega)
  rw [m1] at k2
  have e1 : W.ρ t i 27820 = W.ρ t m 27820 := by
    rw [k2 27820 (.inr (by unfold ans; omega)), keep_ans W m2 (by decide) (.inl (by rw [m3]; unfold ans; omega))]
  rw [e1]
  have hpm : W.Past t m := hp.mono (by omega)
  rw [Bool.or_eq_true] at a6
  rcases a6 with h | h
  · obtain ⟨j, h4, h5⟩ := List.any_eq_true.1 h
    rw [List.mem_range] at h4
    split at h5
    swap
    · cases h5
    rename_i r u hl
    obtain ⟨tm, h9, h10⟩ := (Option.any_eq_true _ _).1 h5
    rw [sameT_eq h10] at h9
    have hav : (Term.binary (.setp .ge 32 false) (owRowT c) (.var 27820)).avoids (ans (headOf b + j) 0) (ans b 8) = true := by
      have h0 : 27820 < ans (headOf b + j) 0 := by unfold ans; omega
      have h0' : 284 < ans (headOf b + j) 0 ∧ 2 < ans (headOf b + j) 0 := ⟨by omega, by omega⟩
      unfold owRowT moreT half96T
      cases Nat.beq c 0 <;> simp [Term.avoids, blt_dec, h0, h0'.1, h0'.2]
    have hc := T.passed1 (i := m) (p := b) m2.le m3 (by unfold len; omega) (Nat.le_add_right _ _) (by omega) hl h9 hav
    rw [Term.eval, op_ge, row m2 hpm (by omega)] at hc
    have hc := ite01 hc
    simp only [Term.eval] at hc
    have := Nat.mod_le (W.ρ t m 27820) (2 ^ 32)
    omega
  · split at h
    swap
    · cases h
    rename_i a ha
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h⟩ := h
    simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h1
    obtain ⟨h1, hlt⟩ := h1
    have hlt : a < 6503 := hlt
    split at h
    swap
    · cases h
    rename_i r q hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
    obtain ⟨⟨h6, h7⟩, h8⟩ := h
    subst h6
    obtain ⟨tm, h9, h10⟩ := (Option.any_eq_true _ _).1 h8
    rw [sameT_eq h10] at h9
    obtain ⟨l1, l2⟩ := at_head W m2.le m3 (by unfold len; omega) rfl a2
    obtain ⟨m', n1, n2, n3⟩ := back (by omega) l1 ha h2 a1 (by omega)
    rw [n1] at l1 l2
    have hc := (took_br n2 n3 hl h9).1 (by rw [l1]; intro h; rw [h] at h7; simp at h7)
    rw [Term.eval, op_lt, row n2 (hpm.mono (by omega)) (by omega)] at hc
    have hc := ite10 hc
    simp only [Term.eval] at hc
    rw [l2 27820 (.inr (by unfold ans; omega)), keep_ans W n2 (by decide) (.inl (by rw [n3]; unfold ans; omega))]
    have := Nat.mod_le (W.ρ t m' 27820) (2 ^ 32)
    omega

/-- **What a load of the epilogue's finds is the origin of the row that it asks for**, which is one of its tile's. `ρ 27612` is the task's tile, `ρ 27820` its number of rows. -/
theorem origin_read (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i c w : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hx : (W.pc t i, c, w) ∈ owLd) :
    owRow (wp t) (ln t) c < W.ρ t i 27820 ∧ W.At (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) w (W.ρ t (i + 1) (ans (W.pc t i) 0)) := by
  have U := uses_all W
  have hp0 := hp.mono (Nat.le_succ i)
  have hrow := row_there S TN hi hp0 hx
  refine ⟨hrow, ?_⟩
  obtain ⟨h8, hw3, n, s, h1, h2, hb, d, ad, hln, ha⟩ := origin_at TN hi hp0 hx
  have hrng := List.all_eq_true.1 ld_paths.2 _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hrng
  obtain ⟨n1, l1, l2, -, l3, -⟩ := load_rows S h8 hi hp0 (.inl (by omega))
  obtain rfl : n1 = n := by omega
  generalize hy : owRow (wp t) (ln t) c = y at *
  generalize hbb : W.ρ t i 27612 = b at *
  have hy192 : y < 192 := by omega
  have hsz : At.size = 3699186432 := rfl
  -- the load
  obtain ⟨u, pk, hrec, hreg⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_ld1 (show line (W.st t i).pc = _ from hln) ha (W.set.bytes_buf t W.set.gpu (by omega) (by decide) (by decide) (by omega))
  obtain ⟨e, he⟩ := there hi (hp i (Nat.lt_succ_self i)) hrec
  have ce : W.H.tcgen05 e = false := by simp [Exec.tcgen05, he]
  obtain ⟨v, iv, a, d1, d2, d3⟩ := second_heard S TN O he ce h8 (.inl (by omega)) h1 h2 l2 hrow
  obtain ⟨x, e', v', m, q1, q2, q3, q4, q5, q6, q7, q8⟩ := origin_put S TN d1 d2 hw3
  have me : W.Mine e := mine_own he
  have me' : W.Mine e' := mine_own q3
  have hw' : W.H.Writes e' := by simp [Exec.Writes, Exec.acc?, q3, Op.writes, Op.mapR]
  have hre : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
  have hnw : ¬W.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes, Op.mapR]
  have hcau : W.H.Cause e' e := W.ha.base_cause (q4.trans d3) (proxy_own q3 (by simp)) (proxy_own he (by simp)) (same_addr q3 he)
  have fpe : ∀ l, W.H.In e l → W.H.In e' l ∧ ∃ z < 4, l = buf k (155357952 + 12 * (192 * b + y) + 4 * w + z) := fun l hl => by
    have h3 : l ∈ (MegaMoeEightGpus.bytesOf k k.r (155357952 + 12 * (192 * b + y) + 4 * w) 4).map k.byte := by
      have := hl; unfold Exec.In Exec.fp at this; rw [he] at this; exact this
    refine ⟨by unfold Exec.In Exec.fp; rw [q3]; exact h3, ?_⟩
    obtain ⟨l0, h4, rfl⟩ := List.mem_map.1 h3
    obtain ⟨z, h5, h6⟩ := bufRun_byte W.set W.set.gpu l0 h4
    exact ⟨z, h5, h6⟩
  have src : ∀ l, W.H.In e l → W.H.rf e' l e := fun l hl => by
    obtain ⟨hl', z, hz, rfl⟩ := fpe l hl
    obtain ⟨w', hrf⟩ := W.ha.wf.rf_total e _ hre hl
    obtain ⟨g1, -, g3, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hR : Pooled (155357952 + 12 * (192 * b + y) + 4 * w + z) := .inl (by omega)
    have mw := mine_read U (by unfold MegaMoeEightGpus.Shared At.token At.sharedInner; omega) me' hw' hl' me hrf hnw hcau
    obtain ⟨t1, i1, r1, r2, r3, r4⟩ := put_for S TN mw g1 g3 hR
    obtain ⟨t2, i2, s1, s2, s3, s4⟩ := put_for S TN me' hw' hl' hR
    obtain ⟨rfl, rfl⟩ := put_one S r1 s1 r2 s2 r4 s4
    rcases put_same TN r3 s3 with rfl | ⟨i0, -, h⟩
    · exact hrf
    · simp [Exec.issueOf, q3] at h
  have hwv : W.H.wv e' = .num x := by simp [Exec.wv, Exec.acc?, q3, Op.mapR]
  have hrv : W.H.rv e = u := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
  have hfp : W.H.fp e' = W.H.fp e := by unfold Exec.fp; rw [he, q3]; rfl
  have hrv2 : W.H.rv e = W.H.wv e' := W.ha.rv_eq hre src hfp (.inr ⟨_, 8, hwv, fun l hl => by obtain ⟨-, z, -, rfl⟩ := fpe l hl; exact space_none W _ _ ▸ rfl, by
    have h3 : W.H.fp e = (MegaMoeEightGpus.bytesOf k k.r (155357952 + 12 * (192 * b + y) + 4 * w) 4).map k.byte := by unfold Exec.fp; rw [he]; rfl
    have : (W.H.fp e).length = 4 := by rw [h3]; simp [MegaMoeEightGpus.bytesOf]
    rw [this]; omega⟩)
  obtain rfl : u = .num x := by rw [← hrv, hrv2, hwv]
  have hans : W.ρ t (i + 1) (ans (W.pc t i) 0) = x := by
    rw [ans_is W hi (by unfold ans; omega) ⟨le_rfl, by unfold ans; omega⟩, Nat.sub_self, hln]
    change ((W.st t (i + 1)).regs d).getD 0 = x
    rw [hreg]
    change x % 2 ^ (8 * 4) = x
    omega
  rw [hans]; exact q1
end World
end Lachesis.MegaMoeEightGpus
