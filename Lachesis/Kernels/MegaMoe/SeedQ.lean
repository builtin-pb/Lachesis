import Kernels.MegaMoe.SeedR
import Kernels.MegaMoe.MidM

/-! # What a copy out of a warp's place brings is the host's row -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j p x iu : Nat} {a : W.E}

namespace World
/-- **What a copy out reads of a warp's place is from its own turn's copy in**: earlier ones are overwritten, later ones come after it, and so does the last copy, which uses the place again. -/
theorem out_from {c o iw δ δw : Nat} {r w e0 ew : W.E} {tw : Thread k} {b bw : Access Loc W.E .unit} (V : RowUse W c o false r e0 t i δ b) (X : RowUse W c o true w ew tw iw δw bw) (hn : trn W tw iw = trn W t i) (h1 : 1024 ≤ o) (h2 : o < 17408) (hlX : W.H.In w (sm c o)) {w2 : W.E} (hrf : W.H.rf w2 (sm c o) r) : w2 = w := by
  have TN := told_all_right W
  obtain ⟨hw, hrd, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hxw := X.writes.1.2 rfl
  have hxi : ¬W.H.IsInit w := unit_new X.mem.ev
  have hxr : w ≠ r := fun h => by rw [h] at hxw; exact absurd (V.writes.1.1 hxw) (by simp)
  have hc := in_out TN X V hxr hn
  have hwi : ¬W.H.IsInit w2 := fun h => W.ha.no_read_init hrf h hxw hlX hxi hxr hc
  by_contra hne
  have gone : ¬W.H.Cause w2 w := fun h => (W.ha.no_read_overwritten hrf hxw hlX (Ne.symm hne) hxr hc (W.ha.co_of_cause hw hxw ⟨_, hwl, hlX⟩ hne h)).elim
  have h2r : w2 ≠ r := fun h => by rw [h] at hw; exact absurd (V.writes.1.1 hw) (by simp)
  obtain ⟨t', i', hof⟩ := of_any hwi
  by_cases h0 : cnt (W.st t') 5430 i' = 0
  · obtain ⟨wr, e', t2, i2, δ2, b2, U⟩ := row_use TN ⟨t', i', hof, h0⟩ (.inr hw) hwl h1 h2
    obtain rfl := U.writes.1.1 hw
    rcases Nat.lt_trichotomy (trn W t2 i2) (trn W t i) with h | h | h
    · exact gone (turn_order TN U X hne (hn ▸ h))
    · exact hne (row_in_one TN U X (h.trans hn.symm))
    · exact W.ha.not_cause_rf hrf (turn_order TN V U h2r.symm h)
  · obtain ⟨wr, L⟩ := late_use TN (safe_results TN) hof h0 hwi (.inr hw) hwl (by omega)
    have old : Old W r := by
      obtain ⟨-, y, he0⟩ := V.at_
      have hb : 425 ≤ W.pc t i ∧ W.pc t i < 555 ∨ 687 ≤ W.pc t i ∧ W.pc t i < 827 := by
        have := V.how
        simp only [Bool.false_eq_true, ite_false, pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this; omega
      exact ⟨t, i, ⟨e0, _, _, he0, .inr (by simp [Exec.issueOf, V.mem.ev])⟩, row_not_late V.lt hb⟩
    exact W.ha.not_cause_rf hrf (old_late TN (row_old TN c o h1 h2) old (.inl hrd) hrl (by omega) L h2r.symm)

/-- A copy's part as a use of the warp's place. -/
theorem as_use {c o : Nat} {e e0 : W.E} {b : Access Loc W.E .unit} {y : Ev Loc} (hi : i < (W.runs t).length) (hb : 425 ≤ W.pc t i ∧ W.pc t i < 555 ∨ 687 ≤ W.pc t i ∧ W.pc t i < 827) (h0 : W.H.ev e0 = .own t (t, i) j y) (he : W.H.ev e = .unit e0 b) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm c o)) (h1 : 1024 ≤ o) (h2 : o < 17408) :
    ∃ wr δ b', RowUse W c o wr e e0 t i δ b' := by
  obtain ⟨wr, e', t', i', δ, b', U⟩ := row_use (told_all_right W) ⟨t, i, ⟨e0, _, _, h0, .inr (by simp [Exec.issueOf, he])⟩, row_not_late hi hb⟩ hm hl h1 h2
  obtain ⟨-, y', h3⟩ := U.at_
  have h4 := U.mem.ev
  rw [he] at h4; cases h4
  rw [h0] at h3
  obtain ⟨rfl, h5, -⟩ := Event.own.inj h3
  obtain ⟨-, rfl⟩ := Prod.mk.inj h5
  exact ⟨_, _, _, U⟩

/-- **A copy into the pool leaves the row of the place there.** -/
theorem row_leaves {δ q z : Nat} {e0 w r : W.E} {y : Ev Loc} {fp : List Loc} (hx : (W.pc t i, δ) ∈ pullOut) (he : W.H.ev e0 = .own t (t, i) j y) (hw : W.H.ev w = .unit e0 ⟨fp, .copy r⟩) (A : W.At p x) (hz : z < 2048) (hq : q < 2048) (hl : fp[q]? = some (MegaMoe.buf (192314112 + 2048 * p + z))) :
    q = z ∧ ∃ n, W.H.wv w = .num n ∧ bits n (8 * q) 8 = byte k d (inBuffer k (155611392 + 2048 * x + z)) := by
  have TN := told_all_right W
  obtain ⟨-, hx17, hlow⟩ := A.low
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨u, j', ls, u0, a1, a2, a3, a4, a5, a6, a7⟩ := copied_out hx he hw
  -- the place is the add's
  have h1 : 192314112 + 2048 * plc W u j' + q = 192314112 + 2048 * p + z := by
    have := (a5 q hq).symm.trans hl
    simpa using this
  obtain ⟨hpq, rfl⟩ : plc W u j' = p ∧ q = z := by omega
  refine ⟨rfl, ?_⟩
  have hlist : W.pc t i = 537 ∧ δ = 0 ∨ W.pc t i = 804 ∧ δ = 0 ∨ W.pc t i = 823 ∧ δ = 2048 := by simpa [pullOut] using hx
  have hbody := a3.body
  have htells : W.TellsAt u j' := by
    unfold TellsAt
    rcases hbody with h | h
    · refine .inl ⟨h.1, h.2.1, ?_⟩; rw [a2, ite_eq_left (by omega)]
    · refine .inr ⟨h.1, h.2.1, ?_⟩; rw [a2]; split <;> decide
  obtain ⟨ua, ia, b1, b2, b3⟩ := id A
  have hadd : W.pc ua ia = 573 ∨ W.pc ua ia = 845 := b3.imp (·.1) (·.1)
  obtain ⟨c1, c2⟩ := adds_tell TN.toLanes b1 b2 hadd
  have hpa : plc W ua ia = p := by
    rw [← c2, place]
    rcases b3 with ⟨h, h', -⟩ | ⟨h, h', -⟩
    · rw [ite_eq_left h, h']
    · rw [ite_eq_right (by omega), h']
  obtain ⟨rfl, hturn⟩ := tells_one TN.toLanes a3.lt b1 (a3.past.mono (Nat.le_succ j')) b2 htells c1 (hpq.trans hpa.symm)
  -- the turn's copy in
  have hin : ∃ (v : Thread k) (iv : Nat), Mate v t ∧ (W.pc v iv, δ) ∈ pullIn ∧ iv < (W.runs v).length ∧ W.Past v iv ∧ W.Done v iv ∧ trn W v iv = trn W t i ∧ (W.pc v iv < 575 ↔ W.pc t i < 575) := by
    have ce : W.H.tcgen05 e0 = false := by
      obtain ⟨-, rfl, -⟩ := out_events TN hx he
      unfold Exec.tcgen05; rw [he]; rfl
    rcases hlist with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · obtain ⟨v, iv, g1, g2, g3, g4, g5, g6⟩ := lone_done (K := 429) (p := 438) (B := 439) (E := 575) (by decide) he ce le_rfl (by omega) (by omega)
      exact ⟨v, iv, g1, by rw [g2]; decide, g3, g4, g5, g6, by omega⟩
    · obtain ⟨v, iv, g1, g2, g3, g4, g5, g6⟩ := lone_done (K := 691) (p := 700) (B := 701) (E := 847) (by decide) he ce le_rfl (by omega) (by omega)
      exact ⟨v, iv, g1, by rw [g2]; decide, g3, g4, g5, g6, by omega⟩
    · obtain ⟨v, iv, g1, g2, g3, g4, g5, g6⟩ := lone_done (K := 707) (p := 716) (B := 717) (E := 847) (by decide) he ce le_rfl (by omega) (by omega)
      exact ⟨v, iv, g1, by rw [g2]; decide, g3, g4, g5, g6, by omega⟩
  obtain ⟨v, iv, g1, g2, g3, g4, g5, g6, g7⟩ := hin
  obtain ⟨l1, l2, z0, z1, hrec⟩ := in_rec TN g2 g3 g4 (done_valid TN g3 g5)
  obtain ⟨ev0, hev0⟩ := g5 ((own_of (List.getElem?_eq_getElem g3)).2 (by rw [hrec]; rfl) : ownAt W.runs v iv 0 0 = some (.issue .bulkMb))
  obtain ⟨u5, j5, lr, lw, rn, wn, u6, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := copied_in g2 hev0
  obtain rfl : u5 = u := Mate.eq (d1.trans (g1.trans a1.symm)) (d2.trans a2.symm)
  have hrow : W.ρ u5 j5 (if W.pc v iv < 575 then 105127 else 110243) = x := by
    have hn : trn W u5 j5 = trn W u5 ia := d3.turn.trans (g6.trans (a3.turn.symm.trans hturn))
    obtain ⟨r1, r2⟩ := row_same d3.lt b1 hn
    have e1 := d3.body
    -- one kind of turn
    have hkind := same_body a1.symm hi b1 hp b2 (by omega) (by omega) (a3.turn.symm.trans hturn)
    rcases b3 with ⟨h, -, h'⟩ | ⟨h, -, h'⟩
    · rw [ite_eq_left (by omega), r1 (by omega), h']
    · rw [ite_eq_right (by omega), r2 (by omega), h']
  rw [hrow] at d6
  -- the uses of the place
  have hct : v.1 = t.1 := g1.1
  have hwt : wp v = wp t := g1.2
  have hw4 : wp t < 4 := pull_warp hi hp (by omega)
  have ho : 1024 ≤ rowAt (wp t) δ + q ∧ rowAt (wp t) δ + q < 17408 := by unfold rowAt; omega
  have e1 := a7 q hq
  have e2 := d9 q hq
  rw [hct, hwt] at e2
  have fr : W.H.fp r = ls := by unfold Exec.fp; rw [a4]
  have fw : W.H.fp wn = lw := by unfold Exec.fp; rw [d5]
  have fn : W.H.fp rn = lr := by unfold Exec.fp; rw [d4]
  have hinr : W.H.In r (sm t.1 (rowAt (wp t) δ + q)) := by unfold Exec.In; rw [fr]; exact List.mem_of_getElem? e1
  have hinw : W.H.In wn (sm t.1 (rowAt (wp t) δ + q)) := by unfold Exec.In; rw [fw]; exact List.mem_of_getElem? e2
  have hrr : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, a4, Op.reads]
  have hww : W.H.Writes wn := by simp [Exec.Writes, Exec.acc?, d5, Op.writes]
  obtain ⟨wr, δ1, br, V⟩ := as_use (c := t.1.val) hi (by omega) he a4 (.inl hrr) hinr ho.1 ho.2
  obtain rfl := V.writes.2.1 hrr
  have hiv : 425 ≤ W.pc v iv ∧ W.pc v iv < 555 ∨ 687 ≤ W.pc v iv ∧ W.pc v iv < 827 := by
    simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at g2; omega
  obtain ⟨wr, δ2, bw, X⟩ := as_use (c := t.1.val) g3 hiv hev0 d5 (.inr hww) hinw ho.1 ho.2
  obtain rfl := X.writes.1.1 hww
  obtain ⟨w2, hrf⟩ := W.ha.wf.rf_total r _ hrr hinr
  obtain rfl := out_from V X g6 ho.1 ho.2 hinw hrf
  -- the host's byte, through both copies
  have hrn : W.H.Reads rn := by simp [Exec.Reads, Exec.acc?, d4, Op.reads]
  have e3 := d6 q hq
  have hinn : W.H.In rn (MegaMoe.buf (155611392 + 2048 * x + q)) := by unfold Exec.In; rw [fn]; exact List.mem_of_getElem? e3
  obtain ⟨w3, hrf3⟩ := W.ha.wf.rf_total rn _ hrn hinn
  obtain ⟨jj, m1, m2⟩ := rows_source (by omega) (by omega) hrf3
  have bn : ∀ l, W.H.In rn l → Bytes l := fun l h => by
    unfold Exec.In at h; rw [fn] at h
    obtain ⟨z', h3⟩ := List.mem_iff_getElem?.1 h
    have h4 := (List.getElem?_eq_some_iff.1 h3).1
    rw [d6 z' (by omega)] at h3; cases h3
    exact .inl ⟨_, _, rfl⟩
  have br' : ∀ l, W.H.In r l → Bytes l := fun l h => by
    unfold Exec.In at h; rw [fr] at h
    obtain ⟨z', h3⟩ := List.mem_iff_getElem?.1 h
    have h4 := (List.getElem?_eq_some_iff.1 h3).1
    rw [a7 z' (by omega)] at h3; cases h3
    exact .inr ⟨_, _, by unfold rowAt; omega, by unfold rowAt; omega, rfl⟩
  have hgl : (W.H.space (MegaMoe.buf (155611392 + 2048 * x + q))).bits = 8 := by
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    rw [hsp]; rfl
  have p1 := read_part hrf3 (bytes_read TN hrn bn) hgl (by rw [fn]; exact e3) m1 m2
  have hwv : W.H.wv w2 = W.H.rv rn := by simp only [Exec.wv, d5, Exec.acc?]
  obtain ⟨n, hn⟩ := bytes_read TN hrr br'
  have p2 := read_part hrf ⟨n, hn⟩ (by rw [(home_sm W t.1 (rowAt (wp t) δ + q)).2.1]; rfl) (by rw [fr]; exact e1) (by rw [fw]; exact e2) (by rw [hwv]; exact p1)
  rw [hn] at p2
  refine ⟨n, by rw [← hn]; simp only [Exec.wv, hw, Exec.acc?], ?_⟩
  simpa [Val.part] using p2
end World
end Lachesis.MegaMoe
