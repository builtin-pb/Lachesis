import Kernels.MegaMoe.Places5

/-! # What a wait for a block of rows has heard -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem mem_gl' (W : World k d C) {b o : Nat} {l : Loc} (hb : b ≤ 87) (hl : l ∈ rowsW k b) : ∃ j < 4, k.allocLoc 1 (bufA k + (37632 + 4 * b + j)) = some l := by
  obtain ⟨-, h64, -⟩ := buf_room W
  obtain ⟨h1, h2⟩ := gl_at W (v := bufA k + 37632 + 4 * b) (w := 4) (by omega) (by omega)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
  have hlt : j < 4 := by have := (List.getElem?_eq_some_iff.1 hj).1; rwa [show (rowsW k b).length = 4 from h1] at this
  obtain ⟨l', h3, h4⟩ := h2 j hlt
  rw [hj] at h3; cases h3
  exact ⟨j, hlt, by rw [show bufA k + (37632 + 4 * b + j) = bufA k + 37632 + 4 * b + j by omega]; exact h4⟩

namespace World
/-- An add to the word of block `b`. -/
def Adds (W : World k d C) (b : Nat) (a : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (x : Access Loc Empty .thread), W.H.ev a = .own t (t, i) j (.acc x) ∧ (W.pc t i = 573 ∨ W.pc t i = 845) ∧ place W t i / 240 = b
/-- How much it adds. -/
def amt (W : World k d C) (a : W.E) : Nat := match W.H.ev a with | .own _ _ _ (.acc ⟨_, .rmw _ (.atom _ [x] _) _ _⟩) => x | _ => 0

theorem adds_ev (TN : Lanes W N) {b : Nat} {a : W.E} (h : Adds W b a) : ∃ (t : Thread k) (i R f : Nat) (u : Val), (W.pc t i = 573 ∨ W.pc t i = 845) ∧ i < (W.runs t).length ∧ W.Past t i ∧ AddAt W N t i R f (amt W a) ∧ place W t i / 240 = b ∧ W.H.ev a = .own t (t, i) 0 (.acc ⟨rowsW k b, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [amt W a] 4) none u⟩) := by
  obtain ⟨t, i, j, x, h1, h2, h3⟩ := h
  obtain ⟨R, f, u, h4, rfl, rfl, -⟩ := add_ev TN h1 h2
  have h5 : amt W a = addOf (place W t i) f := by unfold amt; rw [h1]
  obtain ⟨i', n, rc, e1, hr, -⟩ := own_pos h1
  cases e1
  exact ⟨t, i, R, f, u, h2, (List.getElem?_eq_some_iff.1 hr).1, past_of h1, h5 ▸ h4, h3, by rw [h5, h1, h3]⟩

/-- A wait for the word, or an add to it. -/
def Hears (W : World k d C) (b : Nat) (e : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (op : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨rowsW k b, op⟩) ∧ op.reads = true ∧ op.scope? = some .gpu

theorem hears_strong {b : Nat} {a e : W.E} (h : Hears W b a) (h' : Hears W b e) : W.H.MorallyStrong a e := by
  obtain ⟨t, i, j, op, h1, -, h2⟩ := h
  obtain ⟨t', i', j', op', h1', -, h2'⟩ := h'
  refine .of_acc h1 h1' (.inr ⟨?_, ?_⟩) (by rintro v rfl; cases h2) (by rintro v rfl; cases h2')
  · simp [ScopeIncludes, scope?, acc?, h1, h2]
  · simp [ScopeIncludes, scope?, acc?, h1', h2']

theorem adds_hears (TN : Lanes W N) {b : Nat} {a : W.E} (h : Adds W b a) : Hears W b a := by
  obtain ⟨t, i, R, f, u, -, -, -, -, -, h1⟩ := adds_ev TN h
  exact ⟨t, i, 0, _, h1, rfl, rfl⟩

theorem hops_before {a e : W.E} (h : Relation.TransGen W.H.Hop a e) : W.H.Before a e := by
  induction h with
  | single h => exact .single (.inr (.inr h.1.1))
  | tail _ h ih => exact ih.tail (.inr (.inr h.1.1))

/-- **A read of a block's word is the sum of adds that it has heard**, if all clearings are behind it. -/
theorem count (TN : Lanes W N) {b : Nat} (hb : b ≤ 87) {q : W.E} (hq : Hears W b q)
    (far : ∀ {e : W.E}, (e = q ∨ Adds W b e ∧ Relation.TransGen W.H.Hop e q) → ∀ {z : W.E} {t : Thread k} {i j : Nat} {fp : List Loc} {sm : Strength Wr} {m : Nat}, W.H.ev z = .own t (t, i) j (.acc ⟨fp, .write sm m⟩) → Aft W t i → W.H.Cause e z) :
    ∀ e, (e = q ∨ Adds W b e ∧ Relation.TransGen W.H.Hop e q) → ∃ (S : Finset W.E) (n : Nat), W.H.rv e = .num n ∧ (∀ a ∈ S, Adds W b a ∧ Relation.TransGen W.H.Hop a e) ∧ n % 2 ^ 32 = (∑ a ∈ S, amt W a) % 2 ^ 32 := by
  classical
  intro e
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun e => (e = q ∨ Adds W b e ∧ Relation.TransGen W.H.Hop e q) → ∃ (S : Finset W.E) (n : Nat), W.H.rv e = .num n ∧ (∀ a ∈ S, Adds W b a ∧ Relation.TransGen W.H.Hop a e) ∧ n % 2 ^ 32 = (∑ a ∈ S, amt W a) % 2 ^ 32) (fun e ih hc => ?_) e
  have he : Hears W b e := hc.elim (fun h => h ▸ hq) fun h => adds_hears TN h.1
  obtain ⟨t, i, j, op, hev, hrd, -⟩ := id he
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hR : W.H.Reads e := by unfold Exec.Reads; simp [Exec.acc?, hev]; cases op <;> simp [Op.reads, Op.mapR] at hrd ⊢ <;> exact hrd
  have hfp : W.H.fp e = rowsW k b := by simp only [Exec.fp, hev, Ev.fp]
  have hin : ∀ l, W.H.In e l ↔ l ∈ rowsW k b := fun l => by unfold Exec.In; rw [hfp]
  obtain ⟨n, hn⟩ := head_read W hR fun l hl => by
    obtain ⟨j, h1, h2⟩ := mem_gl' W (o := 0) hb ((hin l).1 hl)
    exact ⟨_, by omega, h2⟩
  -- who wrote it
  have src : ∀ {w l}, W.H.rf w l e → W.H.IsInit w ∨ Adds W b w := fun {w l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hi : W.H.IsInit w
    · exact .inl hi
    right
    obtain ⟨j2, h1, h2⟩ := mem_gl' W (o := 0) hb ((hin l).1 hl')
    obtain ⟨t', i', j', x, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hl hi hw h2 (by omega)
    · obtain ⟨st, k1, k2⟩ := g5
      obtain ⟨sm, k3⟩ := zero_write W g2 g3 g6.1 k1 k2
      rcases x with ⟨fp, op'⟩
      simp only at k3; subst k3
      exact (W.ha.not_cause_rf hrf (far hc g1 g6.2)).elim
    · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 37632 ∨ 37984 ≤ x.2.1 ∨ x.1 = 573 ∨ x.1 = 845) y g6
      have hpc : W.pc t' i' = 573 ∨ W.pc t' i' = 845 := by omega
      refine ⟨t', i', j', x, g1, hpc, ?_⟩
      obtain ⟨R, f, u, A, -, rfl, -⟩ := add_ev TN g1 hpc
      have hlow := A.seat.low TN.each (sum_blk TN.small)
      have hl2 : l ∈ rowsW k (place W t' i' / 240) := by simp only [Exec.In, Exec.fp, g1] at hl; exact hl
      obtain ⟨j3, h3, h4⟩ := mem_gl' W (o := 0) (by omega) hl2
      have := KLaunch.allocLoc_inj h2 h4; omega
    · omega
  rcases one_source W.ha hR (fun {w l} hrf => (src hrf).imp_right fun h => ⟨.inl (hears_strong he (adds_hears TN h)), fun l' hl' => by
      obtain ⟨_, _, _, _, u, -, -, -, -, -, h1⟩ := adds_ev TN h
      simp only [Exec.In, Exec.fp, h1]; exact (hin l').1 hl'⟩) with h0 | ⟨w, hwi, hw⟩
  · -- the host's zeros
    refine ⟨∅, n, hn, fun a h => by simp at h, ?_⟩
    have z : ∀ i < 4, n / 256 ^ i % 256 = 0 := fun i hi => by
      obtain ⟨e0, l, hrf, hal, h1 | ⟨t', j2, j', x, rc, g1, -⟩⟩ := byte_from W (v := bufA k + 37632 + 4 * b) (w := 4) hfp hR hn (by omega) (by omega) hi
      · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (37632 + 4 * b + i) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
          rw [show inBuffer k (37632 + 4 * b + i) + 0 = bufA k + 37632 + 4 * b + i by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
        rw [h1.2 _ hz]; simp
      · exact absurd (h0 _ _ hrf) (not_init_own g1)
    exact zero_word (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))
  · -- one add
    obtain ⟨l0, hl0⟩ : ∃ l, l ∈ rowsW k b := by
      obtain ⟨-, h2⟩ := gl_at W (v := bufA k + 37632 + 4 * b) (w := 4) (by omega) (by omega)
      obtain ⟨l, h3, -⟩ := h2 0 (by decide); exact ⟨l, List.mem_of_getElem? h3⟩
    have hrf := hw l0 ((hin l0).2 hl0)
    have hA := (src hrf).resolve_left hwi
    have hop : W.H.Hop w e := ⟨⟨⟨_, hrf⟩, hw⟩, hears_strong (adds_hears TN hA) he⟩
    have hwq : Relation.TransGen W.H.Hop w q := by
      rcases hc with rfl | ⟨-, h⟩
      · exact .single hop
      · exact .head hop h
    obtain ⟨S, m, h1, h2, h3⟩ := ih w (hops_before (.single hop)) hwi (.inr ⟨hA, hwq⟩)
    obtain ⟨t', i', R, f, u, -, -, -, -, -, h4⟩ := adds_ev TN hA
    have hu : u = .num m := by simpa [Exec.rv, Exec.acc?, h4, Op.rv?, Op.mapR] using h1
    have hwv : W.H.wv w = .num ((m % 2 ^ 32 + amt W w) % 2 ^ 32) := by
      rw [hu] at h4
      simp only [Exec.wv, h4, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add]; simp
    have hrv : W.H.rv e = W.H.wv w := W.ha.rv_eq hR hw (by rw [hfp]; simp only [Exec.fp, h4, Ev.fp]) (.inr ⟨_, 8, hwv, fun l hl => ?_, ?_⟩)
    · rw [hn, hwv] at hrv
      have hns : w ∉ S := fun h => W.ha.time.1 w (hops_before (h2 w h).2)
      refine ⟨insert w S, n, hn, fun a ha => ?_, ?_⟩
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact ⟨hA, .single hop⟩
        · exact ⟨(h2 a ha).1, .tail (h2 a ha).2 hop⟩
      · rw [Finset.sum_insert hns, Val.num.inj hrv]; omega
    · rw [hfp] at hl
      obtain ⟨j, -, h5⟩ := mem_gl' W (o := 0) hb hl
      obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
      obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
      rw [hsp]; rfl
    · rw [hfp, (gl_at W (v := bufA k + 37632 + 4 * b) (w := 4) (by omega) (by omega)).1]; exact Nat.mod_lt _ (by decide)

/-- What an add is, by its row's place in its block of `r` rows. -/
def share (r x : Nat) : Nat := if x + 1 = r then 240 - x else 1
theorem _root_.Lachesis.MegaMoe.share_sum {r : Nat} (h0 : 0 < r) (h : r ≤ 240) : ∑ x ∈ Finset.range r, share r x = 240 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => 1) fun x hx => by rw [Finset.mem_range] at hx; unfold share; rw [ite_eq_right (by omega)]]
  simp [share]; omega

/-- Block `b` is one of an expert's, of `r` rows. -/
def BlockOf (N : Nat → Nat) (b r : Nat) : Prop := ∃ e ≤ 15, ∃ q < blk (N e), b = sumTo N e + q ∧ r = min (N e - q * per (N e)) (per (N e))

/-- **A row's place in its block, and whether it is the last.** -/
theorem _root_.Lachesis.MegaMoe.Seat.row (hN : ∀ e < 16, N e ≤ 17280) {P p f r : Nat} (h : Seat N P p f) (hb : BlockOf N (p / 240) r) : p % 240 < r ∧ r ≤ 240 ∧ addOf p f = share r (p % 240) := by
  obtain ⟨e, h15, h1, h2, h3, h4⟩ := h
  obtain ⟨e', h15', q, h5, h6, h7⟩ := hb
  have hNe := hN e (by omega); have hNe' := hN e' (by omega)
  have a1 := cum_succ N h15
  have a2 := sumTo_succ N h15; have a2' := sumTo_succ N h15'
  have a3 := quo_blk (n := N e) (x := P - cum N e) (by omega) hNe
  obtain ⟨g1, g2, -⟩ := per_facts (n := N e) (by omega) hNe
  have a4 := Nat.mod_lt (P - cum N e) (show 0 < per (N e) by omega)
  have a5 := Nat.div_add_mod (P - cum N e) (per (N e))
  obtain ⟨b1, b2⟩ := div240 (q := sumTo N e + (P - cum N e) / per (N e)) (a4.trans_le g2)
  rw [← h3] at b1 b2
  rw [b1] at h6
  have he : e = e' := sum_one (N := N) (b := sumTo N e + (P - cum N e) / per (N e)) (Nat.le_add_right _ _) (by rw [a2]; exact Nat.add_lt_add_left a3 _) (by rw [h6]; exact Nat.le_add_right _ _) (by rw [h6, a2']; exact Nat.add_lt_add_left h5 _)
  subst he
  have hq : (P - cum N e) / per (N e) = q := Nat.add_left_cancel h6
  rw [hq, Nat.mul_comm] at a5
  have hx : P - cum N e < N e := by omega
  have h2' : P + 1 = cum N (e + 1) ↔ P - cum N e + 1 = N e := by omega
  unfold addOf share
  rw [b2, h4]
  generalize P - cum N e = z at *
  generalize z % per (N e) = x at *
  generalize q * per (N e) = m at *
  refine ⟨by omega, by omega, ?_⟩
  by_cases hc : P + 1 = cum N (e + 1) ∨ x + 1 = per (N e)
  · rw [ite_eq_left hc, ite_eq_left rfl, ite_eq_left (by rw [h2'] at hc; omega)]
  · rw [ite_eq_right hc, ite_eq_right (by decide), ite_eq_right (by rw [h2'] at hc; omega)]

/-- The place of an add's row in its block. -/
def spot (W : World k d C) (a : W.E) : Nat := match W.H.ev a with | .own t r _ _ => place W t r.2 % 240 | _ => 0

/-- One add for a row. -/
theorem spot_inj (TN : Lanes W N) {b : Nat} {a a' : W.E} (h : Adds W b a) (h' : Adds W b a') (hs : spot W a = spot W a') : a = a' := by
  obtain ⟨t, i, j, x, h1, h2, h3⟩ := h
  obtain ⟨t', i', j', x', h1', h2', h3'⟩ := h'
  obtain ⟨-, -, -, -, rfl, -, rc, y, h4, h5⟩ := add_ev TN h1 h2
  obtain ⟨-, -, -, -, rfl, -, -⟩ := add_ev TN h1' h2'
  have e1 : spot W a = place W t i % 240 := by unfold spot; rw [h1]
  have e2 : spot W a' = place W t' i' % 240 := by unfold spot; rw [h1']
  have hi := (List.getElem?_eq_some_iff.1 h4).1
  have hi' : i' < (W.runs t').length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos h1'; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨rfl, rfl⟩ := place_once' TN hi hi' (past_of h1) (past_of h1') h2 h2' (by omega)
  exact own_one h4 h5 h1 h1'

/-- **A read that finds 240 has heard an add for each row of the block.** -/
theorem all_heard (TN : Lanes W N) {b r : Nat} (hb : b ≤ 87) (hB : BlockOf N b r) (h0 : 0 < r) {q : W.E} (hq : Hears W b q)
    (far : ∀ {e : W.E}, (e = q ∨ Adds W b e ∧ Relation.TransGen W.H.Hop e q) → ∀ {z : W.E} {t : Thread k} {i j : Nat} {fp : List Loc} {sm : Strength Wr} {m : Nat}, W.H.ev z = .own t (t, i) j (.acc ⟨fp, .write sm m⟩) → Aft W t i → W.H.Cause e z)
    {n : Nat} (hn : W.H.rv q = .num n) (h240 : n % 2 ^ 32 = 240) {x : Nat} (hx : x < r) : ∃ a, Adds W b a ∧ Relation.TransGen W.H.Hop a q ∧ spot W a = x := by
  classical
  obtain ⟨S, n', h1, h2, h3⟩ := count TN hb hq far q (.inl rfl)
  obtain rfl : n = n' := Val.num.inj (hn.symm.trans h1)
  by_contra hc
  have h4 : ∀ a ∈ S, spot W a < r ∧ r ≤ 240 ∧ amt W a = share r (spot W a) := fun a ha => by
    obtain ⟨t, i, R, f, u, -, -, -, A, g1, g2⟩ := adds_ev TN (h2 a ha).1
    have e1 : spot W a = place W t i % 240 := by unfold spot; rw [g2]
    rw [e1, A.add]
    exact A.seat.row TN.each (g1 ▸ hB)
  have h5 : ∑ a ∈ S, amt W a = ∑ y ∈ S.image (spot W), share r y := by
    rw [Finset.sum_image fun a ha a' ha' h => spot_inj TN (h2 a ha).1 (h2 a' ha').1 h]
    exact Finset.sum_congr rfl fun a ha => (h4 a ha).2.2
  have h6 : r ≤ 240 := by
    by_contra h
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => h (h4 a ha).2.1
    rw [this] at h3; simp at h3; omega
  have h7 : S.image (spot W) ⊆ (Finset.range r).erase x := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨fun h => hc ⟨a, (h2 a ha).1, (h2 a ha).2, h⟩, Finset.mem_range.2 (h4 a ha).1⟩
  have h8 := Finset.sum_le_sum_of_subset (f := share r) h7
  have h9 := Finset.add_sum_erase (Finset.range r) (share r) (Finset.mem_range.2 hx)
  rw [share_sum h0 h6] at h9
  have h10 : 0 < share r x := by unfold share; split <;> omega
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.all_heard
