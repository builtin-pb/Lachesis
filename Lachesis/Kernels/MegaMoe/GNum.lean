import Kernels.MegaMoe.GWho

/-! # What stands at the head of the buffer is a number -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- All that a storing line touches lies at its operand. -/
theorem store_fp (h : Setup k d C) {t : Thread k} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hw : gwr i = true) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) :
    ∃ y v, gtaps i = [y] ∧ s.val (env k d t) y.1 = some v ∧ (∀ l ∈ b.fp, ∃ j < y.2, k.allocLoc 1 (v + j) = some l) := by
  have none_ : r = ⟨[], []⟩ → False := fun hr => by rw [hr] at hst; cases hst
  unfold Valid at hv
  rw [N.fetch, hl] at hv
  obtain ⟨told, pick, hv⟩ := hv
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨gb, -, hv⟩ := hv
  cases gb with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv; exact (none_ hv.1.symm).elim
  | true =>
  simp only [↓reduceIte] at hv
  cases i with
  | st sem sp n a xs =>
    cases sp with
    | generic | cluster => cases hw
    | sp z =>
    cases z <;> first | (cases hw; done) | skip
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine ⟨_, v, rfl, hv1, fun l' hl' => ?_⟩
    obtain ⟨j, h3, h4⟩ := mem_elems h1 (List.of_mem_zip h5).1 hl'
    exact ⟨j, h3, (locGl h).1 h4⟩
  | atom sem sp n o0 x a xs =>
    cases sp with
    | generic | cluster => cases hw
    | sp z =>
    cases z <;> first | (cases hw; done) | skip
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    refine ⟨_, v, rfl, hv1, fun l' hl' => ?_⟩
    obtain ⟨j, h3, h4⟩ := mem_bytes h1 hl'
    exact ⟨j, h3, (locGl h).1 h4⟩
  | red sem sp n m o0 a xs =>
    cases sp with
    | generic | cluster => cases hw
    | sp z =>
    cases z <;> first | (cases hw; done) | skip
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine ⟨_, v, rfl, hv1, fun l' hl' => ?_⟩
    obtain ⟨j, h3, h4⟩ := mem_elems h1 (List.fst_mem_of_mem_zipIdx h5) hl'
    exact ⟨j, h3, (locGl h).1 h4⟩
  | _ => cases hw

/-- A place at the head of the buffer. -/
def Head (k : KLaunch) (l : Loc) : Prop := ∃ o < 192314112, k.allocLoc 1 (bufA k + o) = some l
theorem init_num (W : World k d C) {w : W.E} {l : Loc} (hw : W.H.IsInit w) (hl : W.H.In w l) (h : Head k l) : (W.H.wv w).obj = false := by
  obtain ⟨o, -, ho⟩ := h
  obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte ho
  obtain ⟨l', v, hz⟩ := hw
  obtain rfl : l' = .heap _ _ := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl
  simp only [Exec.wv, hz, W.he.initial_value hz, Exec.acc?]
  exact KLaunch.init_byte_obj k d (l := .heap _ _) (p := none) (by simp [Loc.ByteAt])

/-- Bytes on their size that reach the head lie in it. -/
theorem head_all {B v n j o : Nat} (hB : 16 ∣ B) (hn : n ∣ 16) (hv : v % n = 0) (hj : j < n) (h : v + j = B + o) (ho : o < 192314112) : B ≤ v ∧ v + n ≤ B + 192314112 := by
  obtain ⟨c, hc⟩ := hB
  obtain ⟨m, hm⟩ := hn
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hv
  have e : B = n * (m * c) := by rw [hc, hm]; ring
  have e2 : B + 192314112 = n * (m * c + m * 12019632) := by rw [e, show 192314112 = 16 * 12019632 by rfl, hm]; ring
  have h0 : 0 < n := by omega
  constructor
  · rw [e]; refine Nat.mul_le_mul_left n ?_
    by_contra hc'
    have : n * (q + 1) ≤ n * (m * c) := Nat.mul_le_mul_left n (by omega)
    rw [Nat.mul_add] at this; omega
  · rw [e2, show n * q + n = n * (q + 1) by ring]; refine Nat.mul_le_mul_left n ?_
    by_contra hc'
    have : n * (m * c + m * 12019632) ≤ n * q := Nat.mul_le_mul_left n (by omega)
    omega

namespace World
/-- **What is written at the head of the buffer is a number.** -/
theorem head_num (W : World k d C) : ∀ e : W.E, ¬W.H.IsInit e → W.H.Writes e → (∃ l, W.H.In e l ∧ Head k l) → ∃ n, W.H.wv e = .num n := by
  intro e
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun e => ¬W.H.IsInit e → W.H.Writes e → (∃ l, W.H.In e l ∧ Head k l) → ∃ n, W.H.wv e = .num n) (fun e ih hi hw ⟨l, hl, o, ho, hal⟩ => ?_) e
  obtain ⟨t, i, j, b, rc, hev, hr, hv, hp, ⟨st, hst, hb⟩, hpl, hg, y, hy, v, j', g1, g2, g3, g4⟩ := head_write hl hi hw hal ho
  have hbw : b.op.writes = true := by
    cases b with | mk fp op => simp only [Exec.Writes, Exec.acc?, hev] at hw; cases op <;> simp [Op.writes, Op.mapR] at hw ⊢
  rcases hpl with h | ⟨sm, n, h⟩ | ⟨sm, a, xs, w, bk, v0, h⟩
  · rw [hbw] at h; cases h
  · exact ⟨n, by rcases b with ⟨fp, op⟩; simp only at h; subst h; simp [Exec.wv, hev, Exec.acc?, Op.mapR]⟩
  · rcases b with ⟨fp, op⟩; simp only at h; subst h
    have hrd : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, hev, Op.reads, Op.mapR]
    obtain ⟨y', v', e1, e2, e3⟩ := store_fp W.set (W.nx hr) hv (g := (line (W.pc t i)).1) (i := (line (W.pc t i)).2) rfl hg hst hb
    rw [e1, List.mem_singleton] at hy; subst hy
    obtain rfl : v' = v := Option.some.inj (e2.symm.trans g1)
    have hsz : y.2 ∣ 16 := by
      have := List.all_eq_true.1 g_forms _ (List.mem_range.2 (W.nx hr).lt)
      change ((gtaps (line (W.pc t i)).2).isEmpty || _ && (gtaps (line (W.pc t i)).2).all _) = true at this
      rw [e1] at this
      simp only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at this
      rcases this.2 with h | h | h | h | h <;> rw [h] <;> decide
    have hin := head_all (buf_room W).2.2 hsz g3 g2 g4 ho
    obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf e hrd).number fun w l' hrf => by
      obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
      have hfp : l' ∈ fp := by simp only [Exec.In, Exec.fp, hev] at hl2; exact hl2
      obtain ⟨j2, h3, h4⟩ := e3 l' hfp
      have hhead : Head k l' := ⟨v' + j2 - bufA k, by omega, by rw [show bufA k + (v' + j2 - bufA k) = v' + j2 by omega]; exact h4⟩
      by_cases hiw : W.H.IsInit w
      · exact init_num W hiw hl1 hhead
      · obtain ⟨n, hn⟩ := ih w (.single (.inr (.inr ⟨_, hrf⟩))) hiw hiw hw' ⟨l', hl1, hhead⟩
        rw [hn]; rfl
    have hv0 : v0 = .num n := by simpa [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR] using hn
    subst hv0
    exact ⟨_, by simp only [Exec.wv, hev, Exec.acc?, Op.mapR, Upd.eval]; rfl⟩

/-- **What is read there is a number.** -/
theorem head_read (W : World k d C) {e : W.E} (hr : W.H.Reads e) (h : ∀ l, W.H.In e l → Head k l) : ∃ n, W.H.rv e = .num n :=
  (W.ha.wf.rv_wf e hr).number fun w l' hrf => by
    obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hiw : W.H.IsInit w
    · exact init_num W hiw hl1 (h l' hl2)
    · obtain ⟨n, hn⟩ := head_num W w hiw hw' ⟨l', hl1, h l' hl2⟩
      rw [hn]; rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.head_read
