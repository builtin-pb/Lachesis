import Kernels.MegaMoeEightGpus.EpiW2
import Kernels.MegaMoeEightGpus.EpiS
import Kernels.MegaMoeEightGpus.OwnTold
import Kernels.MegaMoeEightGpus.Fine

/-! # Who touches the epilogue's bytes: every line -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

theorem cp_num {A a b o : Nat} (h1 : 1024 + 47104 ≤ A) (h2 : A + 4 ≤ 1024 + 228352) {j : Nat} (hj : j < 4) (h : a % 2 * 2 ^ 24 + 1024 + (A - 1024) + j = b % 2 * 2 ^ 24 + 1024 + o) (h3 : o < 229764) : 47104 ≤ o ∧ o < 228352 := by omega
theorem not_ours {o : Nat} (h : 47104 ≤ o ∧ o < 228352) : ¬Ours o := by unfold Ours; omega

/-- **What the matrix unit reads in shared memory** is not here. -/
theorem unit_mid (TN : ToldAll W) {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) {i0 : Instr Nat} (hl : line (W.pc t i) = (none, i0)) (hk : (match i0 with | .mma .. | .tcCp .. => true | _ => false) = true)
    {un : List (Access Loc Nat .unit)} (hun : un ∈ rc.unit) {b : Access Loc Nat .unit} (hb : b ∈ un) (hw : b.op.writes = false) {c o : Nat} (hm : sm k c o ∈ b.fp) : ¬Ours o := by
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have h := List.all_eq_true.1 units_ok _ (List.mem_range.2 N.lt)
  change unitOk (W.pc t i) = true at h
  unfold unitOk at h
  rw [hl] at h
  cases i0 with
  | mma kd a o1 x aT b0 i' ms sc en =>
    have hh := (TN t i hil hp).height ⟨_, _, _, _, _, _, _, _, _, _, congrArg Prod.snd hl⟩
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h24⟩, hlt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, hreg⟩, h5⟩ := h
    split at h5
    swap
    · cases h5
    rename_i sa' oa sb ob
    simp only [Bool.and_eq_true, Nat.beq_eq] at h5
    obtain ⟨⟨⟨rfl, rfl⟩, h5⟩, h6⟩ := h5
    obtain ⟨ta, a1, a2⟩ := (Option.any_eq_true _ _).1 h1
    obtain ⟨tx, x1, x2⟩ := (Option.any_eq_true _ _).1 h2
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨ti, i1, i2⟩ := (Option.any_eq_true _ _).1 h4
    obtain ⟨ts, s1, s2⟩ := (Option.any_eq_true _ _).1 h5
    obtain ⟨tr, r1, r2⟩ := (Option.any_eq_true _ _).1 h6
    obtain ⟨_, a3, -⟩ := tried hil hp ⟨h24, hlt⟩ a2
    obtain ⟨_, x3, -⟩ := tried hil hp ⟨h24, hlt⟩ x2
    obtain ⟨_, b3, -⟩ := tried hil hp ⟨h24, hlt⟩ b2
    simp only [Bool.or_eq_true, Nat.beq_eq] at a3
    obtain ⟨v, x4, x5⟩ := List.any_eq_true.1 x3
    obtain ⟨w, b4, b5⟩ := List.any_eq_true.1 b3
    rw [Nat.beq_eq] at x5 b5
    rw [Bool.and_eq_true] at i2
    have hinst : isInst (ti.eval (W.ρ t i)) = true := by
      rw [only_eval i2.1]; exact List.all_eq_true.1 i2.2 _ (inst_at hil hreg hh)
    have lit : ∀ {q : Src Nat} {tm : Term} {n : Nat}, rd (bankAt (W.pc t i)) q = some tm → sameT (strip tm) (.lit n) = true → (W.st t i).val (env k t) q = some n := fun h1 h2 => by
      rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
    have va := rd_ok N.win N.lt32 N.on.2 a1
    have vx := rd_ok N.win N.lt32 N.on.2 x1
    have vb := rd_ok N.win N.lt32 N.on.2 b1
    have vi := rd_ok N.win N.lt32 N.on.2 i1
    have mx : rowsMid (tx.eval (W.ρ t i)) 128 = true := x5 ▸ List.all_eq_true.1 rows_mid v (List.mem_append_left _ x4)
    have mb : rowsMid (tb.eval (W.ρ t i)) 128 = true := b5 ▸ List.all_eq_true.1 rows_mid w (List.mem_append_right _ b4)
    obtain ⟨X, ss, rs, ds, y, u, g1, g2, g3, rfl⟩ := N.rec_mma hl hv
    obtain ⟨te, -, hen⟩ := N.reads hl en (by simp [Instr.srcs])
    -- which product it is
    obtain ⟨at', n, code, ia, ib, hn, hX⟩ : ∃ at' n code ia ib, n ≤ 192 ∧ X = mmaX at' (ta.eval (W.ρ t i)) (tx.eval (W.ρ t i)) (tb.eval (W.ρ t i)) n code ia ib (te.eval (W.ρ t i) != 0) := by
      unfold isInst at hinst
      split at hinst
      swap
      · cases hinst
      rename_i q code ia ib hq
      obtain ⟨dt, at', bt, tA, tB, n, m, sat⟩ := q
      simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true'] at hinst
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hia⟩, hib⟩, hn1⟩, hn2⟩, hn3⟩ := hinst
      have e0 : tmemAt (ta.eval (W.ρ t i)) 0 0 = ta.eval (W.ρ t i) := by rcases a3 with h | h <;> rw [h] <;> decide
      have hX : (env k t).mmaOf (W.st t i) .mxf8f6f4 a 0 x none b0 i' [] (some ((sa', 0), (sb, 0))) en = some (mmaX at' (ta.eval (W.ρ t i)) (tx.eval (W.ρ t i)) (tb.eval (W.ρ t i)) n 1 ia ib (te.eval (W.ρ t i) != 0)) := by
        unfold Env.mmaOf
        refine bind_eq vx (bind_eq vi ?_)
        simp only [hq, va, vb, hen, lit s1 s2, lit r1 r2, e0, show tmemAt 392 0 0 = 392 by decide, show tmemAt 384 0 0 = 384 by decide, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil]
        rfl
      exact ⟨at', n, 1, ia, ib, hn2, Option.some.inj (g1.symm.trans hX)⟩
    subst hX
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hun
    obtain ⟨g4, -⟩ := g3 j (List.mem_range.1 hj)
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨⟨fp, op⟩, q⟩, g5, rfl⟩ := List.mem_map.1 hb
      have := mma_mid W.set g2 hn mx mb g4 (List.fst_mem_of_mem_zipIdx g5) hm
      exact not_ours ⟨this.1, this.2.1⟩
    · split at hb
      · cases hb
      · rw [List.mem_singleton.1 hb] at hw; cases hw
  | tcCp sh a o1 q =>
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨-, h24⟩, hlt⟩, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h2
    obtain ⟨_, b3, -⟩ := tried hil hp ⟨h24, hlt⟩ b2
    obtain ⟨v0, b4, b5⟩ := List.any_eq_true.1 b3
    have hmid : cpMid (tb.eval (W.ρ t i)) = true := (Nat.eq_of_beq_eq_true b5) ▸ List.all_eq_true.1 cps_mid v0 b4
    obtain ⟨v, w, dc, ss, -, g1, g2, g3, -, -, g4⟩ := N.rec_cp hl hv
    rw [rd_ok N.win N.lt32 N.on.2 b1] at g1
    cases g1
    unfold cpMid at hmid; rw [g2] at hmid
    obtain ⟨c0, g5, q', -, ls, cs, u, rfl, g6, -⟩ := g4 un hun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    swap
    · cases hw
    obtain ⟨lss, g7, g8⟩ := Option.map_eq_some_iff.1 g6
    have hm : sm k c o ∈ ls := hm
    rw [← g8] at hm
    obtain ⟨l0, g9, g10⟩ := List.mem_flatten.1 hm
    obtain ⟨⟨r1, j1⟩, g11, g12⟩ := mapM_mem g7 _ g9
    have h6 := List.all_eq_true.1 hmid _ g11
    simp only [Bool.and_eq_true] at h6
    have h7 := Nat.le_of_ble_eq_true h6.1
    have h8 := Nat.le_of_ble_eq_true h6.2
    obtain ⟨-, hsd⟩ := side_of W.set g3
    obtain ⟨i2, hi2, hsh⟩ := hsd c0 g5
    dsimp only at g12
    generalize dc.address false 4 r1 j1 = A at g12 h7 h8
    have hs : smBytes = 229764 := rfl
    have g13 := bind_at (f := c0.sh) (g := fun w a => (env k t).bytes w 4 4 a) (x := (env k t).window + A) (hsh A (by omega) (by omega)) (y := some l0) (by rw [Nat.add_zero]; exact g12)
    obtain ⟨j2, g14, g15⟩ := mem_bytes g13 g10
    obtain ⟨c', o', g16, g17, g18, g19, g20⟩ := W.set.both_inv t g15
    obtain ⟨rfl, rfl⟩ := sm_inj g20
    rw [adr_def, adr_def] at g19
    rw [hs] at g18
    exact not_ours (cp_num h7 h8 g14 g19 g18)
  | _ => cases hk
end Lachesis.MegaMoeEightGpus.Epi
