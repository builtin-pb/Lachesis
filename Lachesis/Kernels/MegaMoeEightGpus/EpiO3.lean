import Kernels.MegaMoeEightGpus.EpiO2

/-! # A use of one of the epilogue's bytes, and when the copies out of them are done -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- A meeting's accesses elsewhere than at its word come after the wait. -/
theorem meet_stage {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) {j n : Nat} {b : Access Loc Empty .thread}
    (hb : (r.own[j]?).bind (·[n]?) = some (.acc b)) (hf : b.fp ≠ [e.meet (i.maskAt e s) s.meets]) : 2 ≤ j := by
  by_contra hj
  have hj : j = 0 ∨ j = 1 := by omega
  rcases meet_two h with ⟨l2, -, h1⟩ | h1 <;> rw [h1] at hb <;> rcases hj with rfl | rfl <;> rcases n with _ | _ | n <;>
    simp [syncEvs, meetEv] at hb <;> exact hf (by rw [← hb])

/-- The barriers of all eight warps that a thread has passed: its task. -/
abbrev tk (W : World k C) (t : Thread k) (i : Nat) : Nat := cntL (barLs 2) (W.st t) i

/-- **Event `e` uses byte `o` of block `c`** at record `i` of thread `t`: a line of kind `kd`, `a` of its half's barriers into its task. -/
structure Use (W : World k C) (c o : Nat) (e : W.E) (t : Thread k) (i p kd r : Nat) (a : Int) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  cta : t.1.val = c
  mem : (p, kd, r) ∈ useL
  pc : W.pc t i = p
  warp : 8 ≤ wp t ∧ wp t < 16
  seg : tab segT p = some a
  on : W.H.In e (sm k c o)
  half : halfOf (two kd) o = (wp t - 8) / 4
  /-- The thread's own access. -/
  own : kd < 7 → Stg W t i (stg kd) (num kd) (wid kd) (plc kd r (wp t) (ln t)) (puts kd) ∧ ∃ n < num kd, plc kd r (wp t) (ln t) n ≤ o ∧ o < plc kd r (wp t) (ln t) n + wid kd ∧ ∃ y, W.H.ev e = .own t (t, i) (stg kd) (.acc ⟨piece k t.1 (plc kd r (wp t) (ln t) n) (wid kd), y⟩) ∧ Does (puts kd) y
  /-- A copy's read of its source. -/
  cp : kd = 7 → (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r ≤ o ∧ o < 30720 + 4096 * ((wp t - 8) / 4) + 2048 * r + 2048) ∧ ∃ (i0 : W.E) (ls : List Loc) (v : Val), W.H.ev i0 = .own t (t, i) 0 (.issue .bulkGroup) ∧ W.H.ev e = .unit i0 ⟨ls, .read .weak (.feed .src) v⟩ ∧ ∀ l ∈ ls, ∃ o', l = sm k t.1 o'

theorem seg_of {p kd r : Nat} (hx : (p, kd, r) ∈ useL) : ∃ a : Int, tab segT p = some a ∧ 0 ≤ a ∧ (if two kd then within path2 p = true else within path1 p = true) ∧ a % 2 = (if [1, 2, 4, 5].any (Nat.beq kd) then 1 else 0) ∧ p ∉ wgLs ∧ p ∉ barLs 2 ∧ (puts kd = false → 0 < a) ∧
    (kd = 7 → r = (a.toNat / 2 + 1) % 2 ∧ (a = 2 ∨ a = 4 ∨ a = 6)) ∧ (kd = 5 → r / 4 = a.toNat / 2 % 2) ∧ kd < 8 ∧ r < lns kd := by
  have h := List.all_eq_true.1 uses_seg _ hx
  have h2 := List.all_eq_true.1 uses_num _ hx
  dsimp only at h h2
  rw [Bool.and_eq_true, blt_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h2
  split at h
  swap
  · cases h
  rename_i a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨a, ha, h3, ?_, h5, ?_, ?_, ?_, ?_, ?_, h2.2, h2.1⟩
  · have hk := h2.2
    have hc : ∀ kd < 8, (Nat.ble kd 3 || Nat.beq kd 5 || Nat.beq kd 7) = !two kd := by decide
    rw [if_congr (by rw [← Bool.or_eq_true, ← Bool.or_eq_true, hc _ hk]) rfl rfl] at h4
    cases h11 : two kd <;> rw [h11] at h4 <;> simpa using h4
  · intro h; rw [inB_iff.2 h] at h6; cases h6
  · intro h; rw [inB_iff.2 h] at h7; cases h7
  · intro h; rcases h8 with h8 | h8
    · rw [h] at h8; cases h8
    · exact h8
  · intro h; subst h; rcases h9 with h9 | h9
    · cases h9
    · exact h9
  · intro h; subst h; rcases h10 with h10 | h10
    · cases h10
    · exact h10

/-- **Every event on these bytes from before the last barrier but one is such a use.** -/
theorem use_of (TN : ToldAll W) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (ho : Ours o) (hold : (∀ t i, W.Of e t i → cnt (W.st t) 5803 i = 0) ∨ 47104 ≤ o) :
    ∃ t i p kd r a, Use W c o e t i p kd r a := by
  obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j, y, he0, hroot⟩, hln⟩ := touched TN hl hi hm ho
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  have T := W.way t
  have hin : inUse (W.pc t i) = true := by
    rcases hln with h | ⟨h, h'⟩
    · exact h
    · exfalso
      rcases hold with hold | hold
      · have h1 := T.dom late_dom hil.le h (by obtain ⟨⟨a, b⟩, h3, h4⟩ := List.any_eq_true.1 h; cases List.mem_singleton.1 h3; simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h4; change W.pc t i < 6503; omega)
        have h2 := hold t i ⟨e0, j, y, he0, hroot.imp Eq.symm id⟩
        omega
      · omega
  obtain ⟨⟨p, kd, r⟩, hx, h1⟩ := List.any_eq_true.1 hin
  have hpc : W.pc t i = p := (Nat.eq_of_beq_eq_true h1).symm
  obtain ⟨a, ha, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := seg_of hx
  obtain ⟨hw, hco, h24⟩ := comes_at hil hp hx hpc
  refine ⟨t, i, p, kd, r, a, ?_⟩
  by_cases hk7 : kd = 7
  · subst hk7
    obtain ⟨ls, ld, v, rfl, g1, -⟩ := cp_rec hr hp hv hx hpc
    -- the copy's read, for its write is in the device's memory
    have hread : ∃ (i0 : W.E), W.H.ev i0 = .own t (t, i) 0 (.issue .bulkGroup) ∧ W.H.ev e = .unit i0 ⟨ls, .read .weak (.feed .src) v⟩ := by
      rcases hroot with rfl | hu
      · exfalso
        obtain ⟨i', n, rc', c1, c2, c3⟩ := own_pos he0
        cases c1
        obtain rfl := Option.some.inj (hr.symm.trans c2)
        obtain ⟨st, c4, c5⟩ := Option.bind_eq_some_iff.1 c3
        cases j with
        | zero =>
          cases c4
          cases n with
          | zero => cases c5; have := (W.in_own he0).1 hl; simp [Ev.fp] at this
          | succ n => simp at c5
        | succ j => simp at c4
      · obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
          unfold Exec.issueOf at hu; split at hu
          · rename_i b hb; cases hu; exact ⟨b, hb⟩
          · cases hu
        obtain ⟨t', n, u, j', rc', b0, x, c1, c2, c3, c4, c5, -, -, -, c6, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
        have c7 := c3
        rw [he0] at c7; cases c7
        obtain rfl := Option.some.inj (hr.symm.trans c1)
        obtain ⟨un, c8, c9⟩ := Option.bind_eq_some_iff.1 c2
        cases u with
        | succ u => simp at c8
        | zero =>
          cases c8; cases c4
          match j', c9 with
          | 0, c9 =>
            cases c9
            refine ⟨e0, c3, ?_⟩
            rw [hb]
            have := (c6 _ _ _).1 rfl
            obtain ⟨fp, op⟩ := b
            dsimp only at this c5
            rw [this, c5]
          | 1, c9 =>
            exfalso
            cases c9
            have hl2 : sm k c o ∈ ld := by
              have hl := (W.in_unit hb).1 hl
              rw [show b.fp = ld from c5] at hl; exact hl
            obtain ⟨ls', ld', v', e1, -, _, cs, ps, -, -, -, c10⟩ := cp_rec hr hp hv hx hpc
            have e2 : ld = ld' := by
              simp only [StepOut.mk.injEq, List.cons.injEq, Access.mk.injEq, and_true, true_and] at e1
              exact e1.2
            rw [← e2] at c10
            obtain ⟨a', -, c11⟩ := mapM_mem c10 _ hl2
            exact W.set.global_ne t c11
          | j' + 2, c9 => simp at c9
    obtain ⟨i0, g2, g3⟩ := hread
    have hl2 : sm k c o ∈ ls := (W.in_unit g3).1 hl
    obtain ⟨o', g4, g5, g6⟩ := g1 _ hl2
    obtain ⟨rfl, rfl⟩ := sm_inj g4
    have hr2 : r < 2 := h11
    refine ⟨hil, hp, rfl, hx, hpc, hw, ha, hl, ?_, fun h => absurd h (by decide), fun _ => ⟨⟨g5, g6⟩, i0, ls, v, g2, g3, fun l hl => by obtain ⟨o', h, -⟩ := g1 l hl; exact ⟨o', h⟩⟩⟩
    change halfOf false o = _
    unfold halfOf
    rw [Bool.cond_false, show Nat.blt o 38912 = true by rw [blt_dec, decide_eq_true_eq]; omega, Bool.cond_true]
    omega
  · have h5e : kd = 5 ∨ kd = 6 → ∃ (e : W.E) (j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ 2 ≤ j ∧ y ≠ .fail := fun hk => by
      -- the event itself is behind the meeting
      have hstm : ∃ n a xs, line (W.pc t i) = (none, .stmatrix n true a xs) := by
        have h := List.all_eq_true.1 ops_ok _ hx
        unfold opOk at h
        rw [Bool.and_eq_true] at h
        rw [hpc]
        obtain ⟨-, h⟩ := h
        dsimp only at h
        split at h <;> rename_i hkd hl <;> first | (exact ⟨_, _, _, hl⟩) | (exfalso; omega) | cases h
      obtain ⟨n, a', xs, hl'⟩ := hstm
      obtain ⟨v, ws, told, pick, rest, so, -, d1, d2⟩ := (W.nx hr).rec_stm hl' hv
      rcases hroot with rfl | hu
      · refine ⟨e0, j, y, he0, ?_⟩
        obtain ⟨i', n', rc', c1, c2, c3⟩ := own_pos he0
        cases c1
        obtain rfl := Option.some.inj (hr.symm.trans c2)
        replace hl := (W.in_own he0).1 hl
        cases y with
        | acc b => exact ⟨meet_stage d1 c3 fun h => ns_far.1 _ _ _ c o (List.mem_singleton.1 (h ▸ (show sm k c o ∈ b.fp from hl))).symm, by simp⟩
        | meet l o' z =>
          exfalso
          have hx : sm k c o = l := List.mem_singleton.1 hl
          obtain ⟨-, a1, -⟩ := meets_at c2 (⟨j, n', c3⟩ : MeetR _ l o' z)
          exact ns_far.1 t _ _ c o (meet_word.trans (a1.symm.trans hx.symm))
        | _ => cases hl
      · exfalso
        obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
          unfold Exec.issueOf at hu; split at hu
          · rename_i b hb; cases hu; exact ⟨b, hb⟩
          · cases hu
        obtain ⟨t', n, u, j', rc', b0, x, c1, c2, c3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
        rw [he0] at c3; cases c3
        obtain rfl := Option.some.inj (hr.symm.trans c1)
        rw [meet_unit d1] at c2; simp at c2
    have G := use_stg hr hp hv hx hpc hk7 h5e
    obtain ⟨g1, n, g2, g3, g4, y', g5, g6⟩ := G.event he0 hroot hl
    obtain ⟨g7, -⟩ := geo (by omega) h11 hw (ln_lt t) hco g2 g3 g4
    exact ⟨hil, hp, g1.symm, hx, hpc, hw, ha, hl, g7, fun _ => ⟨G, n, g2, g3, g4, y', g5, g6⟩, fun h => absurd h hk7⟩
end Lachesis.MegaMoeEightGpus.Epi
