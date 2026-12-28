import Kernels.MegaMoeEightGpus.JobsT0
import Kernels.MegaMoeEightGpus.RingR
import Kernels.MegaMoeEightGpus.RingS
import Kernels.MegaMoeEightGpus.WordM
import Kernels.MegaMoeEightGpus.OwnShut
import Kernels.MegaMoeEightGpus.SlotP
import Kernels.MegaMoeEightGpus.RingS
import Kernels.MegaMoeEightGpus.OwnFoot
import Kernels.MegaMoeEightGpus.OwnRow2
import Kernels.MegaMoeEightGpus.OwnBar
import Kernels.MegaMoeEightGpus.PartsJob

/-! # Who uses the tasks' words and their barriers, and how -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The lines of the ring's waits; and the loads of a task's words. -/
def ringWait : List Nat := [1137, 2639, 2791, 3132, 3243, 1221, 1636, 2099, 2490, 3436]
def taskLd : List Nat := [1223, 1224, 1288, 1638, 1639, 2101, 2108, 2109, 2492, 2499, 3438, 3439, 3446, 3447]
theorem use_split : (∀ p ∈ taskUse, p ∈ ringW ∨ p ∈ ringWait ∨ p ∈ taskLd) ∧ (∀ p ∈ taskUse, p ∈ fillsS ∨ p ∈ taskLd ∨ shutL (clearB 229376 229440) [] p = true) ∧ ∀ p ∈ taskLd, shutL (clearB 229728 229760) [] p = true := by decide +kernel
theorem wait_roles : (ringWait.all fun p => Nat.ble 24 p && Nat.blt p tlen && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || schedWaits.any (Nat.beq p) || Nat.beq p 3243 || (Nat.ble 4 w && !Nat.beq w 7 && Nat.beq (lpOf w r).K p)) = true := by decide +kernel
theorem wait_lane : ∀ p ∈ schedWaits ++ [3243], ∀ w < 16, ∀ r < 2, (roleAt p).testBit (2 * w + r) = true → w = 7 ∧ r = 0 := by decide +kernel
theorem ld_infos : ∀ p ∈ taskLd, ∃ x m a, (p, x, m, a) ∈ infos := by
  intro p hp
  have key : ∀ q ∈ taskLd, ∃ y ∈ infos, y.1 = q := by decide
  obtain ⟨⟨_, x, m, a⟩, h1, rfl⟩ := key p hp
  exact ⟨x, m, a, h1⟩
/-- All lines but these leave the words alone, by the table of all. -/
def UseOk : Prop := ∀ p < tlen, p ∈ taskUse ∨ shutL clearN [] p = true
theorem UseOk.ring (H : UseOk) : ∀ p < tlen, p ∈ ringW ++ ringWait ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 229728 229760 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  rcases H p hp with h | h
  · rcases use_split.1 p h with h | h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ h)
    · exact .inr ⟨_, fun _ _ h => h, use_split.2.2 p h⟩
  · exact .inr ⟨_, fun _ _ h => (clearN_ok h).2, h⟩
theorem UseOk.slot (H : UseOk) : ∀ p < tlen, p ∈ fillsS ++ taskLd ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 229376 229440 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  rcases H p hp with h | h
  · rcases use_split.2.1 p h with h | h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ h)
    · exact .inr ⟨_, fun _ _ h => h, h⟩
  · exact .inr ⟨_, fun _ _ h => (clearN_ok h).1, h⟩

namespace World
/-- A unit that only reads is at none of these words. -/
theorem no_feed (TN : ToldAll W) {e i0 : W.E} {b : Access Loc W.E .unit} (hev : W.H.ev e = .unit i0 b) (hw : b.op.writes = false) {c o : Nat} (hm : sm k c o ∈ b.fp) (ho : 229376 ≤ o) : False := by
  obtain ⟨t, i, y, h1, hi, hp, -, h2 | h2⟩ := feeds TN hev hw hm
  swap
  · omega
  obtain ⟨-, -, -, ls, r, w, u0, h4, h5, h6, -, h7⟩ := out_events TN h2 h1
  have hro : wp t < 4 := by
    by_contra hc
    have h8 := role hi hp (by omega)
    have h9 : ∀ w < 16, ∀ r < 2, 4 ≤ w → (roleAt 757).testBit (2 * w + r) = false := by decide +kernel
    rw [h2, h9 _ (W.wp_lt t) _ (rk_lt t) (by omega)] at h8; cases h8
  rcases h7 hev with rfl | rfl
  · rw [h4] at hev; cases hev
    obtain ⟨o', h8, -, h9⟩ := h6 _ hm
    obtain ⟨-, rfl⟩ := sm_inj h8
    unfold rowAt at h9; omega
  · rw [h5] at hev; cases hev; cases hw
/-- An event in its record: an access of the thread's own, or one of a unit's. -/
theorem rec_of {e e0 : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} {rc : Rec} (h0 : W.H.ev e0 = .own t (t, i) j y) (h : e0 = e ∨ W.H.issueOf e = some e0) (hr : (W.runs t)[i]? = some rc) (hm : W.H.IsMemOp e) :
    (∃ (j n : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ (rc.own[j]?).bind (·[n]?) = some (.acc b)) ∨
    ∃ (u n : Nat) (b0 : Access Loc Nat .unit) (b : Access Loc W.E .unit), W.H.ev e = .unit e0 b ∧ (rc.unit[u]?).bind (·[n]?) = some b0 ∧ b.fp = b0.fp ∧ b.op.writes = b0.op.writes := by
  rcases h with rfl | h
  · left
    obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos h0
    cases h1
    obtain rfl := Option.some.inj (hr.symm.trans h2)
    cases y with
    | acc b => exact ⟨j, n, b, h0, h3⟩
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h0] at hm
  · right
    obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
      unfold Exec.issueOf at h; split at h
      · rename_i b hb; cases h; exact ⟨b, hb⟩
      · cases h
    obtain ⟨t', n', u', j', rc', b0, x', h18, h19, h20, -, h21, -, -, h22, -⟩ := unit_pos hb (.inr ⟨t, _, _, _, h0⟩)
    rw [h0] at h20
    cases h20
    obtain rfl := Option.some.inj (hr.symm.trans h18)
    exact ⟨u', j', b0, b, hb, h19, h21, h22⟩

/-- A query of a barrier of the tasks, or a wait there, by a thread of the block. -/
def Queries (W : World k C) (w : TW) (e : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (sem : Strength Rd) (u : Use .thread) (v : Val) (b : Bool), W.H.ev e = .own t (t, i) j (.acc ⟨mb k w.c w.off, .read sem u v⟩) ∧ (u = .test (.parity b) ∨ u = .wait (.parity b) ∧ ∃ o' sc, sem = .strong o' sc) ∧ t.1.val = w.c ∧ (taskP W).Active w ∧ (w.fill = false → w.c % 2 = 0)

/-- What sets such a barrier up. -/
def Starts (W : World k C) (w : TW) (e : W.E) : Prop := ∃ (p n0 n1 : Nat) (u : Thread k) (iz : Nat) (n : MbCount), (p, w.off, n0, n1) ∈ inits ∧ u.1.val = w.c ∧ W.pc u iz = p ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev e = .own u (u, iz) 0 (.acc ⟨mb k w.c w.off, .fresh n⟩)

/-- What the ring's writing lines record. -/
theorem ringW_rec {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hp : W.Past t i) (hpc : W.pc t i ∈ ringW) :
    (∃ p o n0 n1 n, (p, o, n0, n1) ∈ inits ∧ W.pc t i = p ∧ o % 8 = 0 ∧ rc = ⟨[[.acc ⟨mb k t.1 o, .fresh n⟩]], []⟩) ∨ (∃ n sm u w' v, rc = ⟨[[.acc ⟨mb k (ld t.1) (229744 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩) ∨ (∃ n sm u w' v, rc = ⟨[[.acc ⟨mb k (ld t.1 + ln t) (229728 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩) ∨
    ∃ un, rc = ⟨[[.issue .elem]], [un]⟩ ∧ ∀ b ∈ un, b.op.writes = true ∧ ∀ c o, sm k c o ∈ b.fp → o < 229744 := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hrc := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hr)
  have ini : ∀ {p o n0 n1}, (p, o, n0, n1) ∈ inits → W.pc t i = p → ∃ p o n0 n1 n, (p, o, n0, n1) ∈ inits ∧ W.pc t i = p ∧ o % 8 = 0 ∧ rc = ⟨[[.acc ⟨mb k t.1 o, .fresh n⟩]], []⟩ := fun {p o n0 n1} h1 h2 => by
    obtain ⟨-, n, -, h3⟩ := init_at h1 hi hp h2
    exact ⟨p, o, n0, n1, n, h1, h2, (init_facts h1).2.2.2.2.1, by rw [← hrc, h3]⟩
  have sig : fillS (W.pc t i) = true → ∃ un, rc = ⟨[[.issue .elem]], [un]⟩ ∧ ∀ b ∈ un, b.op.writes = true ∧ ∀ c o, sm k c o ∈ b.fp → o < 229744 := fun h => by
    obtain ⟨ls, ys, u, h6, -, h7⟩ := sc_sig hi h hp hr hv
    refine ⟨_, h7, fun b hb => ?_⟩
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨l, y⟩, h8, rfl⟩ := List.mem_map.1 hb
      refine ⟨rfl, fun c o ho => ?_⟩
      have h9 := (List.of_mem_zip h8).1
      rw [h6] at h9
      obtain ⟨x, h10, rfl⟩ := List.mem_map.1 h9
      obtain ⟨j, h11, h12⟩ := List.mem_map.1 (show sm k c o ∈ _ from ho)
      obtain ⟨-, h13⟩ := sm_inj h12
      rw [List.mem_range] at h10 h11
      have : half (W.pc t i) ≤ 1 := by unfold half; cases [1203, 2707, 3109, 3207, 3231].any (Nat.beq (W.pc t i)) <;> decide
      omega
    · obtain rfl := List.mem_singleton.1 hb
      refine ⟨rfl, fun c o ho => ?_⟩
      have h9 := mem_mb.1 (show sm k c o ∈ mb k _ _ from ho)
      omega
  have con : (W.pc t i = (lp t).A ∨ W.pc t i ∉ [1293, 1646, 2114, 2504, 3464]) := by
    by_cases h1 : W.pc t i ∈ [1293, 1646, 2114, 2504, 3464]
    · have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 cons_role _ h1) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
      rw [role hi hp ((by decide : ∀ p ∈ ([1293, 1646, 2114, 2504, 3464] : List Nat), 24 ≤ p ∧ p < 6503) _ h1), Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at h2
      exact .inl h2.2.symm
    · exact .inr h1
  have arr : W.pc t i ∈ [1293, 1646, 2114, 2504, 3464] → ∃ n sm u w' v, rc = ⟨[[.acc ⟨mb k (ld t.1) (229744 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩ := fun h => by
    obtain ⟨n, u, -, -, h7⟩ := cons_arr hi (con.resolve_right (not_not.2 h)) hp hr hv
    exact ⟨n, _, _, _, _, h7⟩
  have fil : fillA (W.pc t i) = true → ∃ n sm u w' v, rc = ⟨[[.acc ⟨mb k (ld t.1 + ln t) (229728 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩ := fun h => by
    obtain ⟨u, h7⟩ := sc_arr hi h hp hr hv
    exact ⟨_, _, _, _, _, h7⟩
  unfold ringW at hpc
  rcases List.mem_append.1 hpc with hpc | hpc
  · rcases List.mem_append.1 hpc with hpc | hpc
    · rcases List.mem_append.1 hpc with hpc | hpc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
        rcases hpc with h | h | h | h
        · exact .inl (ini (by decide : (268, 229728, 1, 1) ∈ inits) h)
        · exact .inl (ini (by decide : (271, 229744, 704, 704) ∈ inits) h)
        · exact .inl (ini (by decide : (273, 229736, 1, 1) ∈ inits) h)
        · exact .inl (ini (by decide : (275, 229752, 704, 704) ∈ inits) h)
      · exact .inr (.inl (arr hpc))
    · exact .inr (.inr (.inl (fil (fillA_mem.2 hpc))))
  · exact .inr (.inr (.inr (sig (fillS_mem.2 hpc))))

theorem one_own {x b : Ev Loc} {j n : Nat} (h : (([[x]] : List (List (Ev Loc)))[j]?).bind (·[n]?) = some b) : j = 0 ∧ x = b := by
  match j, n, h with
  | 0, 0, h => exact ⟨rfl, by simpa using h⟩
  | 0, n + 1, h => simp at h
  | j + 1, _, h => simp at h

/-- **Who uses a word of the tasks' ring**: what sets it up, an arrival, or a query by its block. -/
theorem ring_use (TN : ToldAll W) (H : UseOk) (hx : k.prog.Executes W.X.all W.H) {e : W.E} {w : TW} {o : Nat} (hs : w.s < 2) (hl : W.H.In e (sm k w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) :
    W.Starts w e ∨ (∃ m p, (taskP W).arr w m p e) ∧ (w.fill = false → w.c % 2 = 0) ∨ ¬W.H.Writes e ∧ W.Queries w e := by
  have hoff : 229728 ≤ w.off ∧ w.off + 8 ≤ 229760 ∧ w.off % 8 = 0 ∧ (w.fill = false → 229744 ≤ w.off) := by unfold TW.off; cases w.fill <;> simp <;> omega
  have at1 : ∀ {c' o' : Nat} {fp : List Loc}, W.H.fp e = fp → fp = mb k c' o' → o' % 8 = 0 → c' = w.c ∧ o' = w.off := fun {c' o' fp} h1 h2 h3 => by
    have h4 : sm k w.c o ∈ mb k c' o' := by have h := hl; unfold Exec.In at h; rw [h1, h2] at h; exact h
    obtain ⟨h5, h6, h7⟩ := mem_mb.1 h4
    exact ⟨h5.symm, by omega⟩
  by_cases hw : W.H.Writes e
  · by_cases hc : w.fill = false → w.c % 2 = 0
    · rcases ring_hit hs hl ho hi hw hc with h | h
      · exact .inl h
      · exact .inr (.inl ⟨h, hc⟩)
    · left
      rw [Classical.not_imp] at hc
      have h20 := hoff.2.2.2 hc.1
      obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j, y, he0, hroot⟩, -, hpc, -, hil⟩ := ring_write hl hi hw (by omega) (by omega)
      have hrec := rec_of he0 hroot hr hm
      rcases ringW_rec hr hv hp hpc with ⟨p, o', n0, n1, n, h1, h2, h3, rfl⟩ | ⟨n, sm, u, w', v, rfl⟩ | ⟨n, sm, u, w', v, rfl⟩ | ⟨un, rfl, h1⟩
      · rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        · obtain ⟨rfl, h6⟩ := one_own h5
          cases h6
          obtain ⟨h7, rfl⟩ := at1 (fp := mb k t.1 o') (fp_own_lone h4 mb_lone) rfl h3
          exact ⟨p, n0, n1, t, i, n, h1, h7, h2, hil, hp, by rw [h4, h7]⟩
        · simp at h5
      · exfalso
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        · obtain ⟨rfl, h6⟩ := one_own h5
          cases h6
          obtain ⟨h7, -⟩ := at1 (fp := mb k (ld t.1) (229744 + 8 * (n % 2))) (fp_own_lone h4 mb_lone) rfl (by omega)
          unfold ld at h7; omega
        · simp at h5
      · exfalso
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        · obtain ⟨rfl, h6⟩ := one_own h5
          cases h6
          obtain ⟨-, h7⟩ := at1 (fp := mb k (ld t.1 + ln t) (229728 + 8 * (n % 2))) (fp_own_lone h4 mb_lone) rfl (by omega)
          omega
        · simp at h5
      · exfalso
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, h4, h5, h6, -⟩
        · obtain ⟨-, h6⟩ := one_own h5; cases h6
        · have h7 : b0 ∈ un := by
            match u, h5 with
            | 0, h5 => exact List.mem_of_getElem? (by simpa using h5)
            | u + 1, h5 => simp at h5
          have h8 := (h1 b0 h7).2 w.c o (by have h := (in_unit h4).1 hl; rw [h6] at h; exact h)
          omega
  · right; right
    refine ⟨hw, ?_⟩
    rcases shut TN H.ring (by decide) (by decide) hl hi hm (by omega) (by omega) with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, h1, h2⟩
    swap
    · exact (no_feed TN h1 h2 ((in_unit h1).1 hl) (by omega)).elim
    have hr := List.getElem?_eq_getElem hil
    have hrec := rec_of he0 hroot hr hm
    have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      rcases hrec with ⟨j', n', b, h4, -⟩ | ⟨u, n', b0, b, -, h5, -⟩
      · exact valid_of_ev h4 (by simp) hr
      · rcases (W.nx hr).next with h | h
        · exact h
        · rw [((W.nx hr).fails rfl h).1] at h5; simp at h5
    rcases List.mem_append.1 hpc with hpc | hpc
    · -- a line that writes does not only read
      exfalso
      rcases ringW_rec hr hv hp hpc with ⟨p, o', n0, n1, n, h1, h2, h3, h0⟩ | ⟨n, sm, u, w', v, h0⟩ | ⟨n, sm, u, w', v, h0⟩ | ⟨un, h0, h1⟩ <;> rw [h0] at hrec <;>
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, h4, h5, h6, h7⟩
      · obtain ⟨rfl, h6⟩ := one_own h5; cases h6; exact hw (by simp [Exec.Writes, Exec.acc?, h4, Op.writes, Op.mapR])
      · simp at h5
      · obtain ⟨rfl, h6⟩ := one_own h5; cases h6; exact hw (by simp [Exec.Writes, Exec.acc?, h4, Op.writes, Op.mapR])
      · simp at h5
      · obtain ⟨rfl, h6⟩ := one_own h5; cases h6; exact hw (by simp [Exec.Writes, Exec.acc?, h4, Op.writes, Op.mapR])
      · simp at h5
      · obtain ⟨-, h6⟩ := one_own h5; cases h6
      · have h8 : b0 ∈ un := by
          match u, h5 with
          | 0, h5 => exact List.mem_of_getElem? (by simpa using h5)
          | u + 1, h5 => simp at h5
        rw [(h1 b0 h8).1] at h7
        exact hw (by unfold Exec.Writes; rw [h4]; simpa [Exec.acc?, h4] using h7)
    · have two : ∀ {c' o' : Nat} {s1 s2 : Strength Rd} {b1 : Bool} {u0 u1 : Val}, (W.runs t)[i] = ⟨[[.acc ⟨mb k c' o', .read s1 (.test (.parity b1)) u0⟩], [.acc ⟨mb k c' o', .read s2 (.wait (.parity b1)) u1⟩]], []⟩ → (∃ o' sc, s2 = .strong o' sc) → o' % 8 = 0 → c' = w.c ∧ o' = w.off ∧
          (∃ (j : Nat) (sem : Strength Rd) (u : Use .thread) (v : Val) (b : Bool), W.H.ev e = .own t (t, i) j (.acc ⟨mb k w.c w.off, .read sem u v⟩) ∧ (u = .test (.parity b) ∨ u = .wait (.parity b) ∧ ∃ o' sc, sem = .strong o' sc)) ∧ ∃ q, W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k w.c w.off, .read s2 (.wait (.parity b1)) u1⟩) := fun {c' o' s1 s2 b1 u0 u1} h0 h8 h9 => by
        obtain ⟨q, hq⟩ := W.done_of hx t i ((own_of hr).2 (by rw [h0]; rfl) : ownAt W.X.all t i 1 0 = some _)
        rw [h0] at hrec
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        swap
        · simp at h5
        match j', n', h5 with
        | 0, 0, h5 =>
          cases (Option.some.inj h5)
          obtain ⟨rfl, rfl⟩ := at1 (fp := mb k c' o') (fp_own_lone h4 mb_lone) rfl h9
          exact ⟨rfl, rfl, ⟨_, _, _, _, _, h4, .inl rfl⟩, q, hq⟩
        | 1, 0, h5 =>
          cases (Option.some.inj h5)
          obtain ⟨rfl, rfl⟩ := at1 (fp := mb k c' o') (fp_own_lone h4 mb_lone) rfl h9
          exact ⟨rfl, rfl, ⟨_, _, _, _, _, h4, .inr ⟨rfl, h8⟩⟩, q, hq⟩
        | 0, n + 1, h5 => simp at h5
        | 1, n + 1, h5 => simp at h5
        | j + 2, _, h5 => simp at h5
      have h1 := List.all_eq_true.1 wait_roles _ hpc
      rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h1
      have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
      rw [role hil hp h1.1] at h2
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ble_dec, decide_eq_true_eq] at h2
      rcases h2 with h2 | ⟨⟨h2, h3⟩, h4⟩
      · obtain ⟨n, hn⟩ : ∃ n, W.Awaits t i n := by
          rcases h2 with h2 | h2
          · obtain ⟨p, h5, h6⟩ := List.any_eq_true.1 h2
            exact ⟨_, .inl ⟨by rw [Nat.eq_of_beq_eq_true h6]; exact h5, rfl⟩⟩
          · exact ⟨_, .inr ⟨h2, rfl⟩⟩
        obtain ⟨u0, u1, h6⟩ := sc_wait hil hn hp hr hv
        obtain ⟨g1, g2, ⟨j', sem, u, v, b, g3, g4⟩, q, g5⟩ := two h6 ⟨_, _, rfl⟩ (by omega)
        have hsch := wait_lane _ (by
          rcases hn with ⟨h, -⟩ | ⟨h, -⟩
          · exact List.mem_append_left _ h
          · rw [h]; decide) _ (W.wp_lt t) _ (rk_lt t) (role hil hp h1.1)
        have hc0 : w.c % 2 = 0 := by rw [← g1]; exact hsch.2
        have hf : w.fill = false := by cases hf : w.fill with
          | false => rfl
          | true => unfold TW.off at g2; rw [hf, ite_eq_left rfl] at g2; omega
        have hs' : n % 2 = w.s := by unfold TW.off at g2; rw [hf] at g2; simp only [Bool.false_eq_true, ite_false] at g2; omega
        refine ⟨t, i, j', sem, u, v, b, g3, g4, g1, ⟨q, .inr ⟨n / 2, ?_⟩⟩, fun _ => hc0⟩
        have : w = ⟨false, w.c, w.s⟩ := by cases w; simp only at hf; subst hf; rfl
        rw [this]
        exact wait_free.2 ⟨hs, t, i, n, u1, hil, g1, hs', hn, rfl, by rw [g5, ← g2, hs']⟩
      · have hcon : Con t := ⟨h2, by rintro h; rw [h] at h3; cases h3⟩
        obtain ⟨u0, u1, h6⟩ := cons_wait hil h4.symm hp hr hv
        obtain ⟨g1, g2, ⟨j', sem, u, v, b, g3, g4⟩, q, g5⟩ := two h6 ⟨_, _, rfl⟩ (by omega)
        have hf : w.fill = true := by cases hf : w.fill with
          | true => rfl
          | false => unfold TW.off at g2; rw [hf] at g2; simp only [Bool.false_eq_true, ite_false] at g2; omega
        have hs' : rnd W t i % 2 = w.s := by unfold TW.off at g2; rw [hf, ite_eq_left rfl] at g2; omega
        refine ⟨t, i, j', sem, u, v, b, g3, g4, g1, ⟨q, .inr ⟨rnd W t i / 2 + 1, ?_⟩⟩, fun h => by rw [hf] at h; cases h⟩
        have : w = ⟨true, w.c, w.s⟩ := by cases w; simp only at hf; subst hf; rfl
        rw [this]
        exact wait_fill.2 ⟨hs, t, i, rnd W t i, u1, hil, g1, hs', hcon, h4.symm, rfl, rfl, by
          rw [g5, ← g2, hs', show (rnd W t i / 2 % 2 == 1) = ((rnd W t i / 2 + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]⟩
end World
end Lachesis.MegaMoeEightGpus
