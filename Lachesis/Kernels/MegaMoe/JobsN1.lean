import Kernels.MegaMoe.JobsT0
import Kernels.MegaMoe.WordM
import Kernels.MegaMoe.SlotP
import Kernels.MegaMoe.JobsN0

/-! # Who uses the tasks' words and their barriers, and how -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The lines of the ring's waits; and the loads of a task's words. -/
def ringWait : List Nat := [1270, 2725, 1377, 1686, 2066, 2444, 2918]
def taskLd : List Nat := [1379, 1380, 1383, 1688, 1689, 2068, 2075, 2076, 2446, 2453, 2920, 2921, 2928, 2929]
def taskSt : List Nat := [2689, 2691, 2711, 2713]
theorem use_split : (∀ p ∈ taskUse, p ∈ ringW ∨ p ∈ ringWait ∨ p ∈ taskLd) ∧ (∀ p ∈ taskUse, p ∈ taskSt ∨ p ∈ taskLd ∨ shutL (clearB 205568 205632) [] p = true) ∧ ∀ p ∈ taskLd, shutL (clearB 205904 205936) [] p = true := by decide +kernel
theorem wait_roles : (ringWait.all fun p => Nat.ble 24 p && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq p 1270 || Nat.beq p 2725 || (Nat.ble 4 w && !Nat.beq w 7 && Nat.beq (lpOf w r).K p)) = true := by decide +kernel
theorem ld_infos : ∀ p ∈ taskLd, ∃ x m a, (p, x, m, a) ∈ infos := by
  intro p hp
  have key : ∀ q ∈ taskLd, ∃ y ∈ infos, y.1 = q := by decide
  obtain ⟨⟨_, x, m, a⟩, h1, rfl⟩ := key p hp
  exact ⟨x, m, a, h1⟩
/-- All lines but these leave the words alone, by the table of all. -/
def UseOk : Prop := ∀ p < len, p ∈ taskUse ∨ shutL clearN [] p = true
theorem UseOk.ring (H : UseOk) : ∀ p < len, p ∈ ringW ++ ringWait ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 205904 205936 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  rcases H p hp with h | h
  · rcases use_split.1 p h with h | h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ h)
    · exact .inr ⟨_, fun _ _ h => h, use_split.2.2 p h⟩
  · exact .inr ⟨_, fun _ _ h => (clearN_ok h).2, h⟩
theorem UseOk.slot (H : UseOk) : ∀ p < len, p ∈ taskSt ++ taskLd ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 205568 205632 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  rcases H p hp with h | h
  · rcases use_split.2.1 p h with h | h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ h)
    · exact .inr ⟨_, fun _ _ h => h, h⟩
  · exact .inr ⟨_, fun _ _ h => (clearN_ok h).1, h⟩

namespace World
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
    obtain ⟨t', n', u', j', rc', b0, x', h18, h19, h20, -, h21, -, -, h22, -⟩ := unit_pos hb
    rw [h0] at h20
    cases h20
    obtain rfl := Option.some.inj (hr.symm.trans h18)
    exact ⟨u', j', b0, b, hb, h19, h21, h22⟩

/-- A query of a barrier of the tasks, or a wait there, by a thread of the block. -/
def Queries (W : World k d C) (w : TW) (e : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (sem : Strength Rd) (u : Use .thread) (v : Val) (b : Bool), W.H.ev e = .own t (t, i) j (.acc ⟨mb w.c w.off, .read sem u v⟩) ∧ (u = .test (.parity b) ∨ u = .wait (.parity b) ∧ ∃ o' sc, sem = .strong o' sc) ∧ t.1.val = w.c ∧ (taskP W).Active w ∧ (w.fill = false → w.c % 2 = 0)

/-- What sets such a barrier up. -/
def Starts (W : World k d C) (w : TW) (e : W.E) : Prop := ∃ (p n0 n1 : Nat) (u : Thread k) (iz : Nat) (n : MbCount), (p, w.off, n0, n1) ∈ inits ∧ u.1.val = w.c ∧ W.pc u iz = p ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev e = .own u (u, iz) 0 (.acc ⟨mb w.c w.off, .fresh n⟩)

/-- What the ring's writing lines record. -/
theorem ringW_rec {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hp : W.Past t i) (hpc : W.pc t i ∈ ringW) :
    (∃ p o n0 n1 n, (p, o, n0, n1) ∈ inits ∧ W.pc t i = p ∧ o % 8 = 0 ∧ rc = ⟨[[.acc ⟨mb t.1 o, .fresh n⟩]], []⟩) ∨ (∃ n sm u w' v, rc = ⟨[[.acc ⟨mb (ld t.1) (205920 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩) ∨ (∃ n sm u w' v, rc = ⟨[[.acc ⟨mb (ld t.1 + ln t) (205904 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩) ∨
    ∃ un, rc = ⟨[[.issue .elem]], [un]⟩ ∧ ∀ b ∈ un, b.op.writes = true ∧ ∀ c o, sm c o ∈ b.fp → o < 205920 := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hrc := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hr)
  have ini : ∀ {p o n0 n1}, (p, o, n0, n1) ∈ inits → W.pc t i = p → ∃ p o n0 n1 n, (p, o, n0, n1) ∈ inits ∧ W.pc t i = p ∧ o % 8 = 0 ∧ rc = ⟨[[.acc ⟨mb t.1 o, .fresh n⟩]], []⟩ := fun {p o n0 n1} h1 h2 => by
    obtain ⟨-, n, -, h3⟩ := init_at h1 hi hp h2
    exact ⟨p, o, n0, n1, n, h1, h2, (init_facts h1).2.2.2.2.1, by rw [← hrc, h3]⟩
  have sig : fillS (W.pc t i) = true → ∃ un, rc = ⟨[[.issue .elem]], [un]⟩ ∧ ∀ b ∈ un, b.op.writes = true ∧ ∀ c o, sm c o ∈ b.fp → o < 205920 := fun h => by
    obtain ⟨n, ls, ys, u, h5, h6, -, h7⟩ := sc_sig hi h hp hr hv
    refine ⟨_, h7, fun b hb => ?_⟩
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨l, y⟩, h8, rfl⟩ := List.mem_map.1 hb
      refine ⟨rfl, fun c o ho => ?_⟩
      have h9 := (List.of_mem_zip h8).1
      rw [h6] at h9
      obtain ⟨x, h10, rfl⟩ := List.mem_map.1 h9
      obtain ⟨j, h11, h12⟩ := List.mem_map.1 (show sm c o ∈ _ from ho)
      obtain ⟨-, h13⟩ := sm_inj h12
      rw [List.mem_range] at h10 h11
      have : half (W.pc t i) ≤ 1 := by unfold half; cases Nat.beq (W.pc t i) 2691 || Nat.beq (W.pc t i) 2713 <;> decide
      omega
    · obtain rfl := List.mem_singleton.1 hb
      refine ⟨rfl, fun c o ho => ?_⟩
      have h9 := mem_mb.1 (show sm c o ∈ mb _ _ from ho)
      omega
  have con : (W.pc t i = (lp t).A ∨ W.pc t i ∉ [1388, 1696, 2081, 2458, 2946]) := by
    by_cases h1 : W.pc t i ∈ [1388, 1696, 2081, 2458, 2946]
    · have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 cons_role _ h1) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
      rw [role hi hp ((by decide : ∀ p ∈ ([1388, 1696, 2081, 2458, 2946] : List Nat), 24 ≤ p) _ h1), Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at h2
      exact .inl h2.2.symm
    · exact .inr h1
  have arr : W.pc t i ∈ [1388, 1696, 2081, 2458, 2946] → ∃ n sm u w' v, rc = ⟨[[.acc ⟨mb (ld t.1) (205920 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩ := fun h => by
    obtain ⟨n, u, -, -, h7⟩ := cons_arr hi (con.resolve_right (not_not.2 h)) hp hr hv
    exact ⟨n, _, _, _, _, h7⟩
  have fil : fillA (W.pc t i) = true → ∃ n sm u w' v, rc = ⟨[[.acc ⟨mb (ld t.1 + ln t) (205904 + 8 * (n % 2)), .rmw sm u w' v⟩]], []⟩ := fun h => by
    obtain ⟨n, u, -, h7⟩ := sc_arr hi h hp hr hv
    exact ⟨n, _, _, _, _, h7⟩
  simp only [ringW, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (ini (by decide : (231, 205904, 1, 1) ∈ inits) h)
  · exact .inl (ini (by decide : (234, 205920, 704, 704) ∈ inits) h)
  · exact .inl (ini (by decide : (236, 205912, 1, 1) ∈ inits) h)
  · exact .inl (ini (by decide : (238, 205928, 704, 704) ∈ inits) h)
  · exact .inr (.inl (arr (by rw [h]; decide)))
  · exact .inr (.inl (arr (by rw [h]; decide)))
  · exact .inr (.inl (arr (by rw [h]; decide)))
  · exact .inr (.inl (arr (by rw [h]; decide)))
  · exact .inr (.inl (arr (by rw [h]; decide)))
  · exact .inr (.inr (.inl (fil (by rw [h]; decide))))
  · exact .inr (.inr (.inl (fil (by rw [h]; decide))))
  · exact .inr (.inr (.inr (sig (by rw [h]; decide))))
  · exact .inr (.inr (.inr (sig (by rw [h]; decide))))
  · exact .inr (.inr (.inr (sig (by rw [h]; decide))))
  · exact .inr (.inr (.inr (sig (by rw [h]; decide))))

theorem one_own {x b : Ev Loc} {j n : Nat} (h : (([[x]] : List (List (Ev Loc)))[j]?).bind (·[n]?) = some b) : j = 0 ∧ x = b := by
  match j, n, h with
  | 0, 0, h => exact ⟨rfl, by simpa using h⟩
  | 0, n + 1, h => simp at h
  | j + 1, _, h => simp at h

/-- **Who uses a word of the tasks' ring**: what sets it up, an arrival, or a query by its block. -/
theorem ring_use (TN : Totals W N) (H : UseOk) (hx : (k.prog d).Executes W.runs W.H) {e : W.E} {w : TW} {o : Nat} (hs : w.s < 2) (hl : W.H.In e (sm w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) :
    W.Starts w e ∨ (∃ m p, (taskP W).arr w m p e) ∧ (w.fill = false → w.c % 2 = 0) ∨ ¬W.H.Writes e ∧ W.Queries w e := by
  have hoff : 205904 ≤ w.off ∧ w.off + 8 ≤ 205936 ∧ w.off % 8 = 0 ∧ (w.fill = false → 205920 ≤ w.off) := by unfold TW.off; cases w.fill <;> simp <;> omega
  have at1 : ∀ {c' o' : Nat} {fp : List Loc}, W.H.fp e = fp → fp = mb c' o' → o' % 8 = 0 → c' = w.c ∧ o' = w.off := fun {c' o' fp} h1 h2 h3 => by
    have h4 : sm w.c o ∈ mb c' o' := by have h := hl; unfold Exec.In at h; rw [h1, h2] at h; exact h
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
          obtain ⟨h7, rfl⟩ := at1 (fp := mb t.1 o') (by simp only [Exec.fp, h4, Ev.fp]) rfl h3
          exact ⟨p, n0, n1, t, i, n, h1, h7, h2, hil, hp, by rw [h4, h7]⟩
        · simp at h5
      · exfalso
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        · obtain ⟨rfl, h6⟩ := one_own h5
          cases h6
          obtain ⟨h7, -⟩ := at1 (fp := mb (ld t.1) (205920 + 8 * (n % 2))) (by simp only [Exec.fp, h4, Ev.fp]) rfl (by omega)
          unfold ld at h7; omega
        · simp at h5
      · exfalso
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        · obtain ⟨rfl, h6⟩ := one_own h5
          cases h6
          obtain ⟨-, h7⟩ := at1 (fp := mb (ld t.1 + ln t) (205904 + 8 * (n % 2))) (by simp only [Exec.fp, h4, Ev.fp]) rfl (by omega)
          omega
        · simp at h5
      · exfalso
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, h4, h5, h6, -⟩
        · obtain ⟨-, h6⟩ := one_own h5; cases h6
        · have h7 : b0 ∈ un := by
            match u, h5 with
            | 0, h5 => exact List.mem_of_getElem? (by simpa using h5)
            | u + 1, h5 => simp at h5
          have h8 := (h1 b0 h7).2 w.c o (by have h := hl; unfold Exec.In at h; simp only [Exec.fp, h4] at h; rw [h6] at h; exact h)
          omega
  · right; right
    refine ⟨hw, ?_⟩
    rcases shut TN H.ring (by decide) (by decide) hl hi hm (by omega) (by omega) with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, h1, h2⟩
    swap
    · exact (no_feed TN h1 h2 hl (by omega)).elim
    have hr := List.getElem?_eq_getElem hil
    have hrec := rec_of he0 hroot hr hm
    have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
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
    · have two : ∀ {c' o' : Nat} {s1 s2 : Strength Rd} {b1 : Bool} {u0 u1 : Val}, (W.runs t)[i] = ⟨[[.acc ⟨mb c' o', .read s1 (.test (.parity b1)) u0⟩], [.acc ⟨mb c' o', .read s2 (.wait (.parity b1)) u1⟩]], []⟩ → (∃ o' sc, s2 = .strong o' sc) → o' % 8 = 0 → c' = w.c ∧ o' = w.off ∧
          (∃ (j : Nat) (sem : Strength Rd) (u : Use .thread) (v : Val) (b : Bool), W.H.ev e = .own t (t, i) j (.acc ⟨mb w.c w.off, .read sem u v⟩) ∧ (u = .test (.parity b) ∨ u = .wait (.parity b) ∧ ∃ o' sc, sem = .strong o' sc)) ∧ ∃ q, W.H.ev q = .own t (t, i) 1 (.acc ⟨mb w.c w.off, .read s2 (.wait (.parity b1)) u1⟩) := fun {c' o' s1 s2 b1 u0 u1} h0 h8 h9 => by
        obtain ⟨q, hq⟩ := W.done_of hx t i ((own_of hr).2 (by rw [h0]; rfl) : ownAt W.runs t i 1 0 = some _)
        rw [h0] at hrec
        rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        swap
        · simp at h5
        match j', n', h5 with
        | 0, 0, h5 =>
          cases (Option.some.inj h5)
          obtain ⟨rfl, rfl⟩ := at1 (fp := mb c' o') (by simp only [Exec.fp, h4, Ev.fp]) rfl h9
          exact ⟨rfl, rfl, ⟨_, _, _, _, _, h4, .inl rfl⟩, q, hq⟩
        | 1, 0, h5 =>
          cases (Option.some.inj h5)
          obtain ⟨rfl, rfl⟩ := at1 (fp := mb c' o') (by simp only [Exec.fp, h4, Ev.fp]) rfl h9
          exact ⟨rfl, rfl, ⟨_, _, _, _, _, h4, .inr ⟨rfl, h8⟩⟩, q, hq⟩
        | 0, n + 1, h5 => simp at h5
        | 1, n + 1, h5 => simp at h5
        | j + 2, _, h5 => simp at h5
      have h1 := List.all_eq_true.1 wait_roles _ hpc
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
      have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
      rw [role hil hp h1.1] at h2
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ble_dec, decide_eq_true_eq] at h2
      rcases h2 with h2 | ⟨⟨h2, h3⟩, h4⟩
      · obtain ⟨n, u0, u1, h5, h6⟩ := sc_wait hil h2 hp hr hv
        obtain ⟨g1, g2, ⟨j', sem, u, v, b, g3, g4⟩, q, g5⟩ := two h6 ⟨_, _, rfl⟩ (by omega)
        have hsch := sched hil hp (by rcases h2 with h | h <;> rw [h] <;> decide)
        have hc0 : w.c % 2 = 0 := by rw [← g1]; exact hsch.2
        have hf : w.fill = false := by cases hf : w.fill with
          | false => rfl
          | true => unfold TW.off at g2; rw [hf, ite_eq_left rfl] at g2; omega
        have hs' : n % 2 = w.s := by unfold TW.off at g2; rw [hf] at g2; simp only [Bool.false_eq_true, ite_false] at g2; omega
        refine ⟨t, i, j', sem, u, v, b, g3, g4, g1, ⟨q, .inr ⟨n / 2, ?_⟩⟩, fun _ => hc0⟩
        have : w = ⟨false, w.c, w.s⟩ := by cases w; simp only at hf; subst hf; rfl
        rw [this]
        exact wait_free.2 ⟨hs, t, i, n, u1, hil, g1, hs', h2, h5, rfl, by rw [g5, ← g2, hs']⟩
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
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.ring_use
