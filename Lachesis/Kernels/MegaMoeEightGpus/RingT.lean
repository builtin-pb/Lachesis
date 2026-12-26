import Kernels.MegaMoeEightGpus.RingA
import Kernels.MegaMoeEightGpus.Waits

/-! # The ring of tasks: its rules -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A word of the ring: a block's slot that fills, or that a pair's blocks have freed. -/
structure TW where
  fill : Bool
  c : Nat
  s : Nat

/-- Its place in the block. -/
def TW.off (w : TW) : Nat := (if w.fill then 229728 else 229744) + 8 * w.s

def seat (t : Thread k) : Nat := rk t * 352 + (if wp t < 8 then wp t - 4 else wp t - 5) * 32 + ln t

namespace World

/-- **The ring's plan.** The scheduler's lane fills slot `s` of its block for the `m`-th time by an arrival and the two halves' completions; each lane that waits for tasks frees it. -/
def taskP (W : World k C) : Plan TW W.E where
  mode w := if w.fill then .ring 1 [16, 16] else .ring 704 []
  arr w m p a := w.s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧
    if w.fill then ld t.1 + ln t = w.c ∧ ln t < 2 ∧ W.tn t i = 2 * m + w.s ∧ (p = 0 ∧ fillA (W.pc t i) = true ∧ a = i0 ∨ p = 1 + half (W.pc t i) ∧ fillS (W.pc t i) = true ∧ W.H.ev i0 = .own t (t, i) 0 (.issue .elem)) ∧
        Hit W t i w.c w.off (if p = 0 then .mb 1 32 else .mb 0 (-16)) a i0
    else Con t ∧ ld t.1 = w.c ∧ W.pc t i = (lp t).A ∧ cnt (W.st t) (lp t).A i = 2 * m + w.s ∧ p = seat t ∧ a = i0 ∧ Hit W t i w.c w.off (.mb 1 0) a i0
  wait w m q := w.s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (v : Val), i < (W.runs t).length ∧ t.1.val = w.c ∧ n % 2 = w.s ∧
    if w.fill then Con t ∧ W.pc t i = (lp t).K ∧ rnd W t i = n ∧ m = n / 2 + 1 ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k w.c w.off, .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩)
    else W.Awaits t i n ∧ m = n / 2 ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k w.c w.off, .read (.strong .relaxed .cluster) (.wait (.parity (m % 2 == 0))) v⟩)

end World
/-- The scheduler's lines at the ring. -/
def schedL : List Nat := [3243] ++ schedWaits ++ fillsA ++ fillsS
/-- Who is where in the ring. -/
theorem sched_role : (schedL.all fun p => Nat.beq (roleAt p) (2 ^ 14)) = true := by decide +kernel
theorem cons_role : ([1293, 1646, 2114, 2504, 3464].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.ble 4 w && !Nat.beq w 7 && Nat.beq (lpOf w r).A p)) = true := by decide +kernel

namespace World
theorem at_sched {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ schedL) : wp t = 7 ∧ rk t = 0 := by
  have h1 := List.all_eq_true.1 sched_role _ h
  rw [Nat.beq_eq] at h1
  have h2 := role hi hp ((by decide : ∀ p ∈ schedL, 24 ≤ p ∧ p < 6503) _ h)
  rw [h1] at h2
  exact (by decide : ∀ w < 16, ∀ r < 2, ((2 : Nat) ^ 14).testBit (2 * w + r) = true → w = 7 ∧ r = 0) _ (W.wp_lt t) _ (rk_lt t) h2
theorem fills_sched {p : Nat} (h : fillA p = true ∨ fillS p = true) : p ∈ schedL := by
  unfold schedL; simp only [List.mem_append]; exact h.elim (fun h => .inl (.inr (fillA_mem.1 h))) fun h => .inr (fillS_mem.1 h)
theorem Awaits.sched {t : Thread k} {i n : Nat} (h : W.Awaits t i n) : W.pc t i ∈ schedL := by
  unfold schedL; simp only [List.mem_append]; exact h.elim (fun h => .inl (.inl (.inr h.1))) fun h => .inl (.inl (.inl (by rw [h.1]; exact .head _)))

/-- One record's event is of one record. -/
theorem hit_one {t t' : Thread k} {i i' c c' o o' : Nat} {u u' : Upd} {a i0 i1 : W.E} (h : Hit W t i c o u a i0) (h' : Hit W t' i' c' o' u' a i1) : t = t' ∧ i = i' := by
  obtain ⟨j, y, h1⟩ := h.root
  obtain ⟨j', y', h1'⟩ := h'.root
  rcases h.upd with ⟨rfl, _, _, _, h2, -⟩ | ⟨v, h2⟩ <;> rcases h'.upd with ⟨rfl, _, _, _, h2', -⟩ | ⟨v', h2'⟩
  · rw [h2] at h2'; injection h2' with e1 e2 _ _; obtain rfl := k.th_inj e1; cases e2; exact ⟨rfl, rfl⟩
  · rw [h2] at h2'; cases h2'
  · rw [h2] at h2'; cases h2'
  · rw [h2] at h2'; injection h2' with e _; subst e; rw [h1] at h1'; cases h1'; exact ⟨rfl, rfl⟩

/-- **An event at a word of the ring** sets it up, or keeps to the plan. -/
theorem ring_hit {a : W.E} {w : TW} {o : Nat} (hs : w.s < 2) (hl : W.H.In a (sm k w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) (hi : ¬W.H.IsInit a) (hw : W.H.Writes a) (hc : w.fill = false → w.c % 2 = 0) :
    (∃ (p n0 n1 : Nat) (u : Thread k) (iz : Nat) (n : MbCount), (p, w.off, n0, n1) ∈ inits ∧ u.1.val = w.c ∧ W.pc u iz = p ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev a = .own u (u, iz) 0 (.acc ⟨mb k w.c w.off, .fresh n⟩)) ∨ ∃ m p, (taskP W).arr w m p a := by
  have hoff : 229728 ≤ w.off ∧ w.off + 8 ≤ 229760 := by unfold TW.off; split <;> omega
  obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j, y, he0, hroot⟩, hld, hpc, h24, hil⟩ := ring_write hl hi hw (by omega) (by omega)
  -- a record of one access of its own
  have own1 : ∀ {x : Access Loc Empty .thread}, rc = ⟨[[.acc x]], []⟩ → W.H.ev a = .own t (t, i) 0 (.acc x) := fun {x} hrc => by
    rcases hroot with rfl | hu
    · obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos he0
      cases h1
      obtain rfl := Option.some.inj (hr.symm.trans h2)
      rw [hrc] at h3
      match j, n, h3 with
      | 0, 0, h3 => cases h3; exact he0
      | 0, n + 1, h3 => simp at h3
      | j + 1, _, h3 => simp at h3
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, W.H.ev a = .unit e0 b := by
        unfold Exec.issueOf at hu; split at hu
        · rename_i b hb; cases hu; exact ⟨b, hb⟩
        · cases hu
      obtain ⟨t', n, u, j', rc', b0, x', h18, h19, h20, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
      rw [he0] at h20
      cases h20
      obtain rfl := Option.some.inj (hr.symm.trans h18)
      rw [hrc] at h19; simp at h19
  -- the word that such an access is at
  have at1 : ∀ {c' o' : Nat} {x : Access Loc Empty .thread}, W.H.ev a = .own t (t, i) 0 (.acc x) → x.fp = mb k c' o' → o' % 8 = 0 → c' = w.c ∧ o' = w.off := fun {c' o' x} h1 h2 h3 => by
    have h4 : sm k w.c o ∈ x.fp := (in_own h1).1 hl
    rw [h2] at h4
    obtain ⟨h5, h6, h7⟩ := mem_mb.1 h4
    have : w.off % 8 = 0 := by unfold TW.off; split <;> omega
    exact ⟨h5.symm, by omega⟩
  have init : ∀ p o' n0 n1, (p, o', n0, n1) ∈ inits → W.pc t i = p → (∃ (p n0 n1 : Nat) (u : Thread k) (iz : Nat) (n : MbCount), (p, w.off, n0, n1) ∈ inits ∧ u.1.val = w.c ∧ W.pc u iz = p ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev a = .own u (u, iz) 0 (.acc ⟨mb k w.c w.off, .fresh n⟩)) := fun p o' n0 n1 h1 h2 => by
    obtain ⟨-, n, -, h3⟩ := init_at h1 hil hp h2
    rw [List.getElem?_eq_getElem hil] at hr
    rw [Option.some.inj hr] at h3
    have h4 := own1 h3
    obtain ⟨h5, h6⟩ := at1 h4 rfl (init_facts h1).2.2.2.2.1
    subst h6
    exact ⟨p, n0, n1, t, i, n, h1, h5, h2, hil, hp, by rw [h4, h5]⟩
  have cons : W.pc t i ∈ [1293, 1646, 2114, 2504, 3464] → ∃ m p, (taskP W).arr w m p a := fun h1 => by
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 cons_role _ h1) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [role hil hp h24, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq, Bool.not_eq_true', Nat.beq_eq] at h2
    obtain ⟨⟨h2, h3⟩, h4⟩ := h2
    have hcon : Con t := ⟨h2, by rintro h; rw [h] at h3; cases h3⟩
    obtain ⟨n, u, h5, h6, h7⟩ := cons_arr hil h4.symm hp hr hv
    have h8 := own1 h7
    obtain ⟨h9, h10⟩ := at1 h8 rfl (by omega)
    have hf : w.fill = false := by
      cases hf : w.fill with
      | false => rfl
      | true => unfold TW.off at h10; rw [hf, ite_eq_left rfl] at h10; omega
    have h11 : n % 2 = w.s := by unfold TW.off at h10; rw [hf] at h10; simp only [Bool.false_eq_true, ite_false] at h10; omega
    refine ⟨n / 2, seat t, hs, t, i, a, hp, hil, ?_⟩
    rw [hf, ite_eq_right Bool.false_ne_true]
    exact ⟨hcon, h9, h4.symm, by rw [h6]; omega, rfl, rfl, ⟨0, _, h8⟩, .inl ⟨rfl, _, _, _, by rw [h8, h9, h10], ⟨_, _, rfl⟩, .inr rfl⟩⟩
  have fillf : w.off = 229728 + 8 * w.s ∨ w.off < 229744 → w.fill = true := fun h => by
    unfold TW.off at h
    cases hf : w.fill with
    | true => rfl
    | false => rw [hf] at h; simp only [Bool.false_eq_true, ite_false] at h; omega
  have arrs : fillA (W.pc t i) = true → ∃ m p, (taskP W).arr w m p a := fun h1 => by
    obtain ⟨u, h7⟩ := sc_arr hil h1 hp hr hv
    generalize hn : W.tn t i = n at h7
    have h8 := own1 h7
    obtain ⟨h9, h10⟩ := at1 h8 rfl (by omega)
    have hf := fillf (.inr (by omega))
    have h11 : n % 2 = w.s := by unfold TW.off at h10; rw [hf, ite_eq_left rfl] at h10; omega
    refine ⟨n / 2, 0, hs, t, i, a, hp, hil, ?_⟩
    rw [hf, ite_eq_left rfl]
    exact ⟨h9, low_lane hil hp (.inl h1), by rw [hn]; omega, .inl ⟨rfl, h1, rfl⟩, ⟨0, _, h8⟩, .inl ⟨rfl, _, _, _, by rw [h8, h9, h10]; rfl, ⟨_, _, rfl⟩, .inr rfl⟩⟩
  have sigs : fillS (W.pc t i) = true → ∃ m p, (taskP W).arr w m p a := fun h1 => by
    obtain ⟨ls, ys, u, h6, -, h7⟩ := sc_sig hil h1 hp hr hv
    generalize hn : W.tn t i = n at h6 h7
    rcases hroot with rfl | hu
    · exfalso
      obtain ⟨i', n', rc', g1, g2, g3⟩ := own_pos he0
      cases g1
      obtain rfl := Option.some.inj (hr.symm.trans g2)
      rw [h7] at g3
      match j, n', g3 with
      | 0, 0, g3 => cases g3; unfold Exec.Writes at hw; rw [he0] at hw; simp [Exec.acc?, he0] at hw
      | 0, n + 1, g3 => simp at g3
      | j + 1, _, g3 => simp at g3
    obtain ⟨b, hb⟩ : ∃ b, W.H.ev a = .unit e0 b := by
      unfold Exec.issueOf at hu; split at hu
      · rename_i b hb; cases hu; exact ⟨b, hb⟩
      · cases hu
    obtain ⟨t', n', u', j', rc', b0, x', h18, h19, h20, h20', h21, h22, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
    have h23 := h20
    rw [he0] at h23
    cases h23
    obtain rfl := Option.some.inj (hr.symm.trans h18)
    rw [h7] at h19
    have h24' : sm k w.c o ∈ b0.fp := h21 ▸ (in_unit hb).1 hl
    have h25 : b0 = Access.signal (mb k (ld t.1 + ln t) (229728 + 8 * (n % 2))) (.mb 0 (-16)) u := by
      obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h19
      have g1 := List.mem_of_getElem? g1
      have g2 := List.mem_of_getElem? g2
      rw [List.mem_singleton.1 g1] at g2
      rcases List.mem_append.1 g2 with g2 | g2
      · exfalso
        obtain ⟨⟨l, y0⟩, g3, rfl⟩ := List.mem_map.1 g2
        have g4 := (List.of_mem_zip g3).1
        rw [h6] at g4
        obtain ⟨x0, g5, rfl⟩ := List.mem_map.1 g4
        obtain ⟨j0, g6, g7⟩ := List.mem_map.1 h24'
        rw [List.mem_range] at g5 g6
        have g8 := (sm_inj g7).2
        have := half_le (W.pc t i)
        omega
      · exact List.mem_singleton.1 g2
    rw [h25] at h24' h21 h22
    obtain ⟨g1, g2, g3⟩ := mem_mb.1 h24'
    have h10 : 229728 + 8 * (n % 2) = w.off := by
      have : w.off % 8 = 0 := by unfold TW.off; split <;> omega
      omega
    have hf := fillf (.inr (by omega))
    have h11 : n % 2 = w.s := by unfold TW.off at h10; rw [hf, ite_eq_left rfl] at h10; omega
    have hb' : b = Access.signal (mb k w.c w.off) (.mb 0 (-16)) u := by
      have := h22 _ _ _ rfl
      rcases b with ⟨fp, op⟩
      simp only at this h21
      rw [this, h21, g1, ← h10]; rfl
    refine ⟨n / 2, 1 + half (W.pc t i), hs, t, i, e0, hp, hil, ?_⟩
    rw [hf, ite_eq_left rfl]
    refine ⟨g1.symm, low_lane hil hp (.inr h1), by rw [hn]; omega, .inr ⟨rfl, h1, ?_⟩, ⟨_, _, h20⟩, .inr ⟨u, ?_⟩⟩
    · rw [h7] at h20'
      match u', h20' with
      | 0, h20' => rw [h20]; cases h20'; rfl
      | u' + 1, h20' => simp at h20'
    · rw [hb, hb', ite_eq_right (by omega)]
  simp only [ringW, List.mem_append] at hpc
  rcases hpc with ((h | h) | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact .inl (init 268 229728 1 1 (by decide) h)
    · exact .inl (init 271 229744 704 704 (by decide) h)
    · exact .inl (init 273 229736 1 1 (by decide) h)
    · exact .inl (init 275 229752 704 704 (by decide) h)
  · exact .inr (cons h)
  · exact .inr (arrs (fillA_mem.2 h))
  · exact .inr (sigs (fillS_mem.2 h))

end World
end Lachesis.MegaMoeEightGpus
