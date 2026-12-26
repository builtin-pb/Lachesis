import Kernels.MegaMoe.OwnLowT
import Kernels.MegaMoe.OwnShutG
import Kernels.MegaMoe.OwnLastL
import Kernels.MegaMoe.OwnRows

/-! # Who uses the first 65,536 bytes of a block's array behind its last barrier but one -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem late_special : ((List.range 442).all fun j => !special (line (5431 + j)).2 || Nat.beq (5431 + j) 5507 || Nat.beq (5431 + j) 5613) = true := by decide +kernel
theorem exits_plain : special (line 5923).2 = false ∧ special (line 5929).2 = false := ⟨rfl, rfl⟩

/-- A use of place `o` of block `c` by the last copy, in record `i` of `t`: the copy in, or a load. -/
structure LateUse (W : World k d C) (c o : Nat) (wr : Bool) (e : W.E) (t : Thread k) (i : Nat) : Prop where
  cta : t.1.val = c
  lt : i < (W.runs t).length
  past : W.Past t i
  warp : 8 ≤ wp t
  low : lastAt (wp t) (trnL W t i % 2) ≤ o
  high : o < lastAt (wp t) (trnL W t i % 2) + 4096
  how : if wr then W.pc t i = 5507 ∧ ∃ e0 b, W.H.ev e0 = .own t (t, i) 0 (.issue .bulkMb) ∧ InSmem W c e e0 b ∧ ∃ r, b.op = .copy r ∧ ∃ n, W.H.rv r = .num n
    else (∃ δ ≤ 3584, (W.pc t i, δ) ∈ lastLd) ∧ ∃ fp v, W.H.ev e = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩)

namespace World
/-- Past that barrier a thread is in the last part, or at its exit. -/
theorem late_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : cnt (W.st t) 5430 i ≠ 0) : 5431 ≤ W.pc t i ∧ W.pc t i < 5873 ∨ W.pc t i = 5923 ∨ W.pc t i = 5929 := by
  have hl : W.pc t i < 5930 := (W.way t).pc_lt hi
  by_cases h5 : W.pc t i = 5923
  · exact .inr (.inl h5)
  by_cases h6 : W.pc t i = 5929
  · exact .inr (.inr h6)
  left
  by_contra hno
  have key : ∀ p < 5930, ¬(5431 ≤ p ∧ p < 5873) → p ≠ 5923 → p ≠ 5929 → tab [(0, 5431, 0), (5431, 5873, 1), (5873, 5923, 0), (5924, 5929, 0)] p = some (0 : Int) := fun p h1 h2 h3 h4 => by
    by_cases a1 : p < 5431
    · simp only [tab, List.find?, show (Nat.ble 0 p && Nat.blt p 5431) = true from by rw [ble_dec, blt_dec]; simp [a1]]; rfl
    by_cases a2 : p < 5923
    · simp only [tab, List.find?, show (Nat.ble 0 p && Nat.blt p 5431) = false from by rw [ble_dec, blt_dec]; simp; omega, show (Nat.ble 5431 p && Nat.blt p 5873) = false from by rw [ble_dec, blt_dec]; simp; omega,
        show (Nat.ble 5873 p && Nat.blt p 5923) = true from by rw [ble_dec, blt_dec]; simp; omega]; rfl
    · simp only [tab, List.find?, show (Nat.ble 0 p && Nat.blt p 5431) = false from by rw [ble_dec, blt_dec]; simp; omega, show (Nat.ble 5431 p && Nat.blt p 5873) = false from by rw [ble_dec, blt_dec]; simp; omega,
        show (Nat.ble 5873 p && Nat.blt p 5923) = false from by rw [ble_dec, blt_dec]; simp; omega, show (Nat.ble 5924 p && Nat.blt p 5929) = true from by rw [ble_dec, blt_dec]; simp; omega]; rfl
  have := (W.way t).pot x5430 hi.le ((W.way t).pc_lt hi) (key _ hl hno h5 h6)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega

/-- Uses of a copy's source find numbers, as the results are safe. -/
theorem result_num (R : SafeBuf W 300532992 371311872) {r e0 : W.E} {b : Access Loc W.E .unit} (hev : W.H.ev r = .unit e0 b) (hr : W.H.Reads r) (ho : W.H.obj r = false) (h : ∀ l ∈ b.fp, ResultAt k l) : ∃ n, W.H.rv r = .num n :=
  (W.ha.wf.rv_wf r hr).number fun w l hrf => by
    obtain ⟨hw, -, hwl, hrl⟩ := W.ha.wf.rf_wf w l r hrf
    obtain ⟨o, h1, h2, h3⟩ := h l (by unfold Exec.In Exec.fp at hrl; rw [hev] at hrl; exact hrl)
    rcases (R o l h1 h2 h3).feed hr hr.not_init ho hrl hw hwl with ⟨n, h4⟩ | h4 | ⟨x, h4, h5, h6, h7, h8⟩
    · rw [h4]; rfl
    · exact absurd h4 (W.ha.not_cause_rf hrf)
    · exact (W.ha.no_read_overwritten hrf h4 h5 (by rintro rfl; exact W.ha.wf.co_irrefl _ h6) h7 h8 h6).elim

/-- **Who uses these bytes there.** -/
theorem late_use {N : Nat → Nat} (TN : Totals W N) (R : SafeBuf W 300532992 371311872) {e : W.E} {c o : Nat} {t : Thread k} {i : Nat} (hof : W.Of e t i) (hlate : cnt (W.st t) 5430 i ≠ 0) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm c o)) (h2 : o < 65536) :
    ∃ wr, LateUse W c o wr e t i := by
  have inl : ∀ {fp : List Loc}, W.H.fp e = fp → sm c o ∈ fp := fun h => h ▸ hl
  have copy : ∀ {j : Nat} {e0 : W.E} {y : Ev Loc}, W.pc t i = 5507 → W.H.ev e0 = .own t (t, i) j y → e0 = e ∨ W.H.issueOf e = some e0 → LateUse W c o true e t i := fun {j e0 y} hpc he0 hroot => by
    obtain ⟨rfl, rfl, -, ls, ld, r, w, u0, u1, g1, g2, g3, g4, g5, g6, -⟩ := last_events TN hpc he0
    have hw := tail_warp (ev_lt he0) (past_of he0) (by omega)
    rcases hroot with rfl | h3
    · unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · obtain ⟨o', -, -, h4⟩ := g3 _ (inl (by unfold Exec.fp; rw [g1]))
      obtain ⟨_, _, _, _, _, h5⟩ := allocLoc_byte h4
      rw [sm_def] at h5; cases h5
    · obtain ⟨o', h4, h5, h6⟩ := g4 _ (inl (by unfold Exec.fp; rw [g2]))
      obtain ⟨rfl, rfl⟩ := sm_inj h4
      refine ⟨rfl, ev_lt he0, past_of he0, hw, h5, h6, ?_⟩
      exact ⟨hpc, e0, _, he0, ⟨g2, ⟨_, _, _, _, he0, rfl, rfl⟩, .inl rfl, rfl, fun l hl => let ⟨o', h, _⟩ := g4 l hl; ⟨o', h⟩, List.ne_nil_of_mem (g5 _ h5 h6)⟩, r, rfl,
        result_num R g1 (by simp [Exec.Reads, Exec.acc?, g1, Op.reads]) (by simp [Exec.obj, Exec.acc?, g1, Op.obj]) g3⟩
    · obtain ⟨-, h5, -⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [hb]; rfl))
      have := (lastMb_ok (W.wp_lt t) hw (s := trnL W t i % 2) (Nat.mod_lt _ (by decide))).2.2.1
      omega
  rcases shut_all TN lowL ⟨List.mem_append_left _ (List.mem_range.2 (by decide)), List.mem_append_left _ (List.mem_range.2 (by decide))⟩ (by decide) hl hi hm (Nat.zero_le o) h2 with ⟨t', i', hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  · obtain ⟨rfl, rfl⟩ : t = t' ∧ i = i' := by
      rcases hroot with rfl | hroot
      · obtain ⟨i0, j', y', h3, h4 | h4⟩ := hof
        · rw [← h4, he0] at h3; cases h3; exact ⟨rfl, rfl⟩
        · simp [Exec.issueOf, he0] at h4
      · obtain ⟨b, hb⟩ := issue_unit hroot
        exact of_unit hb he0 hof
    have hat := late_at hil hlate
    have hpc : W.pc t i ∈ lastUse := by
      rcases List.mem_append.1 hpc with h | h
      · rw [List.mem_range] at h; omega
      · exact h
    rcases lastUse_is _ hpc with h | h | ⟨δ, hδ, hx⟩
    · exact ⟨true, copy h he0 hroot⟩
    · exact ((late_done i hil.le hp).2.2 (by omega)).elim
    obtain ⟨ds, a, hln, hds, ha⟩ := lastLd_line hx
    have hrg : 5582 ≤ W.pc t i ∧ W.pc t i < 5802 := (by decide : ∀ x ∈ lastLd, 5582 ≤ x.1 ∧ x.1 < 5802) _ hx
    have hw := tail_warp hil hp (by omega)
    have hw' := W.wp_lt t
    have hln' := ln_lt t
    have hr := List.getElem?_eq_getElem hil
    have hs : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
    have N0 := W.nx hr
    have hv := valid_ev TN he0
    obtain ⟨v, ls, u, pk, v1, v2, hrec, -⟩ := N0.rec_ld hln hv
    have v3 := val hil hp rfl (by omega) _ _ ha (fun h => by simp only [h _ (.head _)])
    rw [(slot_out hil hp hrg).1] at v3
    rcases hroot with rfl | hroot
    swap
    · exfalso
      obtain ⟨b, hb⟩ := issue_unit hroot
      obtain ⟨t', n', u', j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb
      rw [he0] at g3; cases g3
      rw [hr, hrec] at g1; cases g1
      simp at g2
    obtain ⟨i1, n, rc, g1, g2, g3⟩ := own_pos he0
    cases g1
    rw [hr, hrec] at g2; cases g2
    obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
    obtain rfl : j = 0 := by
      match j, g4 with
      | 0, _ => rfl
      | j + 1, g4 => simp at g4
    simp only [List.getElem?_cons_zero, Option.some.injEq] at g4
    subst g4
    obtain ⟨⟨l, q⟩, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? g5)
    have hfp : sm c o ∈ l := inl (by unfold Exec.fp; rw [he0]; rfl)
    obtain ⟨x, hxt, -, v', j', k1, k2, k3, -, k5⟩ := tap_ok W.set N0 hln (by rfl) (fp := l) (w := false) (.inl ⟨_, by rw [hrec]; exact .head _, _, List.mem_of_getElem? g5, rfl, by simp [Op.writes]⟩) hfp
    obtain rfl := List.mem_singleton.1 (show x ∈ [(⟨a, 4 * ds.length, false, false⟩ : Tp)] from hxt)
    simp only at k1 k2 k5
    have k5 := k5 trivial
    rw [show (W.st t i).val (env k d t) a = _ from v3] at k1
    cases k1
    rw [hds] at k2
    rw [sa_adr, adr_def, adr_def, k5] at k3
    refine ⟨false, k5.symm, hil, hp, hw, ?_, ?_, ⟨⟨δ, hδ, hx⟩, _, _, he0⟩⟩ <;> unfold lastAt at * <;> omega
  · obtain ⟨t', n, u, j, rc, b0, x, hr, h3, h4, h5, h6, h7, h8, h9, -⟩ := unit_pos hev
    obtain ⟨rfl, rfl⟩ := of_unit hev h4 hof
    obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 h3
    have hil := (List.getElem?_eq_some_iff.1 hr).1
    have hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) := by have := valid_ev TN h4; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hr; exact this
    have hsp : special (line (W.pc t i)).2 = true := by
      by_contra hk
      have := unit_writes hr hv (by simpa using hk) (List.mem_of_getElem? h10) (List.mem_of_getElem? h11)
      rw [← h9, hbw] at this; cases this
    rcases late_at hil hlate with hat | hat
    · have h12 := List.all_eq_true.1 late_special (W.pc t i - 5431) (List.mem_range.2 (by omega))
      rw [show 5431 + (W.pc t i - 5431) = W.pc t i by omega, hsp] at h12
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at h12
      rcases h12 with h | h
      · exact ⟨true, copy h h4 (.inr (by simp [Exec.issueOf, hev]))⟩
      · exact ((late_done i hil.le (past_of h4)).2.2 (by omega)).elim
    · rcases hat with hat | hat <;> rw [hat] at hsp
      · rw [exits_plain.1] at hsp; cases hsp
      · rw [exits_plain.2] at hsp; cases hsp
end World
end Lachesis.MegaMoe
