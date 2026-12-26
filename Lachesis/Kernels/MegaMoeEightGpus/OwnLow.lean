import Kernels.MegaMoeEightGpus.OwnLastL
import Kernels.MegaMoeEightGpus.OwnRows

/-! # Who uses the first 114,688 bytes of a block's array behind its last barrier but one -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring Iv

set_option maxRecDepth 100000

theorem x5803 : ∀ q < tlen, potOk (tab [(0, 5804, 0), (5804, 6483, 1), (6483, 6486, 0), (6487, 6502, 0)]) [(5803, 1)] q = true := tab_ok (by decide +kernel)
theorem late_special : ((List.range 679).all fun j => !special (line (5804 + j)).2 || Nat.beq (5804 + j) 5892 || Nat.beq (5804 + j) 6047) = true := by decide +kernel
theorem exits_plain : special (line 6486).2 = false ∧ roleAt 6502 = 0 := by decide +kernel
theorem lastUse_is : ∀ p ∈ lastUse, (p = 5892 ∨ p = 6047) ∨ ∃ δ ≤ 6656, (p, δ) ∈ lastLd := by
  have h : (lastUse.all fun p => Nat.beq p 5892 || Nat.beq p 6047 || lastLd.any fun x => Nat.beq x.1 p && Nat.ble x.2 6656) = true := by decide +kernel
  intro p hp
  have h1 := List.all_eq_true.1 h p hp
  simp only [Bool.or_eq_true, Nat.beq_eq] at h1
  refine h1.imp id fun h2 => ?_
  obtain ⟨x, h3, h4⟩ := List.any_eq_true.1 h2
  rw [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h4
  exact ⟨x.2, h4.2, by rw [← h4.1]; exact h3⟩
theorem lastLd_in : ∀ x ∈ lastLd, 6060 < x.1 ∧ x.1 < 6360 ∧ headOf x.1 = 6053 := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}

/-- A use of place `o` of block `c` in the last part, in record `i` of `t`, for round `n`: a copy in, or a load. -/
structure LateUse (W : World k C) (c o : Nat) (wr : Bool) (e : W.E) (t : Thread k) (i n : Nat) : Prop where
  cta : t.1.val = c
  lt : i < (W.runs t).length
  past : W.Past t i
  warp : 8 ≤ wp t
  low : lastAt (wp t) (n % 2) ≤ o
  high : o < lastAt (wp t) (n % 2) + 7168
  how : if wr then n = bringL W t i ∧ (W.pc t i = 5892 ∨ W.pc t i = 6047) ∧ ∃ e0 b, W.H.ev e0 = .own t (t, i) 0 (.issue .bulkMb) ∧ InSmem W c e e0 b ∧ ∃ r, b.op = .copy r ∧ ∃ n, W.H.rv r = .num n
    else n = trnL W t i ∧ (∃ δ, (W.pc t i, δ) ∈ lastLd) ∧ ∃ fp v, W.H.ev e = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩) ∧ sm k c o ∈ fp ∧ (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address fp = some 0

namespace World
/-- Past that barrier a thread is in the last part, or at its exit. -/
theorem late_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < 6503) (h : cnt (W.st t) 5803 i ≠ 0) : 5804 ≤ W.pc t i ∧ W.pc t i < 6483 ∨ W.pc t i = 6486 := by
  by_cases h5 : W.pc t i = 6486
  · exact .inr h5
  by_cases h6 : W.pc t i = 6502
  · have := role hi hp (by omega)
    rw [h6, exits_plain.2, Nat.zero_testBit] at this; cases this
  left
  by_contra hno
  have key : tab [(0, 5804, 0), (5804, 6483, 1), (6483, 6486, 0), (6487, 6502, 0)] (W.pc t i) = some (0 : Int) := by
    generalize W.pc t i = p at *
    by_cases a1 : p < 5804
    · simp only [tab, List.find?, show (Nat.ble 0 p && Nat.blt p 5804) = true from by rw [ble_dec, blt_dec]; simp [a1]]; rfl
    simp only [tab, List.find?, show (Nat.ble 0 p && Nat.blt p 5804) = false from by rw [ble_dec, blt_dec]; simp; omega, show (Nat.ble 5804 p && Nat.blt p 6483) = false from by rw [ble_dec, blt_dec]; simp; omega]
    by_cases a2 : p < 6486
    · rw [show (Nat.ble 6483 p && Nat.blt p 6486) = true from by rw [ble_dec, blt_dec]; simp; omega]; rfl
    · rw [show (Nat.ble 6483 p && Nat.blt p 6486) = false from by rw [ble_dec, blt_dec]; simp; omega, show (Nat.ble 6487 p && Nat.blt p 6502) = true from by rw [ble_dec, blt_dec]; simp; omega]; rfl
  have := (W.way t).pot x5803 hi.le (by change W.pc t i < tlen; unfold tlen; omega) key
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega

/-- **Who uses these bytes there.** -/
theorem late_use (TN : ToldAll W) (F : Fetched W) {e : W.E} {c o : Nat} {t : Thread k} {i : Nat} (hof : W.Of e t i) (hlate : cnt (W.st t) 5803 i ≠ 0) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm k c o)) (h2 : o < 114688) :
    ∃ wr n, LateUse W c o wr e t i n := by
  have hi := of_not_init hof
  have copy : ∀ {j : Nat} {e0 : W.E} {y : Ev Loc}, W.pc t i = 5892 ∨ W.pc t i = 6047 → W.H.ev e0 = .own t (t, i) j y → e0 = e ∨ W.H.issueOf e = some e0 → LateUse W c o true e t i (bringL W t i) := fun {j e0 y} hpc he0 hroot => by
    obtain ⟨rfl, rfl, -, r, w, u0, u1, g1, g2, g6, -⟩ := tail_events hpc he0 (valid_ev TN he0)
    have hil := ev_lt he0
    have hp := past_of he0
    have hw := W.tail_warp hil.le hp (by omega)
    rcases hroot with rfl | h3
    · unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · exact (bufRun_sm ((in_unit g1).1 hl)).elim
    · have hl := (in_unit g2).1 hl
      obtain ⟨rfl, h5, h6⟩ := Epi.mem_piece.1 hl
      refine ⟨rfl, hil, hp, hw, h5, h6, ?_⟩
      refine ⟨rfl, hpc, e0, _, he0, ⟨g2, ⟨_, _, _, _, he0, rfl, rfl⟩, .inl rfl, rfl, fun l hl => let ⟨p, _, h⟩ := List.mem_map.1 hl; ⟨_, h.symm⟩, List.ne_nil_of_mem hl⟩, r, rfl, fetched_num F W.set.gpu he0 g1 fun b hb => .inr ?_⟩
      have hs : At.size = 3699186432 := rfl
      obtain ⟨-, -, hh, -⟩ := half_is hil.le hp (by omega)
      have hR := (out_room W).2.2.2.2
      have h6 : copyAt W t i ≤ 6 := by rcases copyAt_is hil.le hp hpc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
      unfold resultAt; omega
    · obtain ⟨-, h5, -⟩ := mem_mb.1 ((in_unit hb).1 hl)
      have := (lastMb_ok (W.wp_lt t) hw (s := bringL W t i % 2) (Nat.mod_lt _ (by decide))).2.2.1
      omega
  rcases shut_ TN lowL (.inr ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_range.2 (by decide))), List.mem_append_left _ (List.mem_append_left _ (List.mem_range.2 (by decide)))⟩) (by decide) hl hi hm (Nat.zero_le o) h2 with ⟨t', i', hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  · obtain ⟨rfl, rfl⟩ := of_root he0 hroot hof
    have hpl : W.pc t i < 6503 := by
      rcases List.mem_append.1 hpc with h | h
      · rcases List.mem_append.1 h with h | h
        · have := List.mem_range.1 h; omega
        · have := lastUse_in _ h; omega
      · obtain ⟨q, h3, h4⟩ := List.mem_map.1 h; have := List.mem_range.1 h3; omega
    have hat := late_at hil hp hpl hlate
    have hpc : W.pc t i ∈ lastUse := by
      rcases List.mem_append.1 hpc with h | h
      · rcases List.mem_append.1 h with h | h
        · rw [List.mem_range] at h; omega
        · exact h
      · obtain ⟨q, h3, h4⟩ := List.mem_map.1 h; have := List.mem_range.1 h3; omega
    rcases lastUse_is _ hpc with h | ⟨δ, hδ, hx⟩
    · exact ⟨true, _, copy h he0 hroot⟩
    obtain ⟨ds, a, hln, hds, -, ha⟩ := last_loads _ hx
    have hrg := lastLd_in _ hx
    simp only at hln ha hrg
    have hw := W.tail_warp hil.le hp (by omega)
    have hw' := W.wp_lt t
    have hln' := ln_lt t
    have hr := List.getElem?_eq_getElem hil
    have hs : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
    have N0 := W.nx hr
    have hv := valid_ev TN he0
    obtain ⟨v, ls, u, pk, v1, v2, hrec, -⟩ := N0.rec_ld hln hv
    have v3 := val hil hp rfl (by omega) _ _ ha (fun h => by simp only [h _ (.head _)])
    rw [(slot_out hil.le hp (by omega)).1] at v3
    rcases hroot with rfl | hroot
    swap
    · exfalso
      obtain ⟨b, hb⟩ := issue_unit hroot
      obtain ⟨t', n', u', j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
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
    obtain ⟨⟨l, q⟩, hlq, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? g5)
    have hfp : sm k c o ∈ l := (in_own he0).1 hl
    obtain ⟨x, hxt, -, v', j', k1, k2, k3, -, k5⟩ := tap_ok W.set N0 hln (by rfl) (fp := l) (w := false) (.inl ⟨_, by rw [hrec]; exact .head _, _, List.mem_of_getElem? g5, rfl, by simp [Op.writes]⟩) hfp
    obtain rfl := List.mem_singleton.1 (show x ∈ [(⟨a, 4 * ds.length, false, false⟩ : Tp)] from hxt)
    simp only at k1 k2 k5
    have k5 := k5 trivial
    rw [show (W.st t i).val (env k t) a = _ from v3] at k1
    cases k1
    rw [hds] at k2
    rw [sa_adr, adr_def, adr_def, k5] at k3
    refine ⟨false, _, k5.symm, hil, hp, hw, ?_, ?_, ⟨rfl, ⟨δ, hx⟩, _, _, he0, hfp, ?_⟩⟩
    · omega
    · omega
    · obtain ⟨l1, l', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hfp)
      obtain ⟨j1, -, g8⟩ := mem_elems v2 (List.fst_mem_of_mem_zipIdx hlq) (.head _)
      obtain ⟨o1, -, -, rfl⟩ := W.set.own_inv t g8
      rw [sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _
  · obtain ⟨t', n, u, j, rc, b0, x, hr, h3, h4, h5, h6, h7, h8, h9, -⟩ := unit_pos hev (.inl ⟨_, by have := (in_unit hev).1 hl; rwa [sm_def] at this⟩)
    obtain ⟨rfl, rfl⟩ := of_unit hev h4 hof
    obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 h3
    have hil := (List.getElem?_eq_some_iff.1 hr).1
    have hp := past_of h4
    have hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := by have := valid_ev TN h4; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hr; exact this
    have hsp : special (line (W.pc t i)).2 = true := by
      by_contra hk
      have := unit_writes hr hv (by simpa using hk) (List.mem_of_getElem? h10) (List.mem_of_getElem? h11)
      rw [← h9, hbw] at this; cases this
    have hl65 : W.pc t i < 6503 := by
      refine (in_text ((W.way t).pc_lt hil) (g := (line (W.pc t i)).1) (i := (line (W.pc t i)).2) rfl (.inr hsp)).2
    rcases late_at hil hp hl65 hlate with hat | hat
    · have h12 := List.all_eq_true.1 late_special (W.pc t i - 5804) (List.mem_range.2 (by omega))
      rw [show 5804 + (W.pc t i - 5804) = W.pc t i by omega, hsp] at h12
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at h12
      exact ⟨true, _, copy h12 h4 (.inr (by simp [Exec.issueOf, hev]))⟩
    · rw [hat, exits_plain.1] at hsp; cases hsp
end World
end Lachesis.MegaMoeEightGpus
