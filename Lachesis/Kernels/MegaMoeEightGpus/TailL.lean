import Kernels.MegaMoeEightGpus.DataFirst
import Kernels.MegaMoeEightGpus.OwnFrom
import Kernels.MegaMoeEightGpus.OwnRec
import Kernels.MegaMoeEightGpus.OutCopy
import Kernels.MegaMoeEightGpus.TailS
import Kernels.MegaMoeEightGpus.DataRead
import Kernels.MegaMoeEightGpus.SlotP

/-! # What a lane loads of its round's copy

Each byte that a lane loads at 6066 to 6339 is the one that its warp's copy of the round has read among the results. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem lds_in : ∀ x ∈ lastLd, 6053 ≤ x.1 ∧ x.1 < 6360 ∧ x.2 ≤ 6656 ∧ x.2 % 16 = 0 := by decide +kernel
/-- Two bytes give a number of 16 bits. -/
theorem half_bytes {w u a : Nat} (ha : a < 2 ^ 16) (hu : u < 2) (h : ∀ b < 2, bits w (8 * (2 * u + b)) 8 = a / 256 ^ b % 256) : bits w (16 * u) 16 = a := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  simp only [bits] at *
  obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  all_goals (norm_num at h0 h1 ha ⊢; omega)

namespace World
/-- **The copy for round `n` of lane `t`'s warp** reads the byte `v` at byte `b` of its half of the row's result. -/
def RoundFinds (W : World k C) (t : Thread k) (n b v : Nat) : Prop :=
  ∀ (u : Thread k) (j : Nat) (e0 r : W.E) (u0 : Val), Mate u t → (W.pc u j = 5892 ∨ W.pc u j = 6047) → j < (W.runs u).length → W.Past u j → bringL W u j = n → W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb) →
    W.H.ev r = .unit e0 ⟨bufRun k k.r (resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2))) 7168, .read .weak (.feed .src) u0⟩ → (W.H.rv r).part 8 b = some v
/-- It reads a number. -/
def RoundNum (W : World k C) (t : Thread k) (n : Nat) : Prop :=
  ∀ (u : Thread k) (j : Nat) (e0 r : W.E) (u0 : Val), Mate u t → (W.pc u j = 5892 ∨ W.pc u j = 6047) → j < (W.runs u).length → W.Past u j → bringL W u j = n → W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb) →
    W.H.ev r = .unit e0 ⟨bufRun k k.r (resultAt (copyAt W u j) (W.ρ u j 164000 / 2) (7168 * (W.ρ u j 164000 % 2))) 7168, .read .weak (.feed .src) u0⟩ → ∃ n, W.H.rv r = .num n

/-- **A byte that a lane loads of its round's copy** is the one that the copy read. -/
theorem load_byte (F : Finished W) {t : Thread k} {m δ q b v : Nat} (hm : m < (W.runs t).length) (hp : W.Past t (m + 1)) (hL : (W.pc t m, δ) ∈ lastLd) (hq : q < 4) (hb : b < 4) (H : W.RoundFinds t (trnL W t m) (16 * ln t + δ + 4 * q + b) v) (HN : W.RoundNum t (trnL W t m)) :
    bits (W.ρ t (m + 1) (ans (W.pc t m) q)) (8 * b) 8 = v := by
  have hpi := hp.mono (Nat.le_succ m)
  obtain ⟨ds, a, l1, l2, l2', l3⟩ := last_loads _ hL
  have hr := lds_in _ hL
  dsimp only at hr l1 l3
  obtain ⟨e1, -⟩ := slot_out hm.le hpi (by omega)
  have hw8 := W.tail_warp hm.le hpi (by omega)
  have hw16 := W.wp_lt t
  have hln := ln_lt t
  have hs : trnL W t m % 2 < 2 := Nat.mod_lt _ (by decide)
  have va := val hm hpi rfl (by omega) _ _ l3 (fun h => by simp only [h _ (.head _)])
  rw [e1, sa_adr] at va
  have ok := lastAt_ok hw16 hw8 hs
  obtain ⟨o, ho⟩ : ∃ o, lastAt (wp t) (trnL W t m % 2) + 16 * ln t + δ = o := ⟨_, rfl⟩
  rw [ho] at va
  have hob : o + 16 ≤ 114688 ∧ o % 16 = 0 := by omega
  have hrc := List.getElem?_eq_getElem hm
  have N0 := W.nx hrc
  have hd : W.Done t m := hp m (Nat.lt_succ_self m)
  have hv := done_valid F.told hm (W.done_of F.runs _ _)
  obtain ⟨v0, ls, x, pk, g1, g2, g3, g4⟩ := N0.rec_ld l1 hv
  rw [va] at g1; cases g1
  rw [l2, elems_own W.set (by decide) (show o + 4 * 4 ≤ smBytes by unfold smBytes; omega) (by decide) (by omega) (by decide)] at g2
  cases g2
  -- the event
  obtain ⟨r, hrv⟩ := hd ((own_of (runs := W.X.all) hrc).2 (by rw [g3]; simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range hq, Option.map_some, Nat.zero_add]) : ownAt W.X.all t m 0 q = some (.acc ⟨piece k t.1 (o + 4 * q) 4, .read .weak .ret (x q)⟩))
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
  have lone : ∀ {c a n : Nat}, ∀ l ∈ piece k c a n, (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l := fun l hl => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl; infer_instance
  have hfp : W.H.fp r = piece k t.1 (o + 4 * q) 4 := fp_own_lone hrv lone
  have hval : W.H.rv r = x q := by simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
  -- whose write each byte is, and what it leaves
  have from_ : ∀ {w : W.E} {y : Nat}, y < 4 → W.H.rf w (sm k t.1 (o + 4 * q + y)) r → (∃ n, W.H.wv w = .num n) ∧ ∀ {v'}, W.RoundFinds t (trnL W t m) (16 * ln t + δ + 4 * q + y) v' → LeavesAt W.X w (sm k t.1 (o + 4 * q + y)) v' := fun {w y} hy h2 => by
    obtain ⟨u, j, e0, k1, k2, k3, k4, k5⟩ := last_from F.told F.fetched F.first hrv hL (by omega) h2
    obtain ⟨hw, -, hl1, -⟩ := W.ha.wf.rf_wf _ _ _ h2
    obtain ⟨-, -, -, r', w', u0, u1, c1, c2, c3, -⟩ := tail_events k2 k4 (done_valid F.told (ev_lt k4) (W.done_of F.runs _ _))
    obtain ⟨b', hb'⟩ := issue_unit k5
    have hww : w = w' := by
      rcases c3 hb' with rfl | rfl | rfl
      · simp [Exec.Writes, Exec.acc?, c1, Op.writes] at hw
      · rfl
      · exfalso
        have ok2 := lastMb_ok (W.wp_lt u) (W.tail_warp (ev_lt k4).le (past_of k4) (by omega)) (Nat.mod_lt (bringL W u j) (show 0 < 2 by decide))
        unfold Exec.In at hl1
        rw [fp_unit_lone hb' (fun l hl => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl; infer_instance)] at hl1
        obtain ⟨-, h5, -⟩ := mem_mb.1 hl1
        omega
    subst hww
    obtain ⟨n, hn⟩ := HN _ _ _ _ _ k1 k2 (ev_lt k4) (past_of k4) k3 k4 c1
    refine ⟨⟨n, (copy_part c2).trans hn⟩, fun {v'} Hy => ⟨hw, hl1, fun p hp => ?_⟩⟩
    have k6 := Hy _ _ _ _ _ k1 k2 (ev_lt k4) (past_of k4) k3 k4 c1
    rw [fp_unit_lone c2 lone] at hp
    dsimp only at hp
    obtain ⟨z, h5, h6⟩ : ∃ z < 7168, p = z ∧ sm k u.1 (lastAt (wp u) (bringL W u j % 2) + z) = sm k t.1 (o + 4 * q + y) := by
      unfold piece at hp
      rw [List.getElem?_map] at hp
      obtain ⟨z, h5, h6⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨h7, h8⟩ := List.getElem?_eq_some_iff.1 h5
      rw [List.getElem_range] at h8
      exact ⟨z, by rw [← h8]; simpa using h7, h8, h6⟩
    obtain ⟨-, h7⟩ := sm_inj h6.2
    rw [k1.2, k3] at h7
    rw [copy_part c2, h6.1, show z = 16 * ln t + δ + 4 * q + y by omega]; exact k6
  have num : ∃ n, W.H.rv r = .num n := (W.ha.wf.rv_wf r hrd).number fun w l hrf => by
    obtain ⟨-, -, -, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
    unfold Exec.In at hl2; rw [hfp] at hl2
    obtain ⟨y, y1, rfl⟩ := List.mem_map.1 hl2
    rw [List.mem_range] at y1
    obtain ⟨n, hn⟩ := (from_ y1 hrf).1
    rw [hn]; rfl
  have hat : (W.H.fp r)[b]? = some (sm k t.1 (o + 4 * q + b)) := by rw [hfp]; unfold piece; rw [List.getElem?_map, List.getElem?_range hb]; rfl
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd (List.mem_of_getElem? hat)
  have k12 := get_part hrf ((from_ hb hrf).2 H) (by rw [(home_sm W t.1 _).2]; rfl) num hat
  -- the register
  obtain ⟨n, hn⟩ := num
  rw [hn] at k12
  obtain ⟨dq, hdq⟩ : ∃ dq, ds[q]? = some dq := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have h9 : (W.st t (m + 1)).regs dq = some ((x q).loaded 4 (pk q)) := by
    rw [g4]
    have := load_regs (fun j => (x j).loaded 4 (pk j)) ds 0 (W.st t m) l2' q dq hdq
    rwa [Nat.zero_add] at this
  rw [ans_is W hm (by unfold ans; omega) (by unfold ans; omega), l1, show ans (W.pc t m) q - ans (W.pc t m) 0 = q by unfold ans; omega]
  change bits (((ds[q]?).bind (W.st t (m + 1)).regs).getD 0) _ _ = v
  rw [hdq, Option.bind_some, h9, ← hval, hn]
  simp only [Option.getD_some, Val.loaded]
  simp only [Val.part, Option.some.injEq] at k12
  rw [← k12]
  simp only [bits]
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  all_goals (norm_num; try omega)

/-- **A number that a round's end has in its word** is the copy's: its two bytes among the results. -/
theorem load_num (F : Finished W) {t : Thread k} {i z a : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6365) (hz : z < 112) (ha : a < 2 ^ 16)
    (H : ∀ b < 2, W.RoundFinds t (trnL W t i - 1) (512 * (z / 8) + 16 * ln t + 2 * (z % 8) + b) (a / 256 ^ b % 256)) (HN : W.RoundNum t (trnL W t i - 1)) : bits (W.ρ t i (halfW z)) (16 * (z % 2)) 16 = a := by
  have T := W.way t
  have hln := ln_lt t
  obtain ⟨n, hn, hz'⟩ : ∃ n < 14, z / 8 = n := ⟨z / 8, by omega, rfl⟩
  have hhead := tail_heads.1
  obtain ⟨m0, m1, m2, m3⟩ := T.at_ (p := 6365) (q := 6066 + 21 * n) hi.le hpc (by decide) (by rw [hhead]; omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, i - (6365 - (6066 + 21 * n)) = m := ⟨_, rfl⟩
  rw [hm] at m1 m2 m3
  have m1 : W.pc t m = 6066 + 21 * n := m1
  have hst : ∀ x, m ≤ x → x ≤ i → W.pc t x = 6365 - (i - x) := fun x a b => by
    have := (T.stretch hi.le hpc (by decide)).2 (i - x) (by rw [hhead]; omega)
    rwa [show i - (i - x) = x by omega] at this
  have him : m + 299 - 21 * n = i := by omega
  -- the round's end lies between
  have c1 : trnL W t i = trnL W t m + 1 := by
    have h1 : W.pc t (i - 4) = 6361 := by rw [hst _ (by omega) (by omega)]; omega
    have h2 : cnt (W.st t) 6361 m = cnt (W.st t) 6361 (i - 4) := T.cnt_same (by omega) fun x a b => by have := hst x a (by omega); change W.pc t x ≠ _; omega
    have h3 : cnt (W.st t) 6361 (i - 4 + 1) = cnt (W.st t) 6361 (i - 4) + 1 := by simp only [cnt, show (W.st t (i - 4)).pc = 6361 from h1, ite_true]
    have h4 : cnt (W.st t) 6361 (i - 4 + 1) = cnt (W.st t) 6361 i := T.cnt_same (by omega) fun x a b => by have := hst x (by omega) (by omega); change W.pc t x ≠ _; omega
    unfold trnL; omega
  rw [c1, Nat.add_sub_cancel] at H HN
  have e : W.ρ t i (halfW z) = W.ρ t (m + 1) (ans (W.pc t m) (z / 2 % 4)) := by
    unfold halfW
    rw [hz', m1]
    exact T.hold_ans (by omega) (by unfold len; omega) (by omega) hi.le fun x a b => by have := hst x (by omega) (by omega); change W.pc t x ≠ _; omega
  have hL : (W.pc t m, 512 * n) ∈ lastLd := by rw [m1]; exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩
  rw [e]
  refine half_bytes ha (Nat.mod_lt _ (by decide)) fun b hb => ?_
  refine load_byte F (δ := 512 * n) m2 (hp.mono (by omega)) hL (Nat.mod_lt _ (by decide)) (by omega) ?_ HN
  have := H b hb
  have e2 : 512 * (z / 8) + 16 * ln t + 2 * (z % 8) + b = 16 * ln t + 512 * n + 4 * (z / 2 % 4) + (2 * (z % 2) + b) := by omega
  rw [e2] at this; exact this
end World
end Lachesis.MegaMoeEightGpus
