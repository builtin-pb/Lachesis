import Kernels.MegaMoeEightGpus.Slot
import Kernels.MegaMoeEightGpus.SlotA

/-! # The slot's writers in order, and what a lane reads -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem cnt_same {st : Nat → State} {K i j : Nat} (hij : i ≤ j) (h : ∀ m, i ≤ m → m < j → (st m).pc ≠ K) : cnt st K j = cnt st K i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h1 : i = j + 1
    · rw [h1]
    · simp only [cnt]; rw [ite_eq_right (h j (by omega) (by omega)), ih (by omega) fun m h2 h3 => h m h2 (by omega), Nat.add_zero]

namespace World

/-- A loop's fence and its lines; between the wait and the arrival the arrivals are one behind. -/
theorem fen_lines : ∀ L ∈ [laL, lbL, mmL, reL, epL], (Nat.ble (headOf L.A) (fen L) && Nat.blt L.K (fen L) && Nat.blt (fen L) L.A && Nat.blt L.A tlen && decide (line (fen L) = (none, .fence (.restricted (.sharedCta false)))) &&
    (List.range (L.A - L.K)).all fun j => decide (tab L.lA (L.K + j) = some (-1)) && decide (tab L.lK (L.K + j) = some (if j = 0 then -1 else 0))) = true := by decide +kernel
theorem lp_mem (t : Thread k) : lp t ∈ [laL, lbL, mmL, reL, epL] := lp_ok t (fun L => L ∈ [laL, lbL, mmL, reL, epL]) (by simp)
theorem fen_ok (t : Thread k) : headOf (lp t).A ≤ fen (lp t) ∧ (lp t).K < fen (lp t) ∧ fen (lp t) < (lp t).A ∧ (lp t).A < tlen ∧ line (fen (lp t)) = (none, .fence (.restricted (.sharedCta false))) := by
  have := fen_lines _ (lp_mem t)
  rw [Bool.and_eq_true] at this
  simpa only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, and_assoc] using this.1
theorem behind_K {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h1 : (lp t).K ≤ W.pc t i) (h2 : W.pc t i < (lp t).A) : cnt (W.st t) (lp t).A i + (if W.pc t i = (lp t).K then 0 else 1) = rnd W t i := by
  have h := fen_lines _ (lp_mem t)
  rw [Bool.and_eq_true] at h
  have h3 := List.all_eq_true.1 h.2 (W.pc t i - (lp t).K) (List.mem_range.2 (by omega))
  rw [show (lp t).K + (W.pc t i - (lp t).K) = W.pc t i by omega, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h3
  have hl : (W.st t i).pc < tlen := lt_trans h2 (fen_ok t).2.2.2.1
  have hA := (W.way t).pot (lp2 t).hA hi hl h3.1
  have hB := (W.way t).pot (lp1 t).hK hi hl h3.2
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hA hB
  change _ = cnt (W.st t) (lp t).K i
  by_cases hk : W.pc t i = (lp t).K
  · rw [ite_eq_left (by omega)] at hB; rw [ite_eq_left hk]; omega
  · rw [ite_eq_right (by omega)] at hB; rw [ite_eq_right hk]; omega

/-- **A round hands the slot on**: what a lane does before its fence, in the round, comes before what the scheduler issues for the slot in any later round. -/
theorem turn {t u : Thread k} {c n1 n2 i j iu : Nat} {e1 i0 x : W.E} {y : Ev Loc} (hcon : Con t) (htc : t.1.val = c) (h1 : W.H.ev e1 = .own t (t, i) j y) (hte : W.H.tcgen05 e1 = false) (hr1 : ((lp t).K < W.pc t i ∧ W.pc t i < fen (lp t) ∧ rnd W t i = n1 + 1) ∨ W.pc t i = (lp t).K ∧ rnd W t i = n1)
    (hu : u.1.val = ld c) (h2 : W.H.ev i0 = .own u (u, iu) 0 (.issue .elem)) (hiu : iu < (W.runs u).length) (hpu : fillS (W.pc u iu) = true) (hn2 : W.tn u iu = n2) (hlt : n1 + 2 ≤ n2) (hx : W.H.IsMemOp x) (hxl : ∀ l, W.H.In x l → ∃ o, l = sm k c o) : W.H.Along x e1 i0 := by
  obtain ⟨jq, q2, v2, g1, g2, g3, g4⟩ := sc_there h2 (n := n1 + 2) (by
    rcases Nat.lt_or_ge (n1 + 2) n2 with h | h
    · exact .inl (by omega)
    · exact .inr ⟨by omega, behind_fill (.inr hpu)⟩)
  have hw : (taskP W).wait ⟨false, ld c, n1 % 2⟩ (n1 / 2 + 1) q2 := wait_free.2 ⟨by omega, u, jq, n1 + 2, v2, by omega, hu, by omega, .inl ⟨g2, g3⟩, by omega, by
    rw [g4, hu, show (n1 + 2) % 2 = n1 % 2 by omega, show (n1 + 2) / 2 = n1 / 2 + 1 by omega]⟩
  obtain ⟨ia, a, v, k1, k2, k3, k4, -, k5⟩ := heard_free hw (Nat.lt_succ_self _) hcon (by rw [htc])
  obtain ⟨f1, f2, f3, f5, f4⟩ := fen_ok t
  have hpa := past_of k4
  have T := W.way t
  have hli : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos h1; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hAl : (lp t).A < len := by rw [← k2]; exact T.pc_lt k1
  -- the fence
  obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := fen (lp t)) k1.le k2 hAl (by omega) f3
  obtain ⟨ef, hef⟩ := fence_there k4 (i1 := ia - ((lp t).A - fen (lp t))) (by omega) ((congrArg line m2).trans f4)
  -- both are of one round
  have hle : i < ia - ((lp t).A - fen (lp t)) := by
    have hK : (lp t).K ≤ W.pc t i ∧ W.pc t i < fen (lp t) ∧ cnt (W.st t) (lp t).A i ≤ n1 := by
      rcases hr1 with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
      · have := behind_K hli.le h3.le (by omega)
        rw [ite_eq_right (by omega)] at this; exact ⟨h3.le, h4, by omega⟩
      · have := behind_K hli.le h3.ge (by omega)
        rw [ite_eq_left h3] at this; exact ⟨h3.ge, by omega, by omega⟩
    by_contra hge
    rcases Nat.lt_or_ge ia i with h3 | h3
    · have h4 : cnt (W.st t) (lp t).A (ia + 1) = cnt (W.st t) (lp t).A ia + 1 := by
        simp only [cnt]; rw [ite_eq_left (show (W.st t ia).pc = _ from k2)]
      have h5 := T.cnt_mono (K := (lp t).A) (show ia + 1 ≤ i by omega)
      omega
    · have h6 : i ≠ ia := by rintro rfl; omega
      obtain ⟨-, g5, -, -⟩ := T.at_ (q := (lp t).A - (ia - i)) k1.le k2 hAl (by omega) (by omega)
      rw [show ia - ((lp t).A - ((lp t).A - (ia - i))) = i by omega] at g5
      have g5 : W.pc t i = _ := g5
      omega
  -- the scheduler's fence
  have hq0 : W.pc u jq + 1 < 6503 ∧ W.pc u jq < 6503 ∧ line (W.pc u jq + 1) = (none, .fence (.restricted (.sharedCluster false))) ∧ fillS (W.pc u jq + 1) = false ∧ Warp.succs (W.pc u jq) (line (W.pc u jq)).1 (line (W.pc u jq)).2 = [W.pc u jq + 1] :=
    (by decide +kernel : ∀ p ∈ schedWaits, p + 1 < 6503 ∧ p < 6503 ∧ line (p + 1) = (none, .fence (.restricted (.sharedCluster false))) ∧ fillS (p + 1) = false ∧ Warp.succs p (line p).1 (line p).2 = [p + 1]) _ g2
  have hq1 : W.pc u (jq + 1) = W.pc u jq + 1 := by
    rcases (W.way u).goes (i := jq) (by omega) with h | ⟨h, -⟩
    · have := (W.way u).pc_in (i := jq + 1) (by omega); omega
    · exact List.mem_singleton.1 (hq0.2.2.2.2 ▸ h)
  have hq2 : jq + 1 < iu := by
    refine lt_of_le_of_ne (by omega) fun h => ?_
    rw [h] at hq1; rw [hq1, hq0.2.2.2.1] at hpu; cases hpu
  obtain ⟨eg, heg⟩ := fence_there h2 hq2 ((congrArg line hq1).trans hq0.2.2.1)
  have hcl : W.H.cluOf eg = (k.κ.val, ld c) := by rw [clu_own heg, hu, show ld (ld c) = ld c by unfold ld; omega]
  have hcl1 : W.H.cluOf ef = (k.κ.val, ld c) := by rw [clu_own hef, htc]
  have hclu : W.H.clu (k.κ.val, c) = (k.κ.val, ld c) := by rw [← htc, ← cta_own h1]; exact clu_own h1
  have hsy : W.H.Sync ef eg := by
    refine ⟨.inr ⟨a, q2, ⟨by simp [Exec.rel, hef], .inr ⟨by simp [Exec.strong, Exec.scope?, Exec.acc?, k4, Op.scope?], .inl ⟨po hef k4 (.inl (by omega)), .inl (by simp [Exec.Writes, Exec.acc?, hef])⟩⟩⟩, k5,
      ⟨⟨_, Option.mem_def.2 (by simp [Exec.acc?, g4]; rfl), rfl, fun _ => rfl⟩, by simp [Exec.acq, heg], .inr ⟨by simp [Exec.strong, Exec.scope?, Exec.acc?, g4, Op.scope?], po g4 heg (.inl (Nat.lt_succ_self _)), .inl (by simp [Exec.Reads, Exec.acc?, heg])⟩⟩⟩, ⟨.inr ⟨?_, ?_⟩, by simp [Exec.proxy, hef, heg], fun h => ?_⟩, ?_⟩
    · simp [Exec.ScopeIncludes, Exec.scope?, hef, hcl, hcl1]
    · simp [Exec.ScopeIncludes, Exec.scope?, heg, hcl, hcl1]
    · rcases h with h | h <;> simp [Exec.Reads, Exec.Writes, Exec.acc?, hef] at h
    · rintro rfl; rw [hef] at heg; injection heg with _ _ _ e4; cases e4
  have r1 : W.H.Restricts ef x := by
    unfold Exec.Restricts; rw [hef]
    refine ⟨hx, fun l hl => ?_⟩
    obtain ⟨o, rfl⟩ := hxl l hl
    obtain ⟨z1, z2⟩ := home_sm W c o
    exact ⟨z2, by rw [z1, cta_own hef, htc]⟩
  have r2 : W.H.Restricts eg x := by
    unfold Exec.Restricts; rw [heg]
    refine ⟨hx, fun l hl => ?_⟩
    obtain ⟨o, rfl⟩ := hxl l hl
    obtain ⟨z1, z2⟩ := home_sm W c o
    exact ⟨z2, by rw [z1, hcl, hclu]⟩
  refine .tail (.tail (.single (.inl ?_)) (.inr (.inl ⟨hsy, r1, r2⟩))) (.inl ?_)
  · exact CausalPo.ordinary (po h1 hef (.inl hle)) hte (by simp [Exec.tcgen05, hef])
  · exact CausalPo.ordinary (po heg h2 (.inl hq2)) (by simp [Exec.tcgen05, heg]) (by simp [Exec.tcgen05, h2, AsyncOp.tcgen05, AsyncOp.committed])

/-- Every write to a slot is of some round's task. -/
theorem slot_of {w : W.E} {c o : Nat} (hl : W.H.In w (sm k c o)) (hi : ¬W.H.IsInit w) (hw : W.H.Writes w) (h1 : 229376 ≤ o) (h2 : o < 229440) : ∃ n x, x < 8 ∧ W.SlotW c n x w := by
  obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j, y, he0, hroot⟩, hld, hpc, h24, hil⟩ := slot_write hl hi hw h1 h2
  have hS : fillS (W.pc t i) = true := fillS_mem.2 hpc
  obtain ⟨ls, ys, v, h6, ⟨a, xs, mb', hln, -, h7⟩, h8⟩ := sc_sig hil hS hp hr hv
  generalize h5 : W.tn t i = n at h6 h8
  rcases hroot with rfl | hu
  · exfalso
    obtain ⟨i', n', rc', g1, g2, g3⟩ := own_pos he0
    cases g1
    obtain rfl := Option.some.inj (hr.symm.trans g2)
    rw [h8] at g3
    match j, n', g3 with
    | 0, 0, g3 => cases g3; unfold Exec.Writes at hw; rw [he0] at hw; simp [Exec.acc?, he0] at hw
    | 0, n + 1, g3 => simp at g3
    | j + 1, _, g3 => simp at g3
  obtain ⟨b, hb⟩ : ∃ b, W.H.ev w = .unit e0 b := by
    unfold Exec.issueOf at hu; split at hu
    · rename_i b hb; cases hu; exact ⟨b, hb⟩
    · cases hu
  obtain ⟨t', n', u', j', rc', b0, x', h18, h19, h20, h20', h21, -, -, -, -, h22⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
  have h23 := h20
  rw [he0] at h23
  cases h23
  obtain rfl := Option.some.inj (hr.symm.trans h18)
  rw [h8] at h19 h20'
  have h24' : sm k c o ∈ b0.fp := h21 ▸ (in_unit hb).1 hl
  obtain ⟨w1, r1⟩ := at_sched hil hp (fills_sched (.inr hS))
  have hhalf := half_le (W.pc t i)
  match u', h19, h20' with
  | 0, h19, h20' =>
    cases h20'
    simp only [List.getElem?_cons_zero, Option.bind_some] at h19
    by_cases hj : j' < (ls.zip ys).length
    · rw [List.getElem?_append_left (by rw [List.length_map]; exact hj), List.getElem?_map] at h19
      obtain ⟨⟨l, y⟩, g3, rfl⟩ := Option.map_eq_some_iff.1 h19
      obtain ⟨g4, g4'⟩ := List.getElem?_zip_eq_some.1 g3
      simp only at g4 g4'
      rw [h6, List.getElem?_map] at g4
      obtain ⟨x0, g5, rfl⟩ := Option.map_eq_some_iff.1 g4
      obtain ⟨g6, g7⟩ := List.getElem?_eq_some_iff.1 g5
      rw [List.getElem_range] at g7
      rw [List.length_range] at g6
      subst g7
      have hfp : (List.range 4).map (fun j => sm k (ld t.1 + ln t) (229376 + 16 * half (W.pc t i) + 32 * (n % 2) + (j' * 4 + j))) = slot4 k (ld t.1 + ln t) (n % 2) (4 * half (W.pc t i) + j') := by
        unfold slot4; refine List.map_congr_left fun j _ => ?_; congr 1; omega
      have hop : b.op = .write .weak (y % 2 ^ 32) := (h22 _ _).1 rfl
      rw [hfp] at h21 h24'
      obtain ⟨rfl, -⟩ := mem_slot4.1 h24'
      obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h7
      have hb0 := hget j'
      rw [g4'] at hb0
      obtain ⟨b1, hb1, hb2⟩ := Option.bind_eq_some_iff.1 hb0
      refine ⟨n, 4 * half (W.pc t i) + j', by omega, t, i, e0, y % 2 ^ 32, hp, hil, rfl, low_lane hil hp (.inr hS), by unfold rk ld at *; have := low_lane hil hp (.inr hS); omega, w1, h5, hS, by omega, h20, ?_, a, xs, mb', b1, hln, by rw [show (4 * half (W.pc t i) + j') % 4 = j' by omega]; exact hb1, y, hb2, rfl⟩
      rw [hb]
      rcases b with ⟨fp, op⟩
      simp only at h21 hop
      rw [h21, hop]
    · exfalso
      rw [List.getElem?_append_right (by rw [List.length_map]; omega)] at h19
      have g := List.mem_singleton.1 (List.mem_of_getElem? h19)
      rw [g] at h24'
      obtain ⟨-, g2, g3⟩ := mem_mb.1 h24'
      omega
  | u' + 1, h19, _ => simp at h19

/-- A half's signal, heard by a wait, carries the half's writes. -/
theorem slot_heard {t : Thread k} {c n jq x : Nat} {q : W.E} {v : Val} (hcon : Con t) (htc : t.1.val = c) (hjl : jq < (W.runs t).length) (h1 : W.pc t jq = (lp t).K) (h2 : rnd W t jq = n) (hq : W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb k t.1 (229728 + 8 * (n % 2)), .read (.strong .acquire .cta) (.wait (.parity (n / 2 % 2 == 1))) v⟩)) (hx : x < 8) :
    ∃ w, W.SlotW c n x w ∧ W.H.BaseCause w q := by
  have hw : (taskP W).wait ⟨true, c, n % 2⟩ (n / 2 + 1) q := wait_fill.2 ⟨by omega, t, jq, n, v, hjl, htc, rfl, hcon, h1, h2, rfl, by
    rw [hq, htc, show (n / 2 % 2 == 1) = ((n / 2 + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]⟩
  obtain ⟨u, iu, i0, a, v', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := heard_fill hw (Nat.lt_succ_self _) (h := x / 4) (by omega)
  obtain ⟨w, g14, g15⟩ := slot_there g2 g1 g8 g10 hx g3 (n := n) (by omega) g9
  refine ⟨w, g14, a, .single (.inl ⟨?_, .inl ⟨⟨i0, g15, by simp [Exec.issueOf, g11]⟩, by simp [Exec.obj, Exec.acc?, g11, Access.signal, Op.obj, Upd.obj]⟩⟩), .single (.inr (.inl ⟨g13, ?_, ?_⟩))⟩
  · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, h, -⟩ := g14
    simp [Exec.obj, Exec.acc?, h, Op.obj]
  · unfold Exec.Restricts; rw [g11]; trivial
  · unfold Exec.Restricts; rw [hq]; trivial

theorem slot_mem {c n x : Nat} {w : W.E} (h : W.SlotW c n x w) : W.H.IsMemOp w ∧ W.H.Writes w ∧ (∀ l, W.H.In w l ↔ l ∈ slot4 k c (n % 2) x) ∧ W.H.proxy w = .generic ∧ ¬W.H.IsInit w := by
  obtain ⟨_, _, i0, y, -, -, -, -, -, -, -, -, -, h3, h, -⟩ := h
  have hw : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, h, Op.writes]
  refine ⟨.inr hw, hw, fun l => by unfold Exec.In; rw [fp_unit_lone h slot4_lone], by simp [Exec.proxy, h, Op.operand?, Op.obj, Exec.asyncOp, h3, AsyncOp.asyncProxy, AsyncOp.bulk, AsyncOp.tcgen05, AsyncOp.committed], ?_⟩
  rintro ⟨l, v, h'⟩; rw [h] at h'; cases h'

theorem slot4_address {c s x : Nat} : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address (slot4 k c s x) = some 0 := by
  rw [show slot4 k c s x = sm k c (229376 + 32 * s + 4 * x + 0) :: ((List.range 3).map fun j => sm k c (229376 + 32 * s + 4 * x + (j + 1))) by unfold slot4; simp [List.range_succ_eq_map], sm_def]
  exact Launches.address_own (by intro _ _ h; cases h) _
/-- All name a slot's words by one address. -/
theorem slot_adr {c n x : Nat} {w : W.E} (h : W.SlotW c n x w) : W.H.address w = some 0 := by
  obtain ⟨_, _, i0, y, -, -, -, -, -, -, -, -, -, h3, h, -⟩ := h
  unfold Exec.address; rw [h]; exact slot4_address

/-- **What a lane reads of its task is what the scheduler wrote for that round.** -/
theorem slot_read {t : Thread k} {i j c n x : Nat} {r : W.E} {v : Val} (hcon : Con t) (htc : t.1.val = c) (hr : W.H.ev r = .own t (t, i) j (.acc ⟨slot4 k c (n % 2) x, .read .weak .ret v⟩)) (hx : x < 8) (h1 : (lp t).K < W.pc t i) (h2 : W.pc t i < fen (lp t)) (h3 : rnd W t i = n + 1) :
    ∃ w, W.SlotW c n x w ∧ ∀ l w', W.H.rf w' l r → w' = w := by
  obtain ⟨jq, q, vq, g1, g2, g3, g4⟩ := cons_there hr (n := n) (by omega)
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos hr; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  obtain ⟨w, hw, hbase⟩ := slot_heard hcon htc (by omega) g2 g3 g4 hx
  obtain ⟨m1, m2, m3, m4, m5⟩ := slot_mem hw
  have hrm : W.H.IsMemOp r := .inl (by simp [Exec.Reads, Exec.acc?, hr, Op.reads])
  have hrl : ∀ l, W.H.In r l ↔ l ∈ slot4 k c (n % 2) x := fun l => by unfold Exec.In; rw [fp_own_lone hr slot4_lone]; exact Iff.rfl
  have hrp : W.H.proxy r = .generic := proxy_own hr (by simp)
  have tcr : W.H.tcgen05 r = false := by simp [Exec.tcgen05, hr]
  have adr : W.H.address r = some 0 := by unfold Exec.address; rw [hr]; exact slot4_address
  have hne : w ≠ r := by rintro rfl; obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hw; rw [hr] at h; cases h
  have hcw : W.H.Cause w r := .inl ((hbase.path (path g4 hr (.inl g1) (by simp [Exec.tcgen05, g4]) tcr)).one_proxy hne (m4.trans hrp.symm) (.inl m4) ((slot_adr hw).trans adr.symm))
  obtain ⟨u, iu, i0, y, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, -⟩ := id hw
  refine ⟨w, hw, fun l w' hrf => ?_⟩
  obtain ⟨hw1, hr1, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
  by_contra hne'
  have over : ¬W.H.co w' w := fun hco => W.ha.no_read_overwritten hrf m2 ((m3 l).2 ((hrl l).1 hl2)) (fun e => hne' e.symm) hne hcw hco
  by_cases hin : W.H.IsInit w'
  · exact over (W.ha.wf.co_init _ _ hin m2 ⟨l, hl1, (m3 l).2 ((hrl l).1 hl2)⟩ hne')
  obtain ⟨j0, -, rfl⟩ := List.mem_map.1 ((hrl l).1 hl2)
  have hb0 := mem_slot4.1 ((hrl _).1 hl2)
  obtain ⟨n', x', hx', hw'⟩ := slot_of hl1 hin hw1 (by omega) (by omega)
  obtain ⟨m1', m2', m3', m4', m5'⟩ := slot_mem hw'
  have hb1 := mem_slot4.1 ((m3' _).1 hl1)
  obtain rfl : x' = x := by omega
  have hpar : n' % 2 = n % 2 := by omega
  obtain ⟨u', iu', i0', y', k1', k2', k3', k4', k5', k6', k7', k8', k9', k10', k11', -⟩ := id hw'
  rcases Nat.lt_trichotomy n' n with h | h | h
  · -- an earlier round's
    obtain ⟨jq', q', vq', p1, p2, p3, p4⟩ := cons_there hr (n := n') (by omega)
    obtain ⟨w2, hw2, hbase'⟩ := slot_heard hcon htc (by omega) p2 p3 p4 hx
    obtain rfl := slot_unique hw2 hw'
    have hal := turn (e1 := q') (i0 := i0) (x := w2) hcon htc p4 (by simp [Exec.tcgen05, p4]) (.inr ⟨p2, p3⟩) k5 k10 k2 k8 k7 (by omega) m1' fun l hl => by
      obtain ⟨j1, -, rfl⟩ := List.mem_map.1 ((m3' l).1 hl); exact ⟨_, rfl⟩
    have hbc : W.H.BaseCause w2 w := (hbase'.trans hal).trans (.single (.inr (.inr (.inr (.inr (.inl ⟨by simp [Exec.issueOf, k11], by simp [Exec.obj, Exec.acc?, k11, Op.obj]⟩))))))
    have hc : W.H.Cause w2 w := .inl (hbc.one_proxy hne' (m4'.trans m4.symm) (.inl m4') ((slot_adr hw').trans (slot_adr hw).symm))
    have hov : W.H.Overlap w2 w := ⟨_, hl1, (m3 _).2 ((hrl _).1 hl2)⟩
    rcases W.ha.wf.co_total _ _ m2' m2 hov hne' with h5 | h5
    · exact over h5
    · exact W.ha.cohCause _ _ (.inr (.inl h5)) hc
  · subst h; exact hne' (slot_unique hw' hw)
  · -- a later round's
    have hal := turn (e1 := r) (i0 := i0') (x := r) hcon htc hr tcr (.inl ⟨h1, h2, h3⟩) k5' k10' k2' k8' k7' (by omega) hrm fun l hl => by
      obtain ⟨j1, -, rfl⟩ := List.mem_map.1 ((hrl l).1 hl); exact ⟨_, rfl⟩
    have hne2 : r ≠ w' := by rintro rfl; rw [hr] at k11'; cases k11'
    have hbc : W.H.BaseCause r w' := BaseCause.trans (G := W.H) (a := i0') ⟨r, .refl, hal⟩ (.single (.inr (.inr (.inr (.inr (.inl ⟨by simp [Exec.issueOf, k11'], by simp [Exec.obj, Exec.acc?, k11', Op.obj]⟩))))))
    exact W.ha.not_cause_rf hrf (.inl (hbc.one_proxy hne2 (hrp.trans m4'.symm) (.inl hrp) (adr.trans (slot_adr hw').symm)))
end World
end Lachesis.MegaMoeEightGpus
