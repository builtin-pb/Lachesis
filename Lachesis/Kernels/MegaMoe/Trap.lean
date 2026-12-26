import Kernels.MegaMoe.Ptr
import Kernels.MegaMoe.FineT

/-! # The trap behind the allocation is never reached -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

theorem zero_word {n : Nat} (b0 : n / 256 ^ 0 % 256 = 0) (b1 : n / 256 ^ 1 % 256 = 0) (b2 : n / 256 ^ 2 % 256 = 0) (b3 : n / 256 ^ 3 % 256 = 0) : n % 2 ^ (8 * 4) = 0 := by omega

/-- The warp's lowest lane stores the column. -/
theorem alloc_mine (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {a n : Src Nat} (hl : line s.pc = (none, .alloc a n)) {o : Nat} (ho : o + 4 ≤ smBytes) (ho4 : o % 4 = 0) (ha : s.val (env k d t) a = some (adr t.1 o)) (h0 : ln t = 0) (hf : r.fails = false) :
    ∃ (j : Nat) (m : Nat), r.own[j]? = some [Ev.acc ⟨(List.range 4).map fun i => sm t.1 (o + i), .write .weak m⟩] := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨n0, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨kk, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨la, hla, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨x, hx, h1⟩ := h1
  rw [ha] at hx; cases hx
  replace h1 := bind_iff.1 h1; obtain ⟨ld0, hld, h1⟩ := h1
  rw [h.bytesOwn t (al := 4) (n := 4) ho (by decide) ho4 (by decide)] at hld
  obtain rfl := (Option.some.inj hld).symm
  replace h1 := bind_iff.1 h1; obtain ⟨ss, hss, h1⟩ := h1
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  have hld : (env k d t).leads = true := by
    unfold Env.leads
    rw [h.lanes t, decide_eq_true_eq]
    have : (env k d t).lane = 0 := Fin.ext h0
    rw [this]; decide +kernel
  rw [ite_eq_left hld] at h2
  have own : ∃ tail, r.own = syncEvs (env k d t) s full (Nat.pair n0 (adr t.1 o)) false told ++ (rs ++ tail) := by
    obtain ⟨h3, -⟩ := meet_full (by fullmask) h1
    split at h3 <;> split at h3
    · exact ⟨_, by rw [← h3]⟩
    all_goals
      exfalso
      first
      | rename_i c; cases c; done
      | rw [← h3] at hf; simp [StepOut.fail, StepOut.fails] at hf; done
  obtain ⟨tail, own⟩ := own
  have up : ∀ i z, rs[i]? = some z → r.own[i + 2]? = some z := fun i z hz => by
    have hi := (List.getElem?_eq_some_iff.1 hz).1
    rw [own, List.getElem?_append_right (by simp [syncEvs]), show i + 2 - (syncEvs (env k d t) s full (Nat.pair n0 (adr t.1 o)) false told).length = i by simp [syncEvs], List.getElem?_append_left hi]; exact hz
  have hpr : (env k d t).pair = some (pairOf k.clusters t.1) := h.pair_eq t
  simp only [hpr, Option.isSome_some, Bool.true_and, Option.toList_some, List.map_cons, List.map_nil] at h2
  split at h2
  · have h2 := (Option.some.inj h2).symm
    exact ⟨1 + 2, _, up 1 _ (by rw [h2]; rfl)⟩
  · replace h2 := bind_iff.1 h2; obtain ⟨ls, -, h2⟩ := h2
    replace h2 := bind_iff.1 h2; obtain ⟨cs, -, h2⟩ := h2
    have h2 := (Option.some.inj h2).symm
    have hm : [Ev.acc ⟨(List.range 4).map fun i => sm t.1 (o + i), .write .weak (unitCols * pick.num 0)⟩] ∈ rs := by
      rw [h2]; simp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨i + 2, _, up i _ hi⟩

theorem edges240 : predT 240 = [126, 137, 142, 147, 149, 154, 239] ∧ (∀ p ∈ [126, 137, 142, 149, 154, 239], ∀ q < 2, (roleAt p).testBit (2 * 3 + q) = false) ∧ headOf 147 ≤ 146 ∧ rd (bankAt 146) (.disp 116 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.lit 205936)) 32 0) := by decide +kernel
theorem line2735 : line 2735 = (none, .ld .weak (.sp .shared) 4 [2106] (.disp 2105 64 0)) ∧ isAt 2735 (.disp 2105 64 0) [] (fun _ r _ _ => sa r 205936) = true ∧ isAt 146 (.disp 116 32 0) [] (fun _ r _ _ => sa r 205936) = true ∧ line 2737 = (some (2107, true), .bra 2739) ∧ look (bankAt 2737) 2107 = some (.binary (.setp .eq 32 false) (.var 21980) (.lit 0)) ∧ headOf 2737 ≤ 2735 ∧ (cutOf 2738).isNone := by decide +kernel

namespace World
/-- An allocation starts nothing. -/
theorem alloc_unit {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hpc : W.pc t i = 146) : rc.unit = [] := by
  obtain ⟨hl, -⟩ := at146 hr hpc
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨rs, -, h1⟩ := tcStep_iff h
  obtain ⟨_, -, h1, -⟩ := meet_any h1
  split at h1 <;> split at h1 <;> rw [← h1] <;> rfl

/-- **Before a thread is past the opening, its block's column stands.** -/
theorem col_there {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 242 ≤ W.pc t i) (ht : W.H.tcgen05 e = false) : ∃ z : W.E, ¬W.H.IsInit z ∧ W.H.Writes z ∧ (∀ o < 4, W.H.In z (sm t.1 (205936 + o))) ∧ W.H.BasePath z e ∧ W.H.proxy z = .generic := by
  obtain ⟨u, h1, h2, h3⟩ := thread W t.1 3 0 (W.set.cta t) (by decide) (by decide)
  obtain ⟨a, b, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned he h (u := u) (by rw [h1])
  have hpa := past_of h7
  have hiu : iu < (W.runs u).length := by obtain ⟨i', n, rc, g1, g2, -⟩ := own_pos h7; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1
  obtain ⟨m, rfl⟩ : ∃ m, iu = m + 1 := by
    cases iu with
    | zero => exact absurd ((W.way u).pc0.symm.trans h5) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs u).length := by omega
  have hpr := came_from W hm h5 (by decide) (by decide +kernel)
  obtain ⟨a1, a2, a3, a4⟩ := edges240
  rw [a1] at hpr
  have h147 : W.pc u m = 147 := by
    by_contra hc
    have h24 : 24 ≤ W.pc u m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr; omega
    have hrole := role hm (hpa.mono (Nat.le_succ m)) h24
    have hmem : W.pc u m ∈ [126, 137, 142, 149, 154, 239] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr ⊢; tauto
    rw [h2, a2 _ hmem _ (rk_lt u)] at hrole; cases hrole
  obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 146) hm.le h147 (by decide) a3 (by decide)
  obtain ⟨i0, h0⟩ : ∃ i0, i0 = m - (147 - 146) := ⟨_, rfl⟩
  rw [← h0] at m2 m3
  have hi0 : i0 < m + 1 := by omega
  have hp0 : W.Past u i0 := hpa.mono hi0.le
  have hr := List.getElem?_eq_getElem m3
  have Nx := W.nx hr
  obtain ⟨hl, hn⟩ := at146 hr m2
  have hadr : (W.st u i0).val (env k d u) (.disp 116 32 0) = some (adr u.1 205936) := by
    have := val m3 hp0 m2 (by decide) _ _ line2735.2.2.1 (fun _ => rfl)
    rw [this, adr_def]; rfl
  have hv := alloc_valid W.set Nx hl (o := 205936) (by unfold smBytes; decide) (by decide) hadr hn
  have hf := W.all_good hr (by rw [show line (W.pc u i0) = _ from hl]; rfl) (hpa i0 hi0) hp0
  obtain ⟨j0, v0, h10⟩ := alloc_mine W.set Nx hv hl (by unfold smBytes; decide) (by decide) hadr h3 hf
  obtain ⟨z, hz⟩ := hpa i0 hi0 ((own_of hr).2 (by rw [h10]; rfl) : ownAt W.runs u i0 j0 0 = some _)
  refine ⟨z, not_init_own hz, by simp [Exec.Writes, Exec.acc?, hz, Op.writes, Op.mapR], fun o ho => ?_, ?_, proxy_own hz (by simp)⟩
  · unfold Exec.In; simp only [Exec.fp, hz, Ev.fp]
    exact List.mem_map.2 ⟨o, List.mem_range.2 ho, by rw [h1]⟩
  · have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, h7]
    have cb : W.H.tcgen05 b = false := by simp [Exec.tcgen05, h8]
    have cz : W.H.tcgen05 z = false := by simp [Exec.tcgen05, hz]
    exact ((path hz h7 (.inl hi0) cz ca).trans h9).trans (path h8 he (.inl h4) cb ht)

/-- **The trap is never reached.** -/
theorem no_trap {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : W.pc t i ≠ 2738 := by
  intro hpc
  have T := W.way t
  obtain ⟨a1, a2, -, a4, a5, a6, a8⟩ := line2735
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans hpc) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have h37 : W.pc t m = 2737 := by
    have h1 := (T.came hm (by change W.pc t (m + 1) < len; rw [hpc]; decide)).2
    change W.pc t m ∈ (match cutOf (W.pc t (m + 1)) with | some _ => predT (W.pc t (m + 1)) | none => [W.pc t (m + 1) - 1]) at h1
    rw [hpc, Option.isNone_iff_eq_none.1 a8] at h1; exact List.mem_singleton.1 h1
  have hc := (took_br hm h37 a4 a5).2 (by rw [hpc]; decide)
  simp only [Term.eval, op_eq] at hc
  have hne := eq0_no hc
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hm h37 (q := 2735) a6 (by decide)
  generalize m - (2737 - 2735) = j at m1 m2 m3 m4
  have hpj : W.Past t j := hp.mono (by omega)
  have hr := List.getElem?_eq_getElem m1
  have Nx := W.nx hr
  have hl : line (W.st t j).pc = _ := (congrArg line m3).trans a1
  have hva := val m1 hpj m3 (by decide) _ _ a2 (fun _ => rfl)
  have hva : (W.st t j).val (env k d t) (.disp 2105 64 0) = some (adr t.1 205936) := by rw [hva, adr_def]; rfl
  have hby := W.set.bytesOwn t (al := 4) (n := 4) (o := 205936) (by unfold smBytes; decide) (by decide) (by decide) (by decide)
  have hel : (env k d t).elems (.sp .shared) 4 [2106].length (adr t.1 205936) = some [(List.range 4).map fun i => sm t.1 (205936 + i)] := by
    rw [List.length_singleton, Env.elems_one, hby, Option.map_some]
  have hv : Valid (env k d t) (W.st t j) (W.runs t)[j] (W.st t (j + 1)) := by
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .shared) 4 [2106] (.disp 2105 64 0)).step (env k d t) (W.st t j) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
      refine bind_ex hva ?_
      refine bind_ex hel ?_
      exact ⟨_, rfl⟩
    exact Nx.takes (Nx.valid_of hl hq)
  obtain ⟨v', ls, u, pk, g1, g2, g3, g4⟩ := Nx.rec_ld hl hv
  rw [hva] at g1; cases g1
  rw [hel] at g2; cases g2
  obtain ⟨r, hrv⟩ := hp j (by omega) ((own_of hr).2 (by rw [g3]; rfl) : ownAt W.runs t j 0 0 = some (.acc ⟨(List.range 4).map fun i => sm t.1 (205936 + i), .read .weak .ret (u 0)⟩))
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := col_there hrv (by rw [m3]; decide) (by simp [Exec.tcgen05, hrv])
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
  have hrr : W.H.rv r = u 0 := by simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
  -- every source writes 0
  have src : ∀ w l, W.H.rf w l r → W.H.wv w = .num 0 ∧ ∃ o < 4, l = sm t.1 (205936 + o) := fun w l hrf => by
    obtain ⟨hww, -, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨o, ho, rfl⟩ : ∃ o < 4, l = sm t.1 (205936 + o) := by
      unfold Exec.In at hrl; simp only [Exec.fp, hrv, Ev.fp] at hrl
      obtain ⟨o, h1, h2⟩ := List.mem_map.1 hrl; exact ⟨o, List.mem_range.1 h1, h2.symm⟩
    refine ⟨?_, o, ho, rfl⟩
    have hzr : z ≠ r := fun h => by subst h; simp [Exec.Writes, Exec.acc?, hrv, Op.writes, Op.mapR] at z2
    by_cases hiw : W.H.IsInit w
    · exact (W.ha.no_read_init hrf hiw z2 (z3 o ho) z1 hzr (W.ha.base_cause z4 z5 (proxy_own hrv (by simp)))).elim
    · obtain ⟨t', i', rc, k1, k2, k3, ⟨e0, j0, y0, k4, k6⟩, k5⟩ := ptr_write hwl hiw hww (by omega) (by omega)
      rcases k6 with rfl | k6
      · obtain ⟨i2, n2, rc', he, hr', hx'⟩ := own_pos k4
        cases he
        obtain ⟨st', q1, q2⟩ := Option.bind_eq_some_iff.1 hx'
        cases y0 with
        | acc b =>
          have hbw : b.op.writes = true := by
            cases b with | mk fp op => simp only [Exec.Writes, Exec.acc?, k4] at hww; cases op <;> simp [Op.writes, Op.mapR] at hww ⊢
          have hin : sm t.1 (205936 + o) ∈ b.fp := by simp only [Exec.In, Exec.fp, k4] at hwl; exact hwl
          obtain ⟨s0, q3⟩ := col_zero k4 k5 hbw hin
          rcases b with ⟨fp, op⟩; simp only at q3; subst q3
          simp [Exec.wv, k4, Exec.acc?, Op.mapR]
        | _ => simp [Exec.Writes, Exec.acc?, k4] at hww
      · exfalso
        obtain ⟨b, hb⟩ : ∃ b, W.H.ev w = .unit e0 b := by
          unfold Exec.issueOf at k6; split at k6
          · rename_i b hb; cases k6; exact ⟨b, hb⟩
          · cases k6
        obtain ⟨t2, n2, u2, j2, rc', b0, x, q1, q2, q3, -⟩ := unit_pos hb
        rw [k4] at q3; cases q3
        obtain rfl := Option.some.inj (k1.symm.trans q1)
        rw [alloc_unit k1 k2 k5] at q2; simp at q2
  obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf r hrd).number fun w l hrf => by rw [(src w l hrf).1]; rfl
  have byte : ∀ i < 4, n / 256 ^ i % 256 = 0 := fun i hi => by
    have hfp : W.H.fp r = (List.range 4).map fun i => sm t.1 (205936 + i) := by simp only [Exec.fp, hrv, Ev.fp]
    have hget : (W.H.fp r)[i]? = some (sm t.1 (205936 + i)) := by rw [hfp, List.getElem?_map, List.getElem?_range hi]; rfl
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r (sm t.1 (205936 + i)) hrd (List.mem_of_getElem? hget)
    obtain ⟨-, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (show sm t.1 (205936 + i) ∈ W.H.fp w from hwl)
    have hb8 : (W.H.space (sm t.1 (205936 + i))).bits = 8 := by rw [(home_sm W _ _).2.1]; rfl
    rcases W.ha.wf.rv_wf r hrd with ⟨ho, -⟩ | ⟨-, hpt⟩
    · rw [hn] at ho; cases ho
    · have := (hpt w _ hrf).2 i q 0 hget hq (by rw [(src w _ hrf).1, hb8, Val.part, bits8]; simp)
      rw [hn, hb8, Val.part, Option.some.injEq, bits8] at this; exact this
  apply hne
  rw [show (21980 : Nat) = ans 2735 0 from rfl, m4 0 (by decide), a1]
  change ((W.st t (j + 1)).regs 2106).getD 0 = 0
  rw [g4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, TState.adv, set_regs, ite_true, Option.getD_some]
  rw [show u 0 = .num n by rw [← hrr]; exact hn]
  simp only [Val.loaded]
  have b0 := byte 0 (by decide); have b1 := byte 1 (by decide); have b2 := byte 2 (by decide); have b3 := byte 3 (by decide)
  exact zero_word b0 b1 b2 b3

/-- **No line of any thread fails, in any run in which the experts' totals that threads read are right.** -/
theorem fine_all (TN : Totals W N) {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hd : W.Done t i) : r.fails = false :=
  fine_totals TN (fun _ _ hi hp => no_trap hi hp) hr hd
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.fine_all
