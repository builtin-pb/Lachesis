import Kernels.MegaMoeEightGpus.Ptr
import Kernels.MegaMoeEightGpus.Start
import Kernels.MegaMoeEightGpus.Init
import Kernels.MegaMoeEightGpus.Heard

/-! # The trap behind the allocation is never reached

The epilogue traps where the word that tells its block's columns is not 0. Before a thread is past the opening the block's lane that allocates has stored 0 there, and nothing else is ever stored. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem byte_at (n i : Nat) : bits n (8 * i) 8 = n / 256 ^ i % 256 := by
  unfold bits; rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
theorem zero_word {n : Nat} (b0 : n / 256 ^ 0 % 256 = 0) (b1 : n / 256 ^ 1 % 256 = 0) (b2 : n / 256 ^ 2 % 256 = 0) (b3 : n / 256 ^ 3 % 256 = 0) : n % 2 ^ (8 * 4) = 0 := by omega

theorem opening_edges : predT 277 = [126, 137, 142, 147, 149, 155, 158, 161, 164, 167, 170, 173, 176, 179, 182, 185, 187, 276] ∧ (∀ p ∈ [126, 137, 142, 149, 155, 158, 161, 164, 167, 170, 173, 176, 179, 182, 185, 187, 276], ∀ q < 2, (roleAt p).testBit (2 * 3 + q) = false) ∧ headOf 147 ≤ 146 := by decide +kernel
theorem trap_lines : line 3253 = (none, .ld .weak (.sp .shared) 4 [2562] (.disp 2561 64 0)) ∧ isAt 3253 (.disp 2561 64 0) [] (fun _ r _ _ => sa r 229760) = true ∧ line 3255 = (some (2563, true), .bra 3257) ∧ look (bankAt 3255) 2563 = some (.binary (.setp .eq 32 false) (.var 26124) (.lit 0)) ∧ headOf 3255 ≤ 3253 ∧ (cutOf 3256).isNone := by decide +kernel

namespace World
theorem col_fp {e : W.E} {t : Thread k} {r : k.Th × Nat} {j c : Nat} {op : Op Empty .thread} (he : W.H.ev e = .own t r j (.acc ⟨(List.range 4).map fun i => sm k c (229760 + i), op⟩)) : W.H.fp e = (List.range 4).map fun i => sm k c (229760 + i) :=
  fp_own_lone he (by intro l hl; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl; infer_instance)
theorem sm_bits (W : World k C) (c o : Nat) : (W.H.space (sm k c o)).bits = 8 := by
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  rw [hsp, sm_def]
  show (((some k.κ.val).bind (k.S.launches[·]?)).elim Space.global _).bits = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl

/-- The lane that allocates stores the block's column. -/
theorem col_stored {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hf : (W.runs t)[i].fails = false) : ∃ z j, W.H.ev z = .own t (t, i) j (.acc (colA k t.1 0)) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at146 hr hpc
  have hv := alloc_valid W.set N hl (o := 229760) (by unfold smBytes; decide) (by decide) ha hn
  obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set N hv hl ha hn
  obtain ⟨q, b, hq⟩ : ∃ q b, rest[q]? = some [Ev.acc (colA k t.1 b)] := by
    cases h2 with
    | lane _ h => exact absurd h0 h
    | odd => exact ⟨1, _, rfl⟩
    | even => exact ⟨4, _, rfl⟩
  have h3 : (W.runs t)[i].own[q + 2]? = some [Ev.acc (colA k t.1 b)] := by
    rcases meet_two h1 with ⟨l2, -, h8⟩ | h8
    · rw [h8, List.getElem?_append_right (by simp [syncEvs])]
      simp only [syncEvs, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_sub_cancel]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1]; exact hq
    · exfalso; rw [StepOut.fails, h8] at hf; simp at hf
  obtain ⟨z, hz⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.X.all t i (q + 2) 0 = some _)
  have := col_zero hz hpc (List.mem_map.2 ⟨0, by decide, rfl⟩)
  exact ⟨z, _, by rw [hz, this]⟩

/-- **Before a thread is past the opening, its block's column stands.** -/
theorem col_there {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (ht : W.H.tcgen05 e = false) : ∃ (z : W.E) (u : Thread k) (iu j' : Nat), W.H.ev z = .own u (u, iu) j' (.acc (colA k t.1 0)) ∧ W.H.BasePath z e := by
  obtain ⟨u, h1, h2, h3⟩ := thread W t.1 3 0 (W.set.cta t) (by decide) (by decide)
  obtain ⟨a, b, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned he h (u := u) (by rw [h1])
  have hpa := past_of h7
  have hiu : iu < (W.runs u).length := in_runs h7
  obtain ⟨m, rfl⟩ : ∃ m, iu = m + 1 := by
    cases iu with
    | zero => rcases (W.set.text u).cases with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd ((W.way u).pc0.symm.trans h5) (by rw [h]; decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs u).length := by omega
  have hpr := came_from W hm h5 (by decide) (by decide) (by decide +kernel)
  obtain ⟨a1, a2, a3⟩ := opening_edges
  rw [a1] at hpr
  have h147 : W.pc u m = 147 := by
    by_contra hc
    have h24 : 24 ≤ W.pc u m ∧ W.pc u m < 6503 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr; omega
    have hrole := role hm (hpa.mono (Nat.le_succ m)) h24
    have hmem : W.pc u m ∈ [126, 137, 142, 149, 155, 158, 161, 164, 167, 170, 173, 176, 179, 182, 185, 187, 276] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr ⊢; tauto
    rw [h2, a2 _ hmem _ (rk_lt u)] at hrole; cases hrole
  obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 146) hm.le h147 (by decide) a3 (by decide)
  obtain ⟨i0, h0⟩ : ∃ i0, i0 = m - (147 - 146) := ⟨_, rfl⟩
  rw [← h0] at m2 m3
  have hi0 : i0 < m + 1 := by omega
  have hr := List.getElem?_eq_getElem m3
  have hc : W.Clean u (i0 + 1) := (dawn_good (by omega) (hpa.mono (by omega)) fun j hj hs => before242 (i := m + 1) hiu.le (by rw [h5]; decide) j (by omega) hs).1
  have hf := hc (Nat.lt_succ_self _) hr (by rw [show W.pc u i0 = 146 from m2]; decide +kernel)
  obtain ⟨z, j', hz⟩ := col_stored m3 (hpa.mono (by omega)) m2 h3 hf
  rw [h1] at hz
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, h7]
  have cb : W.H.tcgen05 b = false := by simp [Exec.tcgen05, h8]
  have cz : W.H.tcgen05 z = false := by simp [Exec.tcgen05, hz]
  exact ⟨z, u, i0, j', hz, ((path hz h7 (.inl hi0) cz ca).trans h9).trans (path h8 he (.inl h4) cb ht)⟩

/-- **The trap is never reached.** -/
theorem no_trap {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : W.pc t i ≠ 3256 := by
  intro hpc
  have T := W.way t
  obtain ⟨a1, a2, a4, a5, a6, a8⟩ := trap_lines
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
    cases i with
    | zero => rcases (W.set.text t).cases with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd (T.pc0.symm.trans hpc) (by rw [h]; decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have h37 : W.pc t m = 3255 := by
    have h1 := (T.came hm (by change W.pc t (m + 1) < tlen; rw [hpc]; decide) (by change W.pc t (m + 1) ≠ 0; rw [hpc]; decide)).2
    change W.pc t m ∈ (match cutOf (W.pc t (m + 1)) with | some _ => predT (W.pc t (m + 1)) | none => [W.pc t (m + 1) - 1]) at h1
    rw [hpc, Option.isNone_iff_eq_none.1 a8] at h1; exact List.mem_singleton.1 h1
  have hc := (took_br hm h37 a4 a5).2 (by rw [hpc]; decide)
  have hne : W.ρ t m 26124 % 2 ^ 32 ≠ 0 := fun h0 => by
    simp only [Term.eval, op_eq] at hc
    rw [ite_eq_left (by rw [h0]; rfl)] at hc; cases hc
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hm h37 (q := 3253) a6 (by decide)
  generalize m - (3255 - 3253) = j at m1 m2 m3 m4
  have hpj : W.Past t j := hp.mono (by omega)
  have hr := List.getElem?_eq_getElem m1
  have N := W.nx hr
  have hl : line (W.st t j).pc = _ := (congrArg line m3).trans a1
  have hva := val m1 hpj m3 (by decide) _ _ a2 (fun _ => rfl)
  have hva : (W.st t j).val (env k t) (.disp 2561 64 0) = some (adr t.1 229760) := by rw [hva, adr_def]; rfl
  have hby := W.set.bytesOwn t (al := 4) (n := 4) (o := 229760) (by unfold smBytes; decide) (by decide) (by decide) (by decide)
  have hel : (env k t).elems (.sp .shared) 4 [2562].length (adr t.1 229760) = some [(List.range 4).map fun i => sm k t.1 (229760 + i)] := by
    rw [List.length_singleton, Env.elems_one, hby, Option.map_some]
  have hv : Valid (env k t) (W.st t j) (W.runs t)[j] (W.st t (j + 1)) := by
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .shared) 4 [2562] (.disp 2561 64 0)).step (env k t) (W.st t j) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
      refine bind_ex hva ?_
      refine bind_ex hel ?_
      exact ⟨_, rfl⟩
    exact N.takes (N.valid_of hl hq)
  obtain ⟨v', ls, u, pk, g1, g2, g3, g4⟩ := N.rec_ld hl hv
  rw [hva] at g1; cases g1
  rw [hel] at g2; cases g2
  obtain ⟨r, hrv⟩ := hp j (by omega) ((own_of hr).2 (by rw [g3]; rfl) : ownAt W.X.all t j 0 0 = some (.acc ⟨(List.range 4).map fun i => sm k t.1 (229760 + i), .read .weak .ret (u 0)⟩))
  obtain ⟨z, uz, iz, jz, hz, z4⟩ := col_there hrv (by rw [m3]; decide) (by simp [Exec.tcgen05, hrv])
  have hfp := col_fp hrv
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
  have hrr : W.H.rv r = u 0 := by simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
  -- every source writes 0
  have src : ∀ w l, W.H.rf w l r → W.H.wv w = .num 0 := fun w l hrf => by
    obtain ⟨hww, -, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨o, ho, rfl⟩ : ∃ o < 4, l = sm k t.1 (229760 + o) := by
      unfold Exec.In at hrl; rw [hfp] at hrl
      obtain ⟨o, h1, h2⟩ := List.mem_map.1 hrl; exact ⟨o, List.mem_range.1 h1, h2.symm⟩
    have hzr : z ≠ r := fun h => by subst h; rw [hz] at hrv; cases hrv
    by_cases hiw : W.H.IsInit w
    · exact (W.ha.no_read_init hrf hiw (by simp [Exec.Writes, Exec.acc?, hz, Op.writes, Op.mapR]) (by unfold Exec.In; rw [col_fp hz]; exact List.mem_map.2 ⟨o, List.mem_range.2 ho, rfl⟩) (not_init_own hz) hzr (W.ha.base_cause z4 (proxy_own hz (by simp)) (proxy_own hrv (by simp)) (by rw [address_own hz, address_own hrv]; rfl))).elim
    · obtain ⟨_, _, _, -, hw⟩ := ptr_write hwl hiw hww (by omega) (by omega)
      simp [Exec.wv, hw, Exec.acc?, Op.mapR]
  obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf r hrd).number fun w l hrf => by rw [src w l hrf]; rfl
  have byte : ∀ i < 4, n / 256 ^ i % 256 = 0 := fun i hi => by
    have hget : (W.H.fp r)[i]? = some (sm k t.1 (229760 + i)) := by rw [hfp, List.getElem?_map, List.getElem?_range hi]; rfl
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r (sm k t.1 (229760 + i)) hrd (List.mem_of_getElem? hget)
    obtain ⟨-, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (show sm k t.1 (229760 + i) ∈ W.H.fp w from hwl)
    rcases W.ha.wf.rv_wf r hrd with ⟨ho, -⟩ | ⟨-, hpt⟩
    · rw [hn] at ho; cases ho
    · have := (hpt w _ hrf).2 i q 0 hget hq (by rw [src w _ hrf, sm_bits, Val.part, byte_at]; simp)
      rw [hn, sm_bits, Val.part, Option.some.injEq, byte_at] at this; exact this
  apply hne
  rw [show (26124 : Nat) = ans 3253 0 from rfl, m4 0 (by decide), a1]
  change ((W.st t (j + 1)).regs 2562).getD 0 % 2 ^ 32 = 0
  rw [g4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, TState.adv, set_regs, ite_true, Option.getD_some]
  rw [show u 0 = .num n by rw [← hrr]; exact hn]
  simp only [Val.loaded]
  have b0 := byte 0 (by decide); have b1 := byte 1 (by decide); have b2 := byte 2 (by decide); have b3 := byte 3 (by decide)
  rw [zero_word b0 b1 b2 b3]; decide
end World
end Lachesis.MegaMoeEightGpus
