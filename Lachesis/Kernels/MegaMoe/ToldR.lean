import Kernels.MegaMoe.Told11

/-! # The second pass: each row at a place of its own

A lane's place in its expert's part of the table of rows is what its block read before its own add, line 292: the rows of the blocks that told theirs earlier; and as many more as rows of its block came before its own. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem late310 : ∀ q < len, potOk (tab [(0, 281, 0), (281, 311, 1), (311, 1170, 2), (5924, 5929, 2)]) [(280, 1), (310, 1)] q = true := tab_ok (by decide +kernel)
theorem two_le_cntL {L : List Nat} {K K' : Nat} {st : Nat → State} (hK : K ∈ L) (hK' : K' ∈ L) (hne : K ≠ K') : ∀ i, cnt st K i + cnt st K' i ≤ cntL L st i
  | 0 => Nat.le_refl 0
  | i + 1 => by
    have := two_le_cntL (st := st) hK hK' hne i
    simp only [cnt, cntL]
    by_cases h : (st i).pc = K
    · rw [ite_eq_left h, ite_eq_right (by rw [h]; exact hne), ite_eq_left (by rw [h]; exact hK)]; omega
    · by_cases h' : (st i).pc = K'
      · rw [ite_eq_right h, ite_eq_left h', ite_eq_left (by rw [h']; exact hK')]; omega
      · rw [ite_eq_right h, ite_eq_right h']; omega
theorem edges307 : predT 307 = [283, 296, 306] ∧ headOf 310 = 307 ∧ headOf 296 = 278 ∧ headOf 293 = 278 ∧ (line 283 = (some (199, true), .bra 307) ∧ look (bankAt 283) 199 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit 15))) := by decide +kernel
theorem edges340 : predT 340 = [311, 339] ∧ predT 336 = [317, 322, 328, 335] ∧ headOf 339 = 336 ∧ headOf 311 = 307 ∧ headOf 328 = 313 ∧ headOf 335 = 313 ∧
    (line 311 = (some (219, true), .bra 340) ∧ look (bankAt 311) 219 = some (.binary (.setp .ge 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 284) (.lit 5)) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 7))) (.var 2084))) ∧
    (line 328 = (some (235, true), .bra 336) ∧ look (bankAt 328) 235 = some (.binary (.setp .gt 32 false) (.var 2708) (.lit 17279))) := by decide +kernel
theorem store_lines : line 335 = (none, .st (.strong .relaxed .sys) (.sp .global) 4 (.disp 240 64 0) [.reg 241]) ∧ rd (bankAt 335) (.reg 241) = some (.binary (.add 32) (.binary (.add 32) (.var 104096) (.unary .mov (.var 2))) (.lit 1)) := by decide +kernel

/-- What an atomic update gives is what its event read. -/
theorem Nx.atom_gives {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') (hv : Valid e s r s') {sem : Strength (Rd × Wr)} {sp : Win} {w x : Nat} {o : AtomOp} {a : Src Nat} {srcs : List (Src Nat)} (hl : line s.pc = (none, .atom sem sp w o x a srcs)) :
    ∃ l xs u pk, r = ⟨[[.acc ⟨l, .rmw sem (.atom o xs w) (some .ret) u⟩]], []⟩ ∧ s'.regs x = some (u.loaded w pk) := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨l, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨l, _, told.own 0, pick.num 0, h1.symm, by rw [← h2]; simp [TState.adv, TState.set]⟩

namespace World
theorem Tells.lt {e : Nat} {a : W.E} (h : Tells W e a) : e < 16 := by obtain ⟨_, _, _, -, -, -, h, -⟩ := h; exact h
/-- What a block read before its own add of expert `e`'s count: the rows that others told before it. -/
theorem told_base {e n : Nat} (he : e < 16) {a : W.E} (ha : Tells W e a) (hn : W.H.rv a = .num n) :
    ∃ F : Finset W.E, (∀ b, b ∈ F ↔ Tells W e b ∧ W.H.co b a) ∧ n % 2 ^ 32 = ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card ∧ n % 2 ^ 32 + (cellRows C (rows k) (W.H.ctaOf a) e).card ≤ rowsOf C (rows k) e := by
  classical
  have hA := mem_tellers.2 ha
  have hb := (tell_tally W he).before W.ha a hA
  rw [hn, (exw_at W (by omega)).1, Nat.zero_add] at hb
  have hb := Val.num.inj hb
  have hinj : Set.InjOn W.H.ctaOf (tellers W e : Set W.E) := fun x hx y hy h => tells_inj (mem_tellers.1 (Finset.mem_coe.1 hx)) (mem_tellers.1 (Finset.mem_coe.1 hy)) h
  have hsub : ∀ {G : Finset W.E}, G ⊆ tellers W e → G.image W.H.ctaOf ⊆ Finset.range 148 := fun hG c hc => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2 (mem_tellers.1 (hG hx)).facts.2.2.2.2.1
  obtain ⟨F, hF⟩ : ∃ F, F = (tellers W e).filter (W.H.co · a) := ⟨_, rfl⟩
  have hFs : F ⊆ tellers W e := hF ▸ Finset.filter_subset _ _
  have hFa : a ∉ F := fun h => by rw [hF] at h; exact W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
  have hins : insert a F ⊆ tellers W e := Finset.insert_subset hA hFs
  have hc1 := Finset.card_le_card (hsub hins)
  rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 hins)), Finset.card_insert_of_notMem hFa, Finset.card_range] at hc1
  have hsum : ∑ b ∈ F, tellAdd W e b = ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card + F.card * 4294967296 := by
    unfold tellAdd; rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hS : ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card ≤ F.card * 128 := by
    have := Finset.sum_le_card_nsmul F (fun b => (cellRows C (rows k) (W.H.ctaOf b) e).card) 128 fun _ _ => rowsAt_card
    simpa using this
  have hb : n = (∑ b ∈ F, tellAdd W e b) % 2 ^ (8 * 8) := by rw [hF]; convert hb
  rw [hsum] at hb
  have hlow : n % 2 ^ 32 = ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card := by
    generalize ∑ b ∈ F, (cellRows C (rows k) (W.H.ctaOf b) e).card = S at hb hS ⊢
    omega
  refine ⟨F, fun b => by rw [hF, Finset.mem_filter, mem_tellers], hlow, ?_⟩
  rw [hlow, ← rowsOf_blocks (out_room W).2.2.2, Nat.add_comm, ← Finset.sum_insert (f := fun b => (cellRows C (rows k) (W.H.ctaOf b) e).card) hFa, ← Finset.sum_image (f := fun c => (cellRows C (rows k) c e).card) (hinj.mono (Finset.coe_subset.2 hins))]
  exact Finset.sum_le_sum_of_subset (hsub hins)

/-- **Before a lane's second pass its block's count holds what the block read of the word on the device.** -/
theorem based {x : W.E} {t : Thread k} {i j e : Nat} {y : Ev Loc} (hx : W.H.ev x = .own t (t, i) j y) (tx : W.H.tcgen05 x = false) (hw : wp t < 4) (hpc : 310 < W.pc t i ∧ W.pc t i < 364) (he : e < 16) :
    ∃ (w b : W.E) (u : Thread k) (iu n : Nat), W.pc u iu = 293 ∧ u.1.val = t.1.val ∧ wp u = 0 ∧ ln u = e ∧ W.H.ev w = .own u (u, iu) 0 (.acc ⟨cword t.1 e, .write .weak (n % 2 ^ 32)⟩) ∧ Tells W e b ∧ W.H.ctaOf b = t.1 ∧ W.H.rv b = .num n ∧ W.H.BasePath w x := by
  have mem : ∀ {v : Thread k}, wp v < 4 → wp v ∈ barW (0 : Fin 16).val := fun {v} h => by change wp v ∈ [0, 1, 2, 3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hi := ev_len hx
  have c1 : (cntL (barLs 0) (W.st t) i : Int) = 2 := lap_at ct0 (by decide) hi (by
    have rng : ∀ {a b p : Nat}, (Nat.ble a p && Nat.blt p b) = decide (a ≤ p ∧ p < b) := fun {a b p} => by rw [ble_dec, blt_dec]; simp
    simp only [tab, rng]
    simp [show ¬W.pc t i < 281 by omega, show ¬W.pc t i < 311 by omega, show 311 ≤ W.pc t i by omega, show W.pc t i < 365 by omega])
  obtain ⟨u, u1, u2, u3⟩ := thread W t.1 0 e (W.set.cta t) (by decide) (by omega)
  obtain ⟨i', g1, w0, v0, a0, q, g2, g3, g4⟩ := bar_back (b := 0) (n := 1) hx (mem hw) (by change cntL (barLs 0) _ _ = _; omega)
  obtain ⟨iu, v', a, f1, f2, f3, f4, -⟩ := bar_heard g4 (j := 1) (by decide) (u := u) u1 (mem (by omega))
  have f3 : W.pc u iu ∈ barLs 0 := f3
  have f4 : cntL (barLs 0) (W.st u) iu = 1 := f4
  have h310 : W.pc u iu = 310 := by
    rcases bar0_far _ f3 with h | h | h
    · have c2 : (cntL (barLs 0) (W.st u) iu : Int) = 0 := lap_at ct0 (by decide) f1 (by rw [h]; rfl)
      omega
    · exact h
    · exfalso
      have c2 : (cnt (W.st u) 280 iu : Int) + cnt (W.st u) 310 iu = 2 := by
        have := (W.way u).pot late310 f1.le (a := 2) ((W.way u).pc_lt f1) (by
          have f3 : W.pc u iu ∈ [280, 310, 867, 1127, 1141, 1159, 1168] := f3
          simp only [List.mem_cons, List.not_mem_nil, or_false] at f3
          rcases f3 with h | h | h | h | h | h | h <;> rw [show (W.st u iu).pc = _ from h] <;> first | rfl | omega)
        simpa [weigh] using this
      have := two_le_cntL (L := barLs 0) (K := 280) (K' := 310) (st := W.st u) (by decide) (by decide) (by decide) iu
      omega
  -- it came by line 293
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := edges307
  obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 307) f1.le h310 (by decide) a2.le (by decide)
  obtain ⟨m, hm⟩ : ∃ m, iu - (310 - 307) = m + 1 := by
    cases h : iu - (310 - 307) with
    | zero => rw [h] at m2; exact absurd ((W.way u).pc0.symm.trans m2) (by decide)
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at m2
  have hml : m < (W.runs u).length := by omega
  have hpm : W.Past u m := f2.mono (by omega)
  have hpr := came_from W hml m2 (by decide) (by decide +kernel)
  rw [a1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h296 : W.pc u m = 296 ∨ W.pc u m = 306 := by
    refine hpr.resolve_left fun h => ?_
    have hb := (took_br hml h a5 a6).1 (by rw [show W.pc u (m + 1) = 307 from m2]; decide)
    have hv : u.2.val = e := by unfold wp at u2; unfold ln at u3; omega
    simp only [Term.eval, op_gt, op_mov, (tid_num hml.le).1, hv] at hb
    rw [ite_eq_right (by omega)] at hb; exact hb rfl
  obtain ⟨n1, n2, n3, -⟩ := (W.way u).at_ (q := 293) hml.le rfl ((W.way u).pc_lt hml) (by rcases h296 with h | h <;> rw [show (W.st u m).pc = _ from h] <;> [rw [a3]; rw [tell_lines.2.2.2.2.2]] <;> decide) (by rcases h296 with h | h <;> rw [show (W.st u m).pc = _ from h] <;> decide)
  obtain ⟨i3, hi3⟩ : ∃ i3, i3 = m - ((W.st u m).pc - 293) := ⟨_, rfl⟩
  rw [← hi3] at n2 n3
  have n2 : W.pc u i3 = 293 := n2
  have hlt : i3 < iu := by omega
  have hp3 := f2.mono hlt.le
  obtain ⟨-, -, hrc⟩ := at293 n3 hp3 n2
  obtain ⟨w, hwe⟩ := f2 i3 hlt ((own_of (List.getElem?_eq_getElem n3)).2 (by rw [hrc]; rfl) : ownAt W.runs u _ 0 0 = some _)
  -- line 292 before it
  obtain ⟨k1, k2, k3, k4⟩ := ans_seen W n3 n2 (q := 292) (by rw [a4]; decide) (by decide)
  obtain ⟨z, pk, h3, h4⟩ := at292 k1 (hp3.mono k2.le) k3
  obtain ⟨b, hb⟩ := hp3 _ k2 ((own_of (List.getElem?_eq_getElem k1)).2 (by rw [h3]; rfl) : ownAt W.runs u _ 0 0 = some _)
  have hT := tells_at hb k3
  obtain ⟨n, hn⟩ : ∃ n, W.H.rv b = .num n := ⟨_, (tell_tally W (u3 ▸ he)).before W.ha b (mem_tellers.2 hT)⟩
  have hz : z = .num n := by simpa [Exec.rv, Exec.acc?, hb, Op.rv?, Op.mapR] using hn
  have hlt64 := W.ha.rv_num_lt hT.facts.2.1 hn
  rw [hT.facts.2.2.2.1, width_sum (exw_bits W), (exw_at W (by omega)).1] at hlt64
  have hv : W.ρ u i3 2436 = n := by
    rw [show (2436 : Nat) = ans 292 0 from rfl, k4 0 (by decide), tell_lines.1]
    change ((W.st u _).regs 208).getD 0 = _
    rw [h4, hz, Option.getD_some]; exact Nat.mod_eq_of_lt hlt64
  rw [hv, u1, u3] at hwe
  exact ⟨w, b, u, i3, n, n2, u1, u2, u3, hwe, u3 ▸ hT, (cta_own hb).trans u1, hn, bar0_before hwe hx (by simp [Exec.tcgen05, hwe]) tx u1 (by omega) hw (by omega) (.inr (by omega))⟩

/-- The adds of the second pass, in the block's word. -/
theorem pass_tally {c e n : Nat} (he : e < 16) {w : W.E} {u : Thread k} {iu : Nat} (h1 : W.pc u iu = 293) (h2 : u.1.val = c) (h3 : wp u = 0) (h4 : ln u = e) (hw : W.H.ev w = .own u (u, iu) 0 (.acc ⟨cword c e, .write .weak (n % 2 ^ 32)⟩)) :
    W.H.Tally (cword c e) (· = w) (countAdds W 326 c e) (n % 2 ^ 32) fun _ => 1 := by
  have ww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR]
  have wf : W.H.fp w = cword c e := by simp only [Exec.fp, hw, Ev.fp]
  have tw : W.H.tcgen05 w = false := by simp [Exec.tcgen05, hw]
  have pw : W.H.proxy w = .generic := proxy_own hw (by simp)
  have lane3 : ∀ {x : W.E} {v : Thread k} {j n' : Nat}, W.pc v j = 293 → v.1.val = c → wp v = 0 → ln v = e → W.H.ev x = .own v (v, j) 0 (.acc ⟨cword c e, .write .weak n'⟩) → x = w := fun {x v j n'} g1 g2 g3 g4 g5 => by
    obtain rfl := thr_ext (g2.trans h2.symm) (g3.trans h3.symm) (g4.trans h4.symm)
    obtain rfl := only_once (by decide +kernel : onceOk len [293] [(293 + 1, len)] = true) (ev_len g5) (ev_len hw) g1 h1
    have hj := ev_len g5
    exact own_one (List.getElem?_eq_getElem hj) (by rw [(at293 hj (past_of g5) g1).2.2]; rfl) g5 hw
  have before : ∀ {a : W.E}, CountAdd W 326 c e a → W.H.Cause w a ∧ w ≠ a := fun {a} ha => by
    have f := ha.facts
    obtain ⟨v, j, z, g1, g2, g3, -, -, -, g4⟩ := ha
    refine ⟨W.ha.base_cause (bar0_before hw g4 tw f.2.2.2.2.1 (h2.trans g2.symm) (by omega) g3 (by omega) (.inr (by omega))) pw f.2.2.2.2.2.1, fun h => ?_⟩
    rw [h, g4] at hw; cases hw
  exact
    { ne := wd_ne
      bits := wd_bits W
      base := fun x hx a ha hco => by
        subst hx
        have ha := mem_adds.1 ha
        obtain ⟨b1, b2⟩ := before ha
        obtain ⟨-, -, aw, af, -⟩ := ha.facts
        exact W.ha.co_cycle hco (W.ha.co_of_cause ww aw ⟨sm c (4 * e), by unfold Exec.In; rw [wf]; exact mem_wd.2 ⟨rfl, by omega⟩, by unfold Exec.In; rw [af]; exact mem_wd.2 ⟨rfl, by omega⟩⟩ b2 b1)
      start := fun x hx hf hs => by
        have hz : W.H.wv w = .num (n % 2 ^ 32) := by simp [Exec.wv, hw, Exec.acc?, Op.mapR]
        rw [W.ha.rv_eq hx (w := w) (fun l hl => by obtain ⟨w', hw'⟩ := W.ha.wf.rf_total x l hx hl; rw [← hs w' l hw']; exact hw') (wf.trans hf.symm) (.inr ⟨_, 8, hz, by rw [hf]; exact wd_bits W, by rw [hf, wd_length]; exact Nat.mod_lt _ (by decide)⟩), hz, wd_length]
        exact congrArg _ (Nat.mod_mod _ _).symm
      rmw := fun a ha => ⟨(mem_adds.1 ha).facts.2.1, (mem_adds.1 ha).facts.2.2.1, (mem_adds.1 ha).facts.2.2.2.1⟩
      step := fun a ha => (mem_adds.1 ha).facts.2.2.2.2.2.2.2
      atomic := fun a ha b hb => (mem_adds.1 ha).atomic (mem_adds.1 hb)
      src := fun a ha x l hrf => by
        have ha := mem_adds.1 ha
        obtain ⟨b1, b2⟩ := before ha
        obtain ⟨-, -, -, af, ta, pa, -, -⟩ := ha.facts
        obtain ⟨v, j, z, g1, g2, g3, -, -, -, g4⟩ := ha
        obtain ⟨xw, -, xl, al⟩ := W.ha.wf.rf_wf _ _ _ hrf
        obtain ⟨o, ho, rfl⟩ := wd_in af al
        have hwl : W.H.In w (sm c o) := by unfold Exec.In; rw [wf]; exact mem_wd.2 ⟨rfl, ho⟩
        by_cases hix : W.H.IsInit x
        · exact (W.ha.no_read_init hrf hix ww hwl (not_init_own hw) b2 b1).elim
        -- nothing from before line 293 is left
        have old : ∀ {t' : Thread k} {i' j' : Nat} {y' : Ev Loc}, W.H.ev x = .own t' (t', i') j' y' → W.H.tcgen05 x = false → W.H.proxy x = .generic → W.H.BasePath x w → x ≠ w → False := fun {_ _ _ _} _ _ px hb hne =>
          W.ha.no_read_overwritten hrf ww hwl (Ne.symm hne) b2 b1 (W.ha.co_of_cause xw ww ⟨_, xl, hwl⟩ hne (W.ha.base_cause hb px pw))
        rcases count_write xl hix xw (by omega) with h | h | h | h | h <;> rw [ho] at *
        · exfalso
          obtain ⟨v', j', q1, q2, q3, q4, q5⟩ := h
          obtain ⟨z0, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed hw tw (by omega) he
          obtain rfl := thr_ext (q2.trans (h2.symm.trans z1.symm)) (q3.trans z2.symm) (q4.trans z3.symm)
          obtain rfl := only_once once287.2 (ev_len q5) (ev_len z5) q1 z4
          have hj := ev_len q5
          obtain rfl := own_one (List.getElem?_eq_getElem hj) (by rw [(at153 hj (past_of q5) q1).2.2]; rfl) q5 z5
          exact old q5 (by simp [Exec.tcgen05, q5]) (proxy_own q5 (by simp)) z6 fun h => by
            rw [h, hw] at q5
            have e1 := (Event.own.inj q5).1
            have e2 : iu = j' := congrArg Prod.snd (Event.own.inj q5).2.1
            rw [← e1, ← e2] at q1; omega
        · exfalso
          have f := h.facts
          obtain ⟨v', j', _, q1, q2, q3, -, -, -, q5⟩ := h
          exact old q5 f.2.2.2.2.1 f.2.2.2.2.2.1 (bar0_before q5 hw f.2.2.2.2.1 tw (q2.trans h2.symm) q3 (by omega) (by omega) (.inl (by omega))) fun h => by rw [h, hw] at q5; cases q5
        · obtain ⟨v', j', n', q1, q2, q3, q4, q5⟩ := h
          exact .inl (lane3 q1 q2 q3 q4 q5)
        · exact .inr (mem_adds.2 h)
        · exact (W.ha.not_cause_rf hrf (h g4 ta pa g3 (by omega) g2)).elim }

/-- A lane's place in its expert's part of the table, as it is made: event `a` is the lane's add, `b` its block's. -/
structure Placed (W : World k d C) (t : Thread k) (s : Nat) (a b : W.E) : Prop where
  add : CountAdd W 326 t.1 (C.expert (row t)) a
  row_ : rowOf W a = row t
  tell : Tells W (C.expert (row t)) b
  cta : W.H.ctaOf b = t.1
  num : ∃ (n : Nat) (F : Finset W.E), W.H.rv b = .num n ∧ (∀ x, x ∈ F ↔ CountAdd W 326 t.1 (C.expert (row t)) x ∧ W.H.co x a) ∧ s = n % 2 ^ 32 + F.card

theorem placed_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 328 ∨ W.pc t i = 335) : ∃ a b, Placed W t (W.ρ t i 2708) a b := by
  classical
  obtain ⟨-, -, -, -, h328, h335, -⟩ := edges340
  have hh : headOf (W.pc t i) = 313 ∧ 326 < W.pc t i := by rcases hpc with h | h <;> rw [h] <;> omega
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi rfl (q := 326) (by omega) hh.2
  have hp' := hp.mono m2.le
  obtain ⟨w1, w2, w3, v, hrc⟩ := count_at m1 hp' (.inr m3)
  obtain ⟨a, ha⟩ := hp _ m2 ((own_of (List.getElem?_eq_getElem m1)).2 (by rw [hrc]; rfl) : ownAt W.runs t _ 0 0 = some _)
  have hv := valid_of_ev ha (by simp) (List.getElem?_eq_getElem m1)
  have l326 := count_lines.2.2.2.2.2
  obtain ⟨l, xs, z, pk, g1, g2⟩ := (W.nx (List.getElem?_eq_getElem m1)).atom_gives hv ((congrArg line m3).trans l326)
  rw [hrc] at g1
  obtain rfl : v = z := by simp at g1; exact g1.2.2
  have hA : CountAdd W 326 t.1 (C.expert (row t)) a := ⟨t, _, v, m3, rfl, w1, w2, rfl, w3, ha⟩
  obtain ⟨w, b, u, iu, n, q1, q2, q3, q4, q5, q6, q7, q8, -⟩ := based ha hA.facts.2.2.2.2.1 w1 (by omega) w3
  have hb := (pass_tally w3 q1 q2 q3 q4 q5).before W.ha a (mem_adds.2 hA)
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_one, wd_length] at hb
  obtain ⟨F, hF⟩ : ∃ F, F = (countAdds W 326 t.1 (C.expert (row t))).filter (W.H.co · a) := ⟨_, rfl⟩
  have hFa : ∀ x, x ∈ F ↔ CountAdd W 326 t.1 (C.expert (row t)) x ∧ W.H.co x a := fun x => by rw [hF, Finset.mem_filter, mem_adds]
  have hr : W.H.rv a = .num ((n % 2 ^ 32 + F.card) % 2 ^ (8 * 4)) := by rw [hb, hF]
  have hz : v = .num ((n % 2 ^ 32 + F.card) % 2 ^ (8 * 4)) := by rw [← hr]; simp [Exec.rv, Exec.acc?, ha, Op.rv?, Op.mapR]
  refine ⟨a, b, hA, by unfold rowOf; rw [ha], q6, q7, n, F, q8, hFa, ?_⟩
  -- it is small
  have hsm : n % 2 ^ 32 + F.card < 2 ^ 32 := by
    obtain ⟨-, -, -, h1⟩ := told_base w3 q6 q8
    have h2 : F.card ≤ (cellRows C (rows k) t.1 (C.expert (row t))).card := Finset.card_le_card_of_injOn (rowOf W) (fun x hx => by
      obtain ⟨⟨u', j', w', k1, k2, k3, k4, k5, k6, k7⟩, -⟩ := (hFa x).1 (Finset.mem_coe.1 hx)
      refine Finset.mem_coe.2 (mem_rowsAt.2 ?_)
      unfold rowOf; rw [k7]
      have := row_def u'; have := ln_lt u'
      exact ⟨k4, by change row u' / 128 = _; omega, k5⟩) fun x hx y hy h => adds_row (.inr rfl) ((hFa x).1 (Finset.mem_coe.1 hx)).1 ((hFa y).1 (Finset.mem_coe.1 hy)).1 h
    rw [q7] at h1
    have := rows_le W (e := C.expert (row t)); omega
  rw [show (2708 : Nat) = ans 326 0 from rfl, m4 0 (by decide), l326]
  change ((W.st t _).regs 234).getD 0 = _
  rw [g2, hz, Option.getD_some]
  simp only [Val.loaded]
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.placed_at
