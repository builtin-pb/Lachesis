import Kernels.MegaMoeEightGpus.SlotP
import Kernels.MegaMoeEightGpus.Spin
import Kernels.MegaMoeEightGpus.FullT1
import Kernels.MegaMoeEightGpus.FullT2
import Kernels.MegaMoeEightGpus.FullT3
import Kernels.MegaMoeEightGpus.FullT4

/-! # Every meeting of every warp goes well -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem tc_all {p : Nat} (h : p ∈ tcL) : tcOk p = true := by
  have key : ∀ q ∈ tcL, q ∈ (tcL.drop 0).take 9 ∨ q ∈ (tcL.drop 9).take 9 ∨ q ∈ (tcL.drop 18).take 9 ∨ q ∈ (tcL.drop 27).take 9 := by decide
  rcases key p h with h | h | h | h
  · exact List.all_eq_true.1 tc_ok1 _ h
  · exact List.all_eq_true.1 tc_ok2 _ h
  · exact List.all_eq_true.1 tc_ok3 _ h
  · exact List.all_eq_true.1 tc_ok4 _ h

theorem dealloc_valid {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (h : Setup k C) (N : Nx (env k t) ρ s r s') {a n : Src Nat} (hl : line s.pc = (none, .dealloc a n)) (ha : s.val (env k t) a = some 0) (hn : s.val (env k t) n = some 512) : Valid (env k t) s r s' := by
  obtain ⟨m, v, hm1, hv, hf⟩ := N.mask_full hl rfl
  obtain ⟨cs, hcs, -⟩ := Setup.spanAll t (m := tmemLanes) (n := unitCols * 16) (by decide) (by decide)
  obtain ⟨q, hq⟩ : ∃ q, (Instr.dealloc a n).step (env k t) s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
    simp only [Instr.step]
    refine bind_ex ha ?_
    refine bind_ex hn ?_
    refine bind_ex (show nUnits 512 = some 16 from rfl) ?_
    refine bind_ex (h.alloc_eq t) ?_
    unfold tcStep
    by_cases hld : (env k t).leads = true
    · rw [ite_eq_left hld]
      refine bind_ex (bind_eq hcs rfl) ?_
      exact meetStep_some hm1 hv hf
    · rw [ite_eq_right hld]; refine bind_ex rfl ?_; exact meetStep_some hm1 hv hf
  exact N.takes (N.valid_of hl hq)

theorem maxn_valid {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r s') (hl : line s.pc = (none, .setmaxnreg)) : Valid (env k t) s r s' := by
  obtain ⟨m, v, hm1, hv, hf⟩ := N.mask_full hl rfl
  obtain ⟨q, hq⟩ : ∃ q, (Instr.setmaxnreg : Instr Nat).step (env k t) s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
    simp only [Instr.step]
    refine bind_ex (env_wg t) ?_
    exact meetStep_some hm1 hv hf
  exact N.takes (N.valid_of hl hq)

theorem tcld_valid {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (h : Setup k C) (N : Nx (env k t) ρ s r s') {sh : TcShape} {ds : List Nat} {a : Src Nat} {o hh : Nat} (hl : line s.pc = (none, .tcLd sh false ds a o hh)) {v : Nat} (ha : s.val (env k t) a = some v)
    (hc : ∀ j < ds.length, let x := tmemAt (tmemAt v 0 o) (sh.off (env k t).lane j).1 (1 * (sh.off (env k t).lane j).2 + 0 + if sh = .s16x32bx2 ∧ 16 ≤ (env k t).lane then hh else 0)
      tmemLane x / 32 = (env k t).tid % wgThreads / 32 ∧ x / 2 ^ 16 < 128 ∧ x % 2 ^ 16 < 512) : Valid (env k t) s r s' := by
  obtain ⟨m, v0, hm1, hv, hf⟩ := N.mask_full hl rfl
  obtain ⟨ls, hls⟩ : ∃ ls, (env k t).tcCells sh false ds.length (tmemAt v 0 o) hh = some ls := by
    unfold Env.tcCells
    refine Option.isSome_iff_exists.1 (Front.mapM_isSome fun x hx => ?_)
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    rw [List.mem_range] at hj
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain rfl : q = 0 := by simpa using hq
    obtain ⟨h1, h2, h3⟩ := hc j hj
    simp only at h1 h2 h3 ⊢
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_left h1, Setup.cellAt t h2 h3]; rfl
  obtain ⟨q, hq⟩ : ∃ q, (Instr.tcLd sh false ds a o hh).step (env k t) s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
    simp only [Instr.step]
    refine bind_ex ha ?_
    refine bind_ex hls ?_
    unfold tcIssue
    obtain ⟨q, hq⟩ := meetStep_some (e := env k t) (s := s) (i := .tcLd sh false ds a o hh) (x := tmemAt v 0 o) (ord := false) (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) (rest := []) (so := some (((ds.zip (tcPack false ((List.range ls.length).map fun j => (Val.num 0).loaded 4 (Pick.all.num j)))).foldl (fun t (d, n) => t.set d n) s))) (ok := ArgOk (tmemAt v 0 o) fun _ => none) hm1 hv hf
    exact bind_ex hq ⟨_, rfl⟩
  exact N.takes (N.valid_of hl hq)

theorem flatMapM_isSome {α β : Type} {f : α → Option (List β)} : ∀ {xs : List α}, (∀ a ∈ xs, (f a).isSome) → (xs.flatMapM f).isSome
  | [], _ => by simp
  | a :: xs, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (.head _))
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (flatMapM_isSome (xs := xs) fun x hx => h x (.tail _ hx))
    simp only [List.flatMapM_cons, hb, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

namespace World

theorem in16_loc (W : World k C) {t : Thread k} {v : Nat} (h : in16 (rk t) v = true) : ∃ o, v = adr t.1 o ∧ o % 16 = 0 ∧ o + 16 ≤ smBytes := by
  simp only [in16, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h
  exact ⟨v % 2 ^ 24 - 1024, by rw [adr_def]; unfold rk at h; omega, by omega, by omega⟩

/-- Only the last eight warps come to the epilogue's lines. -/
theorem late_bits : ((List.range 3163).all fun j => !within [(3340, 5767), (6492, 6502)] (3340 + j) || Nat.beq (roleAt (3340 + j) % 2 ^ 16) 0) = true := by decide +kernel
theorem late_warps {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) (hw : within [(3340, 5767), (6492, 6502)] (W.pc t i) = true) : 8 ≤ wp t := by
  have h1 : 3340 ≤ W.pc t i := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hw; omega
  have h2 := List.all_eq_true.1 late_bits (W.pc t i - 3340) (List.mem_range.2 (by omega))
  rw [show 3340 + (W.pc t i - 3340) = W.pc t i by omega, hw, Bool.not_true, Bool.false_or, Nat.beq_eq] at h2
  by_contra h3
  have h4 := role hi hp h
  have h5 := Nat.testBit_mod_two_pow (roleAt (W.pc t i)) 16 (2 * wp t + rk t)
  have := rk_lt t
  rw [h2, h4, Nat.zero_testBit, decide_eq_true (by omega)] at h5; cases h5

/-- **What every meeting line needs of its operands is there.** -/
theorem sided {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hm : (line (W.pc t i)).2.mask.isSome) (hp : W.Past t i) (hc : W.Clean t i) : SideV (env k t) (W.st t i) (line (W.pc t i)).2 := by
  have hi : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hok := List.all_eq_true.1 full_ok _ (List.mem_range.2 N.lt)
  obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
  have hl2 : line (W.pc t i) = (g, i1) := hl
  have hform := List.all_eq_true.1 meet_forms _ (List.mem_range.2 N.lt)
  unfold fullOk at hok
  rw [hl] at hok hform
  rw [hl2] at hm ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hform
  obtain ⟨hform, rfl⟩ := hform.resolve_left (by intro h; rw [h] at hm; cases hm)
  have hclu := clu_at hi.le hc
  have cl : ∀ {p x}, W.pc t i = p → p < tlen → tab [(0, 119, 0), (119, 120, 1), (120, 278, 2), (278, 279, 3)] p = some x → ((W.st t i).clu : Int) = x := fun {p x} h3 h4 h5 => by
    rw [hclu]
    exact (W.way t).pot clu_pot hi.le (by rw [show (W.st t i).pc = p from h3]; exact h4) (by rw [show (W.st t i).pc = p from h3]; exact h5)
  -- a tried operand
  have op : ∀ {a : Src Nat} {P : (w r l : Nat) → (Nat → Nat) → Nat → Bool}, 24 ≤ (W.st t i).pc ∧ (W.st t i).pc < 6503 → ((rd (bankAt (W.st t i).pc) a).any fun t0 => tryAt (W.st t i).pc t0 P) = true → ∃ v σ, (W.st t i).val (env k t) a = some v ∧ P (wp t) (rk t) (ln t) σ v = true := fun h24 h => by
    rw [Option.any_eq_true] at h
    obtain ⟨tm, h1, h2⟩ := h
    obtain ⟨σ, h3, -⟩ := tried hi hp h24 h2
    exact ⟨_, σ, rd_ok N.win N.lt32 N.on.2 h1, h3⟩
  cases i1 with
  | cluArrive w =>
    simp only [Bool.or_eq_true, Nat.beq_eq] at hok
    show (W.st t i).clu % 2 = 0
    rcases hok with h | h
    · have := cl h (by decide) (x := 0) (by decide); omega
    · have := cl h (by decide) (x := 2) (by decide); omega
  | cluWait =>
    simp only [Bool.or_eq_true, Nat.beq_eq] at hok
    show (W.st t i).clu % 2 = 1
    rcases hok with h | h
    · have := cl h (by decide) (x := 1) (by decide); omega
    · have := cl h (by decide) (x := 3) (by decide); omega
  | bar b n f =>
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hok
    obtain ⟨⟨h24, h1⟩, h2⟩ := hok
    obtain ⟨v, _, h3, h4⟩ := op h24 h1
    obtain ⟨v', _, h5, h6⟩ := op h24 h2
    simp only [blt_dec, decide_eq_true_eq] at h4
    simp only [Nat.beq_eq] at h6
    refine ⟨?_, fun v0 h0 => ?_⟩
    · unfold TState.barId
      rw [h3]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [dite_eq_left h4]; rfl
    · rw [h5] at h0; cases h0
      unfold Env.barCount
      split
      · rfl
      · rfl
  | stmatrix n tr a xs =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hok
    show xs.length ∈ [1, 2, 4]
    rcases hok.1.1.1.2 with h | h <;> rw [h.2] <;> decide
  | alloc a n =>
    rw [Nat.beq_eq] at hok
    have hl3 : line (W.st t i).pc = _ := (congrArg line hok).trans (show line 146 = (none, .alloc (.disp 116 32 0) (.reg 117)) from rfl)
    rw [hl] at hl3; cases hl3
    have e1 := val hi hp hok (by decide) _ _ early_sites.1 (fun _ => rfl)
    have e2 := val hi hp hok (by decide) _ _ early_sites.2 (fun _ => rfl)
    exact ⟨_, _, alloc_valid W.set N hl (o := 229760) (by unfold smBytes; decide) (by decide) (by rw [e1, adr_def]; rfl) e2⟩
  | dealloc a n =>
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hok
    exact ⟨_, _, dealloc_valid W.set N hl (val hi hp rfl hok.1.1 _ _ hok.1.2 (fun _ => rfl)) (val hi hp rfl hok.1.1 _ _ hok.2 (fun _ => rfl))⟩
  | setmaxnreg => exact ⟨_, _, maxn_valid N hl⟩
  | tcLd sh pk ds a o hh =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, rfl⟩, rfl⟩, rfl⟩, h24a⟩, h24b⟩, h2⟩ := hok
    have h24 := And.intro h24a h24b
    have h2 := tc_all (p := (W.st t i).pc) (by obtain ⟨q, h3, h4⟩ := List.any_eq_true.1 h2; rw [Nat.beq_eq] at h4; rw [h4]; exact h3)
    unfold tcOk at h2
    rw [hl] at h2
    obtain ⟨v, _, h3, h4⟩ := op h24 h2
    refine ⟨_, _, tcld_valid W.set N hl h3 fun j hj => ?_⟩
    simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h4
    have hln : (env k t).lane.val = ln t := Setup.lane t
    have hlt := ln_lt t
    have htid : (env k t).tid % wgThreads / 32 = wp t % 4 := by rw [env_tid]; change t.2.val % 128 / 32 = t.2.val / 32 % 4; omega
    rw [htid, hln]
    simp only [TcShape.off, tmemAt, tmemLane, reduceCtorEq, false_and, ite_false]
    have hj8 : j < 8 := by omega
    obtain ⟨⟨h5, h6⟩, h7⟩ := h4
    have h8 : wp t % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize ln t = l at *
    generalize wp t % 4 = w at *
    obtain ⟨b, c0, hb, hc0, rfl⟩ : ∃ b c0, b < 2 ∧ c0 ≤ 496 ∧ v = 2097152 * w + 1048576 * b + c0 := ⟨v / 2 ^ 20 % 2, v % 2 ^ 16, Nat.mod_lt _ (by decide), h7, by omega⟩
    clear h5 h6 h7 h3 cl
    obtain ⟨a1, e1, he1, ha1, rfl⟩ : ∃ a1 e1, e1 < 4 ∧ a1 < 8 ∧ l = 4 * a1 + e1 := ⟨l / 4, l % 4, Nat.mod_lt _ (by decide), by omega, by omega⟩
    rw [show (4 * a1 + e1) / 4 = a1 by omega, show (4 * a1 + e1) % 4 = e1 by omega]
    have key : ∀ y z, y < 16 → z < 16 → ((((2097152 * w + 1048576 * b + c0 + 2 ^ 16 * 0 + 0) % 2 ^ 32) + 2 ^ 16 * y + z) % 2 ^ 32) = 2097152 * w + 1048576 * b + 65536 * y + (c0 + z) := fun y z hy hz => by omega
    interval_cases j <;> simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at key ⊢ <;>
      (rw [key _ _ (by omega) (by omega)]; refine ⟨?_, ?_, ?_⟩ <;> omega)
  | _ => trivial

theorem _root_.Lachesis.MegaMoeEightGpus.shared_task : sharedVar (ans 3092 0) = false ∧ sharedVar (ans 3092 1) = false ∧ ∀ v ∈ basis, sharedVar v = true := by decide +kernel
/-- The loads of a rank's number: their lanes may ask for different ranks. -/
theorem _root_.Lachesis.MegaMoeEightGpus.ranks_apart : ∀ p ∈ [352, 389, 426, 476, 642, 1068, 5339, 5357, 5375, 5392, 5520, 5538, 5556, 5574, 5706, 5724, 5742, 5760, 5795], sharedVar (ans p 0) = false ∧ (Instr.dsts (line p).2).length = 1 := by decide +kernel

/-- **Lanes that come to a load of the task or of a parameter together leave it with the same.** -/
theorem spec_all {t u : Thread k} {i i' : Nat} (hm : Mate t u) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t (i + 1)) (hp' : W.Past u (i' + 1)) (hc : W.Clean t (i + 1)) (hc' : W.Clean u (i' + 1)) (hT : Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i i') (hpc : W.pc t i = W.pc u i') (hs : Spec (W.pc t i)) :
    Alike (W.pc t i) (W.st t (i + 1)) (W.st u (i' + 1)) := by
  intro kk dd hd hv
  rcases hs with hs | hs | ⟨g, sem, w0, ds, a, hs⟩
  · obtain ⟨x, m, a, hx⟩ := infos_all hs
    obtain ⟨hcon, n, h1, h2⟩ := info hx hi (hp i (Nat.lt_succ_self i)) (hp.mono (by omega)) rfl
    obtain ⟨hcon', n', h1', h2'⟩ := info hx hi' (hp' i' (Nat.lt_succ_self i')) (hp'.mono (by omega)) hpc.symm
    have hlp : lp t = lp u := by unfold lp rk; rw [hm.1, hm.2]
    have htg : together (lp t).K = true := lp_ok t (fun L => together L.K = true) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    have hn : n = n' := by
      have := hT.cnt _ htg
      have h3 : cnt (W.st u) (lp t).K i' = rnd W u i' := by rw [hlp]
      change rnd W t i = _ at this; omega
    subst hn
    have hk : kk < m := by
      have h := List.all_eq_true.1 infos_ok _ hx
      simp only [Bool.and_eq_true] at h
      have h := h.1.1.1.1.1
      split at h
      · rename_i ds s hl
        rw [hl] at hd
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        rw [← h.1.1]; exact (List.getElem?_eq_some_iff.1 hd).1
      · cases h
    obtain ⟨w, y, dj, g1, g2, g3, g4⟩ := h2 kk hk
    obtain ⟨w', y', dj', g1', g2', g3', g4'⟩ := h2' kk hk
    rw [hd] at g3 g3'
    cases g3; cases g3'
    rw [← hm.1] at g1'
    obtain rfl := slot_unique g1 g1'
    rw [g2] at g2'; cases g2'
    rw [g4, g4']
  · have e1 := spin_regs hi (hp.mono (by omega)) hs
    have e2 := spin_regs hi' (hp'.mono (by omega)) (hpc ▸ hs)
    obtain ⟨s0, s1, s2⟩ := shared_task
    obtain ⟨s3, s4⟩ := same_task hi hi' hs (hpc ▸ hs) fun v hv => hT.same v (s2 v hv)
    rw [s3, s4] at e1
    rw [hs] at hd hv
    have hdl : Instr.dsts (line 3092).2 = [2438, 2439, 2297, 2298, 2299, 2300, 2301, 2302] := by rfl
    rw [hdl] at hd
    have hk : kk < 8 := (List.getElem?_eq_some_iff.1 hd).1
    have fin : ∀ x ∈ [(2297, 3072), (2298, 7168), (2299, 2), (2300, 0), (2301, W.ρ u i' 139937), (2302, W.ρ u i' 139938)], x.1 = dd → (W.st t (i + 1)).regs dd = (W.st u (i' + 1)).regs dd := fun x hx h => by
      rw [← h, e1 x hx, e2 x hx]
    interval_cases kk
    · rw [s0] at hv; cases hv
    · rw [s1] at hv; cases hv
    · cases hd; exact fin (2297, 3072) (by simp) rfl
    · cases hd; exact fin (2298, 7168) (by simp) rfl
    · cases hd; exact fin (2299, 2) (by simp) rfl
    · cases hd; exact fin (2300, 0) (by simp) rfl
    · cases hd; exact fin (2301, W.ρ u i' 139937) (by simp) rfl
    · cases hd; exact fin (2302, W.ρ u i' 139938) (by simp) rfl
  · have hpl := List.all_eq_true.1 par_loads _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem hi)).lt)
    rw [show line (W.st t i).pc = _ from hs] at hpl
    have go : ∀ {p j o w x}, ParLd p j o w x → W.pc t i = p → (W.st t (i + 1)).regs dd = (W.st u (i' + 1)).regs dd := fun {p j o w x} P h => by
      obtain ⟨⟨a, hl, -⟩, -⟩ := id P
      have e1 := World.param P hi (hp i (Nat.lt_succ_self i)) (hp.mono (by omega)) h
      have e2 := World.param P hi' (hp' i' (Nat.lt_succ_self i')) (hp'.mono (by omega)) (hpc ▸ h)
      rw [h, hl] at hd
      match kk, hd with
      | 0, hd => cases hd; rw [e1, e2]
      | kk + 1, hd => simp [Instr.dsts] at hd
    obtain ⟨p, hpl, hpe⟩ := List.any_eq_true.1 hpl
    rw [Nat.beq_eq] at hpe
    have hpe : W.pc t i = p := hpe
    rcases List.mem_append.1 hpl with hpl | hpl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact go p117 hpe
      · exact go p286 hpe
      · exact go p323 hpe
      · exact go p444 hpe
      · exact go p860 hpe
      · exact go p1109 hpe
      · exact go p3118 hpe
      · exact go p5207 hpe
      · exact go p5790 hpe
      · exact go p5800 hpe
      · exact go p5830 hpe
    · exfalso
      obtain ⟨h1, h2⟩ := ranks_apart p hpl
      rw [hpe] at hd hv
      have : kk < 1 := h2 ▸ (List.getElem?_eq_some_iff.1 hd).1
      obtain rfl : kk = 0 := by omega
      rw [h1] at hv; cases hv

theorem prem_valid (W : World k C) {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hm : (line (W.pc t i)).2.mask.isSome) (hp : W.Past t i) (hc : W.Clean t i) : Valid (env k t) (W.st t i) r (W.st t (i + 1)) := by
  have N := W.nx hr
  obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
  have hs := sided hr hm hp hc
  have hform := List.all_eq_true.1 meet_forms _ (List.mem_range.2 N.lt)
  rw [show line (W.pc t i) = (g, i1) from hl] at hm hs
  rw [hl] at hform
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hform
  obtain ⟨hform2, rfl⟩ := hform.resolve_left (by intro h; rw [h] at hm; cases hm)
  exact N.meets_valid hl hm hform2 hs (W.set.lanes t)

/-- **What every warp is owed is so.** -/
theorem prem (W : World k C) : Prem W fun _ _ => True where
  mate := fun _ _ => trivial
  down := fun _ _ => trivial
  spec := fun hm _ hi hi' hp hp' hc hc' hT hpc hs => spec_all hm hi hi' hp hp' hc hc' hT hpc hs
  valid := fun hr hm _ hp hc => prem_valid W hr hm hp hc
  side := by
    intro t i r hr hm _ hp hc hmates hfull
    have hs := sided hr hm hp hc
    have N := W.nx hr
    have hi : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
    obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
    have hl2 : line (W.pc t i) = (g, i1) := hl
    have hok := List.all_eq_true.1 full_ok _ (List.mem_range.2 N.lt)
    unfold fullOk at hok
    rw [hl] at hok
    rw [hl2] at hm hs ⊢
    cases i1 with
    | stmatrix n tr a xs =>
      refine ⟨hs, fun {l o y} hme => ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨rfl, hn⟩, h24a⟩, h24b⟩, hb⟩ := hok
      have h24 := And.intro h24a h24b
      have hv := (W.prem_valid hr (by rw [hl2]; exact hm) hp hc)
      have hg : g = none := by
        obtain ⟨a1, b1, h1⟩ := hme
        obtain ⟨st, h2, -⟩ := Option.bind_eq_some_iff.1 h1
        exact bare N hv hl (List.mem_of_getElem? h2)
      subst hg
      obtain ⟨v0, ws, told, pick, rest, so, h0, h1, h2⟩ := N.rec_stm hl hv
      have args : ∀ q f, y q = some f → ∃ o1, f.arg = adr t.1 o1 ∧ o1 % 16 = 0 ∧ o1 + 16 ≤ smBytes := fun q f hq => by
        obtain ⟨u, i', g1, g2, g3, g4, g5, g6, r', g7, l', y', g8⟩ := hmates hme q f hq
        have N' := W.nx g7
        have hl' : line (W.st u i').pc = (none, .stmatrix n true a xs) := (congrArg line g6).trans hl
        obtain ⟨-, -, -, -, hv'⟩ := meets_at g7 g8
        obtain ⟨v', ws', told', pick', rest', so', h7, h8, h9⟩ := N'.rec_stm hl' hv'
        obtain ⟨h10, -⟩ := meet_arg h8 (fun st hst l o y hm => by
          rcases h9 with rfl | ⟨ls, -, rfl⟩
          · cases hst
          · rw [List.mem_singleton.1 hst] at hm
            obtain ⟨_, -, h⟩ := List.mem_map.1 hm; cases h) g8
        have hrk : rk u = rk t := by unfold rk; rw [← g1.1]
        have hin : in16 (rk u) v' = true := by
          rcases hb with hb | ⟨h23, hb⟩
          · rw [Option.any_eq_true] at hb
            obtain ⟨tm, h11, h12⟩ := hb
            rw [show (W.st t i).pc = (W.st u i').pc from g6.symm] at h11 h12 h24
            obtain ⟨σ, h13, -⟩ := tried g3 g4 h24 h12
            have h14 := rd_ok N'.win N'.lt32 N'.on.2 h11
            rw [h7] at h14; rw [Option.some.inj h14]; exact h13
          · rw [Option.any_eq_true] at hb
            obtain ⟨tm, h11, h12⟩ := hb
            rw [Bool.and_eq_true] at h12
            rw [show (W.st t i).pc = (W.st u i').pc from g6.symm] at h11 h23
            have h14 := rd_ok N'.win N'.lt32 N'.on.2 h11
            have h24' : 24 ≤ W.pc u i' ∧ W.pc u i' < 6503 := by rw [g6]; exact h24
            rw [h7, only_eval h12.1, held held2818 g3 g4 h23 (by omega)] at h14
            have h16 := late_warps g3 g4 h24' h23
            have h17 := W.wp_lt u
            have h18 : wp u ∈ [8, 9, 10, 11, 12, 13, 14, 15] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
            rw [Option.some.inj h14]
            exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h12.2 _ h18) _ (List.mem_range.2 (rk_lt u))) _ (List.mem_range.2 (ln_lt u))
        obtain ⟨o1, h19, h20, h21⟩ := in16_loc W hin
        refine ⟨o1, ?_, h20, h21⟩
        rw [h10]
        change v' = _
        rw [h19, adr_def, adr_def, show u.1.val % 2 = t.1.val % 2 from hrk]
      have hmok : (env k t).matrixOk xs.length y = true := by
        unfold Env.matrixOk
        refine List.all_eq_true.2 fun q _ => ?_
        rw [Bool.or_eq_true]
        right
        cases hf : y q with
        | none => rfl
        | some f =>
          obtain ⟨o1, h3, h4, h5⟩ := args q f hf
          simp only [Option.all_some]
          rw [h3, W.set.bytesOwn t (al := 16) (n := 16) h5 (by decide) h4 (by decide)]; rfl
      obtain ⟨-, hy⟩ := meet_arg h1 (fun st hst l o y hm => by
        rcases h2 with rfl | ⟨ls, -, rfl⟩
        · cases hst
        · rw [List.mem_singleton.1 hst] at hm
          obtain ⟨_, -, h⟩ := List.mem_map.1 hm; cases h) hme
      have hsites : MeetOk (W.st t i) told.ins = true := by
        unfold MeetOk Offers.all
        refine List.all_eq_true.2 fun q _ => ?_
        rw [← hy]
        cases hf : y q with
        | none => rfl
        | some f =>
          obtain ⟨u, i', g1, g2, g3, g4, g5, g6, r', g7, l', y', g8⟩ := hmates hme q f hf
          have := (meets_at g7 g8).2.2.1
          simp only [Option.all_some, beq_iff_eq]
          rw [this]; exact g6
      have full : ∀ q, (y q).isSome := by
        refine hfull ?_ hme
        obtain ⟨-, h7, -⟩ := meetStep_read h1
        dsimp only at h7
        rw [N.whole hl rfl] at h7
        rw [hsites, ← hy, hmok] at h7
        simp only [Bool.and_self, ite_true] at h7
        split at h7 <;> rw [← h7] <;> exact ⟨1, _, _, rfl⟩
      refine ⟨?_, hmok⟩
      unfold Env.matrixCells
      refine flatMapM_isSome fun mm hmm => Front.mapM_isSome fun x hx => ?_
      rw [List.mem_range] at hmm hx
      simp only [matrixCoord, ite_true]
      have hln := (env k t).lane.isLt
      have hq : 8 * mm + (2 * ((env k t).lane.val % 4) + x % 2) < 32 := by rcases hn with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      rw [dite_eq_left hq]
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (full ⟨_, hq⟩)
      obtain ⟨o1, h3, h4, h5⟩ := args _ f hf
      rw [hf, Option.bind_some, h3, adr_add]
      have : (4 / n = 4 ∧ n = 1) ∨ (4 / n = 2 ∧ n = 2) := by rcases hn with ⟨h, -⟩ | ⟨h, -⟩ <;> subst h <;> simp
      rcases this with ⟨h6, rfl⟩ | ⟨h6, rfl⟩
      · rw [W.set.bytesOwn t (al := 1) (n := 1) (by omega) (by decide) (Nat.mod_one _) (by decide)]; rfl
      · rw [W.set.bytesOwn t (al := 2) (n := 2) (by omega) (by decide) (by omega) (by decide)]; rfl
    | _ => first | exact hs | trivial

/-- **Every meeting of every warp goes well**, whatever the threads issue past a line that fails. -/
theorem all_good (W : World k C) {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hm : (line (W.pc t i)).2.mask.isSome) (hd : W.Done t i) (hp : W.Past t i) : r.fails = false :=
  (prem W).good _ hr hm hd hp trivial rfl
theorem clean (W : World k C) {t : Thread k} {i : Nat} (hp : W.Past t i) : W.Clean t i := fun hj hr hm => W.all_good hr hm (hp _ hj) (hp.mono hj.le)
end World
end Lachesis.MegaMoeEightGpus
