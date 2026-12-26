import Kernels.MegaMoeEightGpus.Loops
import Proofs.Kit.Loops

/-!
# The polls have their step

A poll reads a word again and again; the model gives it a step where the word is there and some number of its size keeps the thread waiting. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A poll of a word that is there, which some number `z` keeps waiting, has its step. -/
theorem Nx.spin_go {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {sm : Strength Rd} {w u x : Nat} {a : Src Nat} {body : LoopBody Nat} (hl : line s.pc = (none, .spin sm (.sp .global) w u a body x true)) {v : Nat} {ls : List Loc}
    (h1 : s.val e a = some v) (h2 : e.bytes (.sp .global) w w v = some ls) (hx : x ∈ u :: body.map (·.2.1)) (hcl : (Cond.loop e s u body x true).isSome) (z : Nat) (hz : z < 2 ^ (8 * w)) (hit : ∃ s1 m, iter e s u body z = some s1 ∧ s1.regs x = some m ∧ m ≠ 0) : Valid e s r s' := by
  obtain ⟨cnd, hcl⟩ := Option.isSome_iff_exists.1 hcl
  obtain ⟨s1, m, h3, h4, h5⟩ := hit
  have hev : cnd.eval (.num z) = some false := by
    rw [Cond.loop_iter hcl hx z, h3, Option.bind_some, h4]
    simp [h5]
  obtain ⟨q, hq⟩ : ∃ q, (Instr.spin sm (.sp .global) w u a body x true).step e s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ ⟨fun _ => z, fun _ _ _ => none⟩ = some q := by
    simp only [Instr.step]
    refine bind_ex h1 (bind_ex h2 (bind_ex hcl (bind_ex (a := ()) ?_ ⟨_, rfl⟩)))
    rw [guard_iff]; exact ⟨hz, hev⟩
  exact N.takes (N.valid_of hl hq)

theorem l491 : line 491 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.sys)) (Win.sp (Space.global)) 8 355 (Src.disp 354 64 0) [(AluOp.and 64, 356, [Src.reg 355, Src.imm 18446744069414584320]), (AluOp.setp (Cmp.ne) 64 false, 357, [Src.reg 356, Src.imm 34359738368])] 357 true) := by rfl
theorem l512 : line 512 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.sys)) (Win.sp (Space.global)) 8 376 (Src.disp 375 64 0) [(AluOp.and 64, 377, [Src.reg 376, Src.imm 18446744069414584320]), (AluOp.setp (Cmp.ne) 64 false, 378, [Src.reg 377, Src.imm 34359738368])] 378 true) := by rfl
theorem l588 : line 588 = (none, Instr.spin (Strength.strong (Rd.relaxed) (Scope.sys)) (Win.sp (Space.global)) 8 437 (Src.disp 436 64 0) [(AluOp.and 64, 438, [Src.reg 437, Src.imm 18446744069414584320]), (AluOp.setp (Cmp.ne) 64 false, 439, [Src.reg 438, Src.imm 4294967296])] 439 true) := by rfl
theorem l623 : line 623 = (none, Instr.spin (Strength.strong (Rd.relaxed) (Scope.sys)) (Win.sp (Space.global)) 4 471 (Src.disp 470 64 0) [(AluOp.setp (Cmp.eq) 32 false, 472, [Src.reg 471, Src.imm 0])] 472 true) := by rfl
theorem l658 : line 658 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.gpu)) (Win.sp (Space.global)) 4 506 (Src.disp 505 64 0) [(AluOp.setp (Cmp.lt) 32 false, 507, [Src.reg 506, Src.reg 501])] 507 true) := by rfl
theorem l981 : line 981 = (none, Instr.spin (Strength.strong (Rd.relaxed) (Scope.sys)) (Win.sp (Space.global)) 8 729 (Src.disp 728 64 0) [(AluOp.and 64, 730, [Src.reg 729, Src.imm 18446744069414584320]), (AluOp.setp (Cmp.ne) 64 false, 731, [Src.reg 730, Src.imm 4294967296])] 731 true) := by rfl
theorem l1050 : line 1050 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.gpu)) (Win.sp (Space.global)) 4 781 (Src.disp 103 64 0) [(AluOp.xor 32, 782, [Src.reg 781, Src.reg 780]), (AluOp.setp (Cmp.gt) 32 true, 783, [Src.reg 782, Src.imm 4294967295])] 783 true) := by rfl
theorem l1082 : line 1082 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.sys)) (Win.sp (Space.global)) 4 808 (Src.disp 794 64 0) [(AluOp.xor 32, 809, [Src.reg 808, Src.reg 807]), (AluOp.setp (Cmp.ne) 32 false, 810, [Src.reg 809, Src.imm 8])] 810 true) := by rfl
theorem l1342 : line 1342 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.gpu)) (Win.sp (Space.global)) 4 1017 (Src.disp 1016 64 0) [(AluOp.setp (Cmp.ne) 32 false, 1018, [Src.reg 1017, Src.reg 1013])] 1018 true) := by rfl
theorem l1348 : line 1348 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.gpu)) (Win.sp (Space.global)) 4 1022 (Src.disp 1021 64 0) [(AluOp.setp (Cmp.ne) 32 false, 1023, [Src.reg 1022, Src.imm 48])] 1023 true) := by rfl
theorem l1387 : line 1387 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.gpu)) (Win.sp (Space.global)) 8 1058 (Src.disp 1049 64 0) [(AluOp.setp (Cmp.ne) 32 false, 1059, [Src.reg 1052, Src.imm 0]), (AluOp.selp, 1060, [Src.imm 0, Src.imm 281474976710655, Src.reg 1059]), (AluOp.xor 64, 1051, [Src.reg 1058, Src.reg 1060]), (AluOp.shl 32, 1061, [Src.reg 1050, Src.imm 1]), (AluOp.shr 64 false, 1062, [Src.reg 1051, Src.reg 1061]), (AluOp.and 64, 1063, [Src.reg 1062, Src.imm 3]), (AluOp.setp (Cmp.ne) 64 false, 1064, [Src.reg 1063, Src.imm 0])] 1064 true) := by rfl
theorem l2721 : line 2721 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.sys)) (Win.sp (Space.global)) 8 2089 (Src.disp 2088 64 0) [(AluOp.and 64, 2090, [Src.reg 2089, Src.imm 18446744069414584320]), (AluOp.setp (Cmp.ne) 64 false, 2091, [Src.reg 2090, Src.imm 34359738368])] 2091 true) := by rfl
theorem l2743 : line 2743 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.sys)) (Win.sp (Space.global)) 8 2111 (Src.disp 2110 64 0) [(AluOp.and 64, 2112, [Src.reg 2111, Src.imm 18446744069414584320]), (AluOp.setp (Cmp.ne) 64 false, 2113, [Src.reg 2112, Src.imm 34359738368])] 2113 true) := by rfl
theorem l3089 : line 3089 = (none, Instr.spin (Strength.strong (Rd.relaxed) (Scope.sys)) (Win.sp (Space.global)) 4 2434 (Src.disp 2146 64 0) [(AluOp.madLo 32, 2435, [Src.reg 2175, Src.imm 12, Src.imm 12]), (AluOp.setp (Cmp.lt) 32 false, 2436, [Src.reg 2434, Src.reg 2435])] 2436 true) := by rfl
theorem l3092 : line 3092 = (none, Instr.spin (Strength.strong (Rd.relaxed) (Scope.sys)) (Win.sp (Space.global)) 4 2438 (Src.disp 2147 64 0) [(AluOp.setp (Cmp.lt) 32 false, 2439, [Src.reg 2438, Src.reg 2435]), (AluOp.mov, 2297, [Src.imm 3072]), (AluOp.mov, 2298, [Src.imm 7168]), (AluOp.mov, 2299, [Src.imm 2]), (AluOp.mov, 2300, [Src.imm 0]), (AluOp.mov, 2301, [Src.reg 2181]), (AluOp.mov, 2302, [Src.reg 2175])] 2439 true) := by rfl
theorem l3487 : line 3487 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.gpu)) (Win.sp (Space.global)) 4 2784 (Src.disp 2782 64 0) [(AluOp.setp (Cmp.ne) 32 false, 2785, [Src.reg 2784, Src.reg 2783]), (AluOp.mov, 2779, [Src.imm 1870732032]), (AluOp.mov, 2780, [Src.imm 983040]), (AluOp.mov, 2781, [Src.reg 9])] 2785 true) := by rfl
theorem l5784 : line 5784 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.gpu)) (Win.sp (Space.global)) 4 5141 (Src.disp 5138 64 0) [(AluOp.xor 32, 5142, [Src.reg 5141, Src.reg 5140]), (AluOp.setp (Cmp.gt) 32 true, 5143, [Src.reg 5142, Src.imm 4294967295])] 5143 true) := by rfl
theorem l5857 : line 5857 = (none, Instr.spin (Strength.strong (Rd.acquire) (Scope.sys)) (Win.sp (Space.global)) 8 5206 (Src.disp 5204 64 0) [(AluOp.setp (Cmp.ne) 64 false, 5207, [Src.reg 5206, Src.imm 0])] 5207 true) := by rfl

/-- What a poll leaves in the registers: what its body makes of some number. -/
theorem Nx.spin_gives {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {sm : Strength Rd} {sp : Win} {w u x : Nat} {a : Src Nat} {body : LoopBody Nat} {pos : Bool} (hl : line s.pc = (none, .spin sm sp w u a body x pos)) (hv : Valid e s r s') :
    ∃ z, s'.regs = ((iter e s u body z).getD s).regs := by
  obtain ⟨told, pick, hs⟩ := N.step_of hl hv
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨_, -, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨_, -, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨_, -, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨_, -, hs⟩ := hs
  exact ⟨_, by rw [← (Prod.mk.inj (Option.some.inj hs)).2]; rfl⟩

/-- The polls. -/
def pollLs : List Nat := [491, 512, 588, 623, 658, 981, 1050, 1082, 1342, 1348, 1387, 2721, 2743, 3089, 3092, 3487, 5784, 5857]
theorem polls_all : ((List.range len).all fun p => match line p with | (_, .spin ..) => pollLs.any (Nat.beq p) | _ => true) = true := by decide +kernel

section
variable {e : Env Nat Loc} {s : State}
theorem un_and (w : Nat) (xs : List Nat) : (AluOp.and w).unspec xs = none := rfl
theorem un_xor (w : Nat) (xs : List Nat) : (AluOp.xor w).unspec xs = none := rfl
theorem un_shl (w : Nat) (xs : List Nat) : (AluOp.shl w).unspec xs = none := rfl
theorem un_shr (w : Nat) (g : Bool) (xs : List Nat) : (AluOp.shr w g).unspec xs = none := rfl
theorem un_mad (w : Nat) (xs : List Nat) : (AluOp.madLo w).unspec xs = none := rfl
theorem un_setp (c : Cmp) (w : Nat) (g : Bool) (xs : List Nat) : (AluOp.setp c w g).unspec xs = none := rfl
theorem un_mov (xs : List Nat) : AluOp.mov.unspec xs = none := rfl
theorem un_selp (xs : List Nat) : AluOp.selp.unspec xs = none := rfl
end
theorem xor_low (n : Nat) : (n % 2 ^ 32 ^^^ n) % 2 ^ 32 = 0 := by rw [Nat.xor_mod_two_pow, Nat.mod_mod, Nat.xor_self]
theorem other (n : Nat) : ∃ z < 2, z % 2 ^ 32 ≠ n % 2 ^ 32 := by
  by_cases h : n % 2 ^ 32 = 0
  · exact ⟨1, by decide, by rw [h]; decide⟩
  · exact ⟨0, by decide, fun h' => h h'.symm⟩

variable {k : Job} {C : Calls} {W : World k C}
/-- What one round of a poll leaves, in the values that its registers had. -/
macro "round" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, un_and, un_xor, un_shl, un_shr, un_mad, un_setp, un_mov, un_selp, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, $ts,*]; rfl))

theorem quot_small (x : Nat) : (x % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 * (2454267027 % 2 ^ 32) / 2 ^ 32) % 2 ^ 32 / 2 ^ 2 < 335544320 := by
  have h : x % 2 ^ 32 / 2 ^ 1 < 2 ^ 31 := by omega
  generalize x % 2 ^ 32 / 2 ^ 1 = y at *
  rw [show (2454267027 : Nat) % 2 ^ 32 = 2454267027 by decide, Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show y * 2454267027 / 2 ^ 32 < 2 ^ 32 by omega)]
  omega
def ringT (v : Nat) : Term := .binary (.setp .ge 32 false) (.var v) (.binary (.mulLo 32) (.binary (.add 32) (.var 21980) (.var 22156)) (.lit 14))
def quotT (v : Nat) : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.shr 32 false) (.var v) (.lit 1)) (.lit 2454267027)) (.lit 2)
theorem quot_lt (ρ : Valuation) (v : Nat) : (quotT v).eval ρ < 335544320 := by
  simp only [quotT, Term.eval, op_hi, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)]
  exact quot_small _
theorem own2995 : ((List.range len).all fun q => !ownBy q 139938 || Nat.beq q 2995) = true := by decide +kernel
theorem d3005 : domOk 3005 [(3006, 3093)] = true := by decide +kernel

/-- The scheduler's second tickets: a ticket that is one names a tile that is small. -/
theorem head2965 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = 2965) : (ringT 23724).eval (W.ρ t i) = 0 → W.ρ t i 139425 < 335544320 := by
  refine head_inv W (R := fun i => (ringT 23724).eval (W.ρ t i) = 0 → W.ρ t i 139425 < 335544320) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ h0 => ?_) hi hpc
  have hpr : W.pc t j = 2955 ∨ W.pc t j = 2964 := by
    have h : predT 2965 = [2955, 2964] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  rcases hpr with h | h
  · have c := (took_br hj h (r := 2313) (q := 2965) (c := ringT 23724) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    have k : ∀ v ∈ [23724, 21980, 22156], W.ρ t (j + 1) v = W.ρ t j v := fun v hv => keep_ans W hj (by revert v; decide) (.inl (by rw [h]; revert v; decide))
    simp only [ringT, Term.eval, k _ (show 23724 ∈ _ by decide), k _ (show 21980 ∈ _ by decide), k _ (show 22156 ∈ _ by decide)] at h0
    exact absurd h0 c
  · rw [edge_far W hj h hq (edge_eq% 2964 2965) (v := 139425) (u := quotT 23724) (by find) (by decide)]; exact quot_lt _ _
theorem head2995 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = 2995) : W.ρ t i 139936 = 0 → W.ρ t i 139938 < 335544320 := by
  refine head_inv W (R := fun i => W.ρ t i 139936 = 0 → W.ρ t i 139938 < 335544320) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ h0 => ?_) hi hpc
  have hpr : W.pc t j = 2968 ∨ W.pc t j = 2983 ∨ W.pc t j = 2994 := by
    have h : predT 2995 = [2968, 2983, 2994] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  rcases hpr with h | h | h
  · have e0 := edge_far W hj h hq (edge_eq% 2968 2995) (v := 139936) (u := ringT 23724) (by find) (by decide)
    have e1 := edge_far W hj h hq (edge_eq% 2968 2995) (v := 139938) (by find) (by decide)
    rw [e0] at h0; rw [e1]
    obtain ⟨m, st⟩ := at_head W (q := 2965) hj.le h (by decide) (by decide +kernel) (by decide)
    have := head2965 (i := j - (2968 - 2965)) (by omega) m
    rw [← st 139425 (by decide)] at this
    refine this ?_
    simp only [ringT, Term.eval, st 23724 (by decide), st 21980 (by decide), st 22156 (by decide)] at h0 ⊢; exact h0
  · rw [edge_far W hj h hq (edge_eq% 2983 2995) (v := 139936) (by find) (by decide)] at h0; cases h0
  · rw [edge_far W hj h hq (edge_eq% 2994 2995) (v := 139938) (u := quotT 23940) (by find) (by decide)]; exact quot_lt _ _
/-- **The tile whose first products the scheduler waits for** is small. -/
theorem tile_small {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : 3006 ≤ W.pc t i ∧ W.pc t i < 3093) : W.ρ t i 139938 < 335544320 := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d3005 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact hpc) (by change W.pc t i < 6503; omega)
  have far : ∀ m, j < m → m ≤ i → W.pc t m ≠ 2995 := fun m a b => by
    have := h3 m a b
    change within _ (W.pc t m) = true at this
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
  rw [T.hold (H := 2995) (v := 139938) (fun q hq ho => by
      have := List.all_eq_true.1 own2995 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hi far]
  refine head_inv W (R := fun j => W.ρ t j 139938 < 335544320) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr _ => ?_) (q := 3005) (by omega) h2
  have h : W.pc t j = 3004 := by
    have h : predT 3005 = [3004] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  have c := (took_br hj h (r := 2313) (q := 3093) (c := .var 139936) (by decide +kernel) (by decide +kernel)).2 (by rw [hq]; decide)
  obtain ⟨m, st⟩ := at_head W (q := 2995) hj.le h (by decide) (by decide +kernel) (by decide)
  have := head2995 (i := j - (3004 - 2995)) (by omega) m
  rw [← st 139936 (by decide), ← st 139938 (by decide)] at this
  rw [T.keep hj (by rw [show (W.st t j).pc = 3004 from h]; decide) (by rw [show (W.st t (j + 1)).pc = 3005 from hq]; decide +kernel)]
  exact this c

theorem wait_lt {n : Nat} (h : 0 < n % 2 ^ 32) : AluOp.apply (.setp .lt 32 false) [0, n] ≠ 0 := by rw [op_lt, ite_eq_left (by rw [Nat.zero_mod]; exact h)]; decide
theorem wait_mad {n : Nat} (h : n < 335544320) : 0 < AluOp.apply (.madLo 32) [n, 12, 12] % 2 ^ 32 := by rw [op_mad, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
/-- A row behind the ring's first round waits for more than nothing. -/
theorem wait_ring {P : Nat} (h : AluOp.apply (.setp .lt 32 false) [P, 122880] = 0) : 0 < AluOp.apply (.mulLo 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [AluOp.apply (.min 32 false) [P, 840959], 559241], 4], 48] % 2 ^ 32 := by
  rw [op_lt] at h
  have h := ite01 h
  rw [op_mul, op_shr _ _ _ (by decide) (by decide), op_hi, op_min]
  have h5 : min (P % 2 ^ 32) (840959 % 2 ^ 32) % 2 ^ 32 = min (P % 2 ^ 32) 840959 := by omega
  have h6 : 122880 ≤ min (P % 2 ^ 32) 840959 ∧ min (P % 2 ^ 32) 840959 ≤ 840959 := by omega
  rw [h5]; generalize min (P % 2 ^ 32) 840959 = y at h6
  clear h h5
  rw [show (559241 : Nat) % 2 ^ 32 = 559241 by decide, Nat.mod_eq_of_lt (show y * 559241 / 2 ^ 32 < 2 ^ 32 by omega)]
  have h7 : 1 ≤ y * 559241 / 2 ^ 32 / 2 ^ 4 ∧ y * 559241 / 2 ^ 32 / 2 ^ 4 ≤ 6 := by omega
  generalize y * 559241 / 2 ^ 32 / 2 ^ 4 = q at *
  omega
/-- The scheduler's first wait before a task of a second matrix, and what it leaves for the second. -/
theorem poll3089 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h4 : W.pc t i = 3089) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) ∧ W.ρ t (i + 1) 24813 = (W.ρ t i 139938 * 12 + 12) % 2 ^ 32 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l3089
  have r1 : (W.st t i).regs 2175 = some (Term.eval (W.ρ t i) (.var 139938)) := N.on.2 (by rw [show (W.st t i).pc = 3089 from h4]; decide +kernel)
  have hs := tile_small hi.le (by omega)
  have hb := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  obtain ⟨-, h64, h128⟩ := buf_room W W.set.gpu
  have hsz : At.size = 3699186432 := rfl
  have h1 := rd_ok N.win N.lt32 N.on.2 (a := .disp 2146 64 0) (t := .disp (.binary (.add 64) (.var 1036) (.lit 28)) 64 0) (by rw [show (W.st t i).pc = 3089 from h4]; decide +kernel)
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at h1
  simp only [Term.eval, op_add, hb] at h1 r1
  have h2 : InBuf k C (((C.buffer k.r k.r + 28) % 2 ^ 64 + 0) % 2 ^ 64) 4 := by
    refine ⟨k.r, W.set.gpu, ?_, ?_, ?_, by decide⟩ <;> omega
  have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    generalize W.ρ t i 139938 = n at r1 hs
    exact N.spin_go hl' h1 (h2.bytes W) (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1]) 0 (by decide) ⟨_, _, by round [r1], rfl, wait_lt (wait_mad hs)⟩
  refine ⟨hv, ?_⟩
  obtain ⟨z, hz⟩ := N.spin_gives hl' hv
  have g := (W.way t).gave hi (k := 1) (r := 2435) (by rw [show (W.st t i).pc = 3089 from h4]; decide +kernel) (by decide)
  rw [show (W.st t i).pc = 3089 from h4] at g
  change W.ρ t (i + 1) (ans 3089 1) = _
  rw [g, hz]
  generalize W.ρ t i 139938 = n at r1
  have : ∃ s1, iter (env k t) (W.st t i) 2434 [(AluOp.madLo 32, 2435, [Src.reg 2175, Src.imm 12, Src.imm 12]), (AluOp.setp (Cmp.lt) 32 false, 2436, [Src.reg 2434, Src.reg 2435])] z = some s1 ∧ s1.regs 2435 = some (AluOp.apply (.madLo 32) [n, 12, 12]) := ⟨_, by round [r1], rfl⟩
  obtain ⟨s1, h5, h6⟩ := this
  rw [h5, Option.getD_some, h6, op_mad]; rfl
theorem told3092 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 3092) : W.ρ t i 24813 = (W.ρ t i 139938 * 12 + 12) % 2 ^ 32 := by
  have T := W.way t
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 3089) hi.le hpc (by decide) (by decide +kernel) (by decide)
  have h := (poll3089 (i := i - (3092 - 3089)) (by omega) (hp.mono (Nat.sub_le ..)) m2).2
  have e1 := T.still' (q := 3090) hi.le hpc (by decide) (by decide +kernel) (by decide) (t := .var 24813) (by decide)
  have e2 := T.still' (q := 3089) hi.le hpc (by decide) (by decide +kernel) (by decide) (t := .var 139938) (by decide)
  simp only [Term.eval] at e1 e2
  rw [e1, e2, ← h]; congr 1; omega
/-- Where the bits of a step are not clear yet, their number is one of a word's, and some word keeps the thread waiting. -/
theorem bits_wait {n q y : Nat} (c : AluOp.apply (.setp .eq 64 false) [AluOp.apply (.and 64) [AluOp.apply (.shr 64 false) [y, AluOp.apply (.shl 32) [q, 1]], 3], 0] = 0) :
    AluOp.apply (.shl 32) [q, 1] < 64 ∧ ∃ z < 2 ^ (8 * 8), AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [AluOp.apply (.shr 64 false) [AluOp.apply (.xor 64) [z, AluOp.apply .selp [0, 281474976710655, AluOp.apply (.setp .ne 32 false) [n, 0]]], AluOp.apply (.shl 32) [q, 1]], 3], 0] ≠ 0 := by
  have shr : ∀ a b, AluOp.apply (.shr 64 false) [a, b] = (a % 2 ^ 64) / 2 ^ Nat.min (b % 2 ^ 32) 64 := fun a b => by
    have : AluOp.apply (.shr 64 false) [a, b] = (a % 2 ^ 64) >>> Nat.min (b % 2 ^ 32) 64 := rfl
    rw [this, Nat.shiftRight_eq_div_pow]
  have hs32 : AluOp.apply (.shl 32) [q, 1] < 2 ^ 32 := by rw [op_shl _ _ _ (by decide) (by decide)]; exact Nat.mod_lt _ (by decide)
  generalize AluOp.apply (.shl 32) [q, 1] = s at *
  have hs : s < 64 := by
    by_contra h
    rw [shr, Nat.mod_eq_of_lt hs32, show Nat.min s 64 = 64 from Nat.min_eq_right (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))] at c
    exact absurd c (by decide)
  have hm : ∃ m < 2 ^ 64, AluOp.apply .selp [0, 281474976710655, AluOp.apply (.setp .ne 32 false) [n, 0]] = m := by
    rw [op_sel]; split <;> exact ⟨_, by decide, rfl⟩
  obtain ⟨m, hm, e⟩ := hm
  rw [e]
  have h2 : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  refine ⟨hs, m ^^^ 2 ^ s, Nat.xor_lt_two_pow hm h2, ?_⟩
  rw [op_xor, show (m ^^^ 2 ^ s) ^^^ m = 2 ^ s by rw [Nat.xor_comm m, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero], Nat.mod_eq_of_lt h2, shr, Nat.mod_eq_of_lt hs32, show Nat.min s 64 = s from Nat.min_eq_left hs.le, Nat.mod_eq_of_lt h2, Nat.div_self (Nat.two_pow_pos s)]
  decide

theorem World.poll_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hlt : W.pc t i < 6503) {g : Guard Nat} {sm : Strength Rd} {sp : Win} {w u x : Nat} {a : Src Nat} {body : LoopBody Nat} {pos : Bool} (hl : line (W.pc t i) = (g, .spin sm sp w u a body x pos))
    (ha : ∃ v, (W.st t i).val (env k t) a = some v ∧ InBuf k C v w) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 polls_all _ (List.mem_range.2 N.lt)
  rw [show line (W.st t i).pc = _ from hl] at h
  obtain ⟨p, h3, h4⟩ := List.any_eq_true.1 h
  rw [Nat.beq_eq] at h4
  have h4 : W.pc t i = p := h4
  obtain ⟨v, h1, h2⟩ := ha
  have h2 := h2.bytes W (t := t)
  have R : ∀ {r : Nat} {tm : Term}, look (bankAt p) r = some tm → (W.st t i).regs r = some (tm.eval (W.ρ t i)) := fun hr => N.on.2 (by rw [show (W.st t i).pc = p from h4]; exact hr)
  rw [h4] at hl
  simp only [pollLs, List.mem_cons, List.not_mem_nil, or_false] at h3
  rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [l491] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l491
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · rw [l512] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l512
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · rw [l588] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l588
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · rw [l623] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l623
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · rw [l658] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l658
    have r1 := R (r := 501) (tm := .binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.min 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 5100) (.var 106403)) (.lit 192) (.binary (.sub 32) (.binary (.sub 32) (.var 105889) (.var 106402)) (.binary (.mulLo 32) (.var 5100) (.var 106912)))) (.lit 840959)) (.lit 559241)) (.lit 4)) (.lit 48)) (by rfl)
    have c := passed_br (q := 650) (r := 492) (z := 659) (c := .binary (.setp .lt 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 5100) (.var 106403)) (.lit 192) (.binary (.sub 32) (.binary (.sub 32) (.var 105889) (.var 106402)) (.binary (.mulLo 32) (.var 5100) (.var 106912)))) (.lit 122880)) hi.le h4 (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval] at c r1
    have hn := wait_ring c
    generalize AluOp.apply (.mulLo 32) [_, 48] = n at r1 hn
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1]) 0 (by decide) ⟨_, _, by round [r1], rfl, wait_lt hn⟩
  · rw [l981] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l981
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · rw [l1050] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l1050
    have r1 := R (r := 780) (by rfl)
    generalize Term.eval (W.ρ t i) _ = n at r1
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1]) (n % 2 ^ 32) (Nat.mod_lt _ (by decide)) ⟨_, _, by round [r1], rfl, by
      show AluOp.apply _ [AluOp.apply (.xor 32) [n % 2 ^ 32, n], _] ≠ 0
      rw [op_xor, xor_low]; decide⟩
  · rw [l1082] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l1082
    have r1 := R (r := 807) (by rfl)
    generalize Term.eval (W.ρ t i) _ = n at r1
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1]) (n % 2 ^ 32) (Nat.mod_lt _ (by decide)) ⟨_, _, by round [r1], rfl, by
      show AluOp.apply _ [AluOp.apply (.xor 32) [n % 2 ^ 32, n], _] ≠ 0
      rw [op_xor, xor_low]; decide⟩
  · rw [l1342] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l1342
    have r1 := R (r := 1013) (by rfl)
    generalize Term.eval (W.ρ t i) _ = n at r1
    obtain ⟨z, hz, hz'⟩ := other n
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1]) z (hz.trans (by decide)) ⟨_, _, by round [r1], rfl, by
      show AluOp.apply (.setp .ne 32 false) [z, n] ≠ 0
      rw [op_ne, ite_eq_left hz']; decide⟩
  · rw [l1348] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l1348
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · rw [l1387] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l1387
    have r1 := R (r := 1052) (tm := .binary (.and 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 9892) (.lit 3435973837)) (.lit 9)) (.lit 1)) (by decide +kernel)
    have r2 := R (r := 1050) (tm := .var 119969) (by decide +kernel)
    have c := passed_br (q := 1386) (r := 1057) (z := 1389) (c := .binary (.setp .eq 64 false) (.binary (.and 64) (.binary (.shr 64 false) (.var 119971) (.binary (.shl 32) (.var 119969) (.lit 1))) (.lit 3)) (.lit 0)) hi.le h4 (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval] at c r2
    generalize Term.eval (W.ρ t i) _ = n at r1
    generalize W.ρ t i 119969 = q at c r2
    generalize W.ρ t i 119971 = y at c
    obtain ⟨hs, z, hz, hg⟩ := bits_wait (n := n) c
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1, r2]) z hz ⟨_, _, by round [r1, r2], rfl, hg⟩
  · rw [l2721] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l2721
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · rw [l2743] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l2743
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 0 (by decide) ⟨_, _, rfl, rfl, by decide⟩
  · exact (poll3089 hi hp h4).1
  · rw [l3092] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l3092
    have r1 := R (r := 2435) (tm := .var 24813) (by decide +kernel)
    have r2 := R (r := 2181) (tm := .var 139937) (by decide +kernel)
    have r3 := R (r := 2175) (tm := .var 139938) (by decide +kernel)
    have hs := tile_small hi.le (by omega)
    simp only [Term.eval] at r1 r2 r3
    have hn := told3092 hi hp h4
    have hn' : 0 < W.ρ t i 24813 % 2 ^ 32 := by rw [hn]; have := wait_mad hs; rwa [op_mad] at this
    generalize W.ρ t i 24813 = n at r1 hn'
    generalize W.ρ t i 139937 = n2 at r2
    generalize W.ρ t i 139938 = n3 at r3
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1, r2, r3]) 0 (by decide) ⟨_, _, by round [r1, r2, r3], rfl, wait_lt hn'⟩
  · rw [l3487] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l3487
    have r1 := R (r := 2783) (by rfl)
    have r2 := R (r := 9) (by rfl)
    generalize Term.eval (W.ρ t i) _ = n at r1
    generalize Term.eval (W.ρ t i) _ = n2 at r2
    obtain ⟨z, hz, hz'⟩ := other n
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1, r2]) z (hz.trans (by decide)) ⟨_, _, by round [r1, r2], rfl, by
      show AluOp.apply (.setp .ne 32 false) [z, n] ≠ 0
      rw [op_ne, ite_eq_left hz']; decide⟩
  · rw [l5784] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l5784
    have r1 := R (r := 5140) (by rfl)
    generalize Term.eval (W.ρ t i) _ = n at r1
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter, r1]) (n % 2 ^ 32) (Nat.mod_lt _ (by decide)) ⟨_, _, by round [r1], rfl, by
      show AluOp.apply _ [AluOp.apply (.xor 32) [n % 2 ^ 32, n], _] ≠ 0
      rw [op_xor, xor_low]; decide⟩
  · rw [l5857] at hl; cases hl
    have hl' : line (W.st t i).pc = _ := (congrArg line h4).trans l5857
    exact N.spin_go hl' h1 h2 (by simp) (by simp [Cond.loop, closeBody, Src.reg?, TState.val, Option.filter]) 1 (by decide) ⟨_, _, rfl, rfl, by decide⟩
end Lachesis.MegaMoeEightGpus
