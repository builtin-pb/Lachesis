import Kernels.MegaMoe.Sched
import Kernels.MegaMoe.Params
import Proofs.Kit.Loops

/-! # The buffer's address, and the scheduler's last wait before a task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem d117 : domOk 117 [(118, 5930)] = true := by decide +kernel

namespace World

/-- Where the buffer lies, in the launch. -/
abbrev _root_.Lachesis.MegaMoe.bufA (k : KLaunch) : Nat := Arr.buffer.addr k

/-- **The buffer's address**, as every thread has it from line 118 on. -/
theorem buf {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 118 ≤ W.pc t i) (hl : W.pc t i < len) : W.ρ t i 1036 = bufA k := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d117 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h, hl⟩) hl
  have h4 := World.param p117 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  have h5 := T.gave (i := j) (by omega) (k := 0) (r := 103) (by rw [h2]; rfl) (by decide)
  rw [h2, h4] at h5
  have h6 := T.hold_ans (K := 117) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 117 0) = _
  rw [h6, h5]; exact W.set.host.buffer.1

theorem buf_room (W : World k d C) : k.Buffer (bufA k) 371311872 ∧ bufA k + 371311872 ≤ 2 ^ 64 ∧ 16 ∣ bufA k := by
  have ht := congrArg (·[0]?) W.set.host.tensors
  simp only [List.getElem?_map, List.map_cons, List.getElem?_cons_zero] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  have ha : bufA k = B.base := by unfold bufA Arr.addr; rw [show Arr.nth .buffer = 0 from rfl, hB]; rfl
  have hm := List.mem_of_getElem? hB
  have h64 := fun A hA => (W.set.admits.below A hA).le
  have := h64 B hm
  have hs : B.size = 371311872 := hs
  refine ⟨⟨B, hm, by omega, by omega⟩, by omega, W.set.host.aligned .buffer⟩

/-- **What the scheduler has after its last wait before a task of the second matrix.** -/
theorem spin_regs {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.Clean t i) (hpc : W.pc t i = 2677) :
    ∀ x ∈ [(1040, 2048), (1041, 2), (1042, 0), (960, W.ρ t i 137889), (961, W.ρ t i 137890), (1039, 2048)], (W.st t (i + 1)).regs x.1 = some x.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : line (W.st t i).pc = _ := (congrArg line hpc).trans (show line 2677 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2064 (.disp 947 64 0) [(.setp .lt 32 false, 2065, [.reg 2064, .reg 2060]), (.mov, 1040, [.imm 2048]), (.mov, 1041, [.imm 2]), (.mov, 1042, [.imm 0]), (.mov, 960, [.reg 1999]), (.mov, 961, [.reg 2000]), (.mov, 1039, [.reg 1040])] 2065 true) by rfl)
  have hbk : bankAt (W.st t i).pc = bankAt 2677 := congrArg bankAt hpc
  have e1 := rd_ok N.win N.lt32 N.on.2 (a := .disp 947 64 0) (t := .disp (.binary (.add 64) (.var 1036) (.lit 32)) 64 0) (by rw [hbk]; rfl)
  have e2 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1999) (t := .var 137889) (by rw [hbk]; rfl)
  have e3 := rd_ok N.win N.lt32 N.on.2 (a := .reg 2000) (t := .var 137890) (by rw [hbk]; rfl)
  have e4 := rd_ok N.win N.lt32 N.on.2 (a := .reg 2060) (t := .binary (.add 32) (.binary (.shl 32) (.var 137890) (.lit 3)) (.lit 8)) (by rw [hbk]; rfl)
  have hb := buf hi.le hp (by omega) N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hm := claim_ok hi hp hc hpc
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
  simp only [Term.eval, ofInt_add, op_add, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb] at e1 e2 e3 e4
  rw [show ((bufA k + 32) % 2 ^ 64 + 0) % 2 ^ 64 = bufA k + 32 by omega] at e1
  generalize W.ρ t i 137889 = m1 at *
  generalize W.ρ t i 137890 = m2 at *
  generalize hn0 : (m2 * 2 ^ 3 % 2 ^ 32 + 8) % 2 ^ 32 = n0 at e4
  have hpos : 0 < n0 % 2 ^ 32 := by omega
  let bd : LoopBody Nat := [(.setp .lt 32 false, 2065, [.reg 2064, .reg 2060]), (.mov, 1040, [.imm 2048]), (.mov, 1041, [.imm 2]), (.mov, 1042, [.imm 0]), (.mov, 960, [.reg 1999]), (.mov, 961, [.reg 2000]), (.mov, 1039, [.reg 1040])]
  let cb : LoopBody Nat := [(.setp .lt 32 false, 1, [.reg 0, .imm n0]), (.mov, 2, [.imm 2048]), (.mov, 3, [.imm 2]), (.mov, 4, [.imm 0]), (.mov, 5, [.imm m1]), (.mov, 6, [.imm m2]), (.mov, 7, [.reg 2])]
  have r1 : (W.st t i).regs 1999 = some m1 := e2
  have r2 : (W.st t i).regs 2000 = some m2 := e3
  have r3 : (W.st t i).regs 2060 = some n0 := e4
  obtain ⟨cnd, hcl⟩ : ∃ cnd, Cond.loop (env k d t) (W.st t i) 2064 bd 2065 true = some cnd := by
    refine Option.isSome_iff_exists.1 ?_
    simp [Cond.loop, closeBody, bd, Src.reg?, TState.val, r1, r2, r3, Option.filter]
  have hit : ∀ x, ∃ s1, iter (env k d t) (W.st t i) 2064 bd x = some s1 ∧ s1.regs 2065 = some (if x % 2 ^ 32 < n0 % 2 ^ 32 then 1 else 0) ∧ ∀ y ∈ [(1040, 2048), (1041, 2), (1042, 0), (960, m1), (961, m2), (1039, 2048)], s1.regs y.1 = some y.2 := fun x => by
    have u1 : ∀ xs, (AluOp.setp .lt 32 false).unspec xs = none := fun _ => rfl
    have u2 : ∀ xs, AluOp.mov.unspec xs = none := fun _ => rfl
    refine ⟨_, by simp only [iter, bd, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, r2, r3, u1, u2, op_mov, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_, ?_⟩
    · simp; exact op_lt 32 x n0
    · simp
  have hby := W.set.glBytes t hB (a := bufA k + 32) (w := 4) (by omega) (by omega) (by decide) (by omega)
  have hev : cnd.eval (.num 0) = some false := by
    obtain ⟨s1, h1, h2, -⟩ := hit 0
    rw [Cond.loop_iter hcl (by simp [bd]) 0, h1, Option.bind_some, h2, ite_eq_left (by rw [Nat.zero_mod]; exact hpos)]; rfl
  obtain ⟨q, hq⟩ : ∃ q, (Instr.spin (.strong .relaxed .sys) (.sp .global) 4 2064 (.disp 947 64 0) bd 2065 true).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ ⟨fun _ => 0, fun _ _ _ => none⟩ = some q := by
    simp only [Instr.step]
    refine bind_ex e1 (bind_ex hby (bind_ex hcl (bind_ex (a := ()) ?_ ⟨_, rfl⟩)))
    rw [guard_iff]; exact ⟨by decide, hev⟩
  have hv := N.takes (N.valid_of hl hq)
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  have h := (Prod.mk.inj (Option.some.inj h)).2
  intro y hy
  obtain ⟨s1, h1, -, h2⟩ := hit ((told.own 1).loaded 4 (pick.num 1))
  rw [← h]
  change (((iter (env k d t) (W.st t i) 2064 bd ((told.own 1).loaded 4 (pick.num 1))).getD (W.st t i)).adv).regs y.1 = _
  rw [h1]; exact h2 y hy
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.spin_regs
