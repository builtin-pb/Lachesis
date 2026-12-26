import Kernels.MegaMoe.TaskV
import Kernels.MegaMoe.GNum

/-! # What a thread's numbers are, whatever it is told

The ranges that rest on nothing but the widths of what is read, a warp's own shuffles, and the parameters; and by them where each line stores. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def plainR : List (Nat × Iv) := [(4036, ⟨0, 0, 8388607, 1, 0⟩), (6172, ⟨0, 0, 2534655, 1, 0⟩), (103072, ⟨0, 0, 18912, 32, 0⟩), (104096, ⟨0, 0, 18912, 32, 0⟩), (104864, ⟨0, 0, 4294967295, 1, 0⟩), (105121, ⟨0, 0, 4294967295, 1, 0⟩), (105122, ⟨0, 0, 4294967295, 1, 0⟩), (105125, ⟨0, 0, 21119, 1, 0⟩), (105128, ⟨0, 0, 4294967295, 1, 0⟩), (105129, ⟨0, 0, 4294967280, 16, 0⟩), (105130, ⟨0, 0, 4294967295, 1, 0⟩), (105132, ⟨0, 0, 4294967295, 1, 0⟩), (105133, ⟨0, 0, 4294967295, 1, 0⟩), (105376, ⟨0, 0, 4294967295, 1, 0⟩), (105377, ⟨0, 0, 4294967295, 1, 0⟩), (105378, ⟨0, 0, 4294967295, 1, 0⟩), (105379, ⟨0, 0, 4294967295, 1, 0⟩), (105632, ⟨0, 0, 4294967295, 1, 0⟩), (105633, ⟨0, 0, 4294967295, 1, 0⟩), (105634, ⟨0, 0, 4294967295, 1, 0⟩), (105635, ⟨0, 0, 4294967295, 1, 0⟩), (109728, ⟨0, 0, 4294967280, 16, 0⟩), (110241, ⟨0, 0, 21119, 1, 0⟩), (114336, ⟨0, 0, 4294967295, 1, 0⟩), (114337, ⟨0, 0, 4294967295, 1, 0⟩), (114338, ⟨0, 0, 4294967295, 1, 0⟩), (114339, ⟨0, 0, 4294967295, 1, 0⟩), (114340, ⟨0, 0, 4294967295, 1, 0⟩), (114592, ⟨0, 0, 4294967295, 1, 0⟩), (114848, ⟨0, 0, 4294967295, 1, 0⟩), (115616, ⟨0, 0, 4294967295, 1, 0⟩), (115617, ⟨0, 0, 4294967295, 1, 0⟩), (115872, ⟨0, 0, 4294967295, 1, 0⟩), (116128, ⟨0, 0, 4294967295, 1, 0⟩), (116384, ⟨0, 0, 4294967295, 1, 0⟩), (140448, ⟨0, 0, 1, 1, 0⟩)]
def plainG : List (Nat × Iv) := [(2500, ⟨0, 0, 0, 4294967296, 0⟩), (2596, ⟨0, 0, 0, 4294967296, 0⟩), (2660, ⟨0, 0, 4294967295, 1, 0⟩), (2868, ⟨0, 0, 18446744073709551615, 1, 0⟩), (2940, ⟨0, 0, 4294967295, 1, 0⟩), (3380, ⟨0, 0, 4294967295, 1, 0⟩), (3852, ⟨0, 0, 21119, 1, 0⟩), (5068, ⟨0, 0, 4294967280, 16, 0⟩), (5420, ⟨0, 0, 4294967295, 1, 0⟩), (6012, ⟨0, 0, 21119, 1, 0⟩), (7012, ⟨0, 0, 572662304, 1, 0⟩), (7108, ⟨0, 0, 0, 4294967296, 0⟩), (9252, ⟨0, 0, 4294967295, 1, 0⟩), (23468, ⟨0, 0, 4294967295, 1, 0⟩), (43468, ⟨0, 0, 0, 4294967296, 0⟩), (2084, ⟨0, 0, 17280, 1, 0⟩), (43516, ⟨0, 0, 17280, 1, 0⟩)]
theorem plainR_ok : (plainR.all fun x => rangeOk facts (plainR ++ plainG) x) = true := by decide +kernel
theorem plainG_ok : (plainG.all givenOk) = true := by decide +kernel
theorem plainF_ok : (facts.all fun x => factOk facts (plainR ++ plainG) x) = true := by decide +kernel
/-- The loads of a word at the head: an address there, on its size. -/
def headLd (p : Nat) : Bool := match line p with
  | (none, .ld .weak (.sp .global) w [x] a) | (none, .spin _ (.sp .global) w x a _ _ _) => Nat.ble 118 p && [1, 2, 4, 8, 16].any (Nat.beq w) && (rd (bankAt p) a).any fun t => (rngAt (allAt facts (plainR ++ plainG) p) p [] t).any (·.le ⟨1, 0, 192314112 - w, w, 0⟩)
  | _ => false
theorem headLd_ok : ([265, 320, 346, 1144, 1199].all headLd) = true := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem plain_lines : line 320 = (none, .ld .weak (.sp .global) 4 [229] (.disp 228 64 192106752)) ∧ line 1144 = (none, .ld .weak (.sp .global) 4 [850] (.disp 174 64 16)) ∧ line 346 = (none, .spin (.strong .acquire .sys) (.sp .global) 8 248 (.disp 247 64 0) [(.setp .lt 64 false, 249, [.reg 248, .imm 4294967296])] 249 true) ∧
    line 355 = (none, .alu (.div 32 false) 257 [.reg 256, .reg 254]) ∧ line 665 = (none, .alu (.div 32 false) 500 [.reg 467, .reg 292]) ∧ line 469 = (none, .shfl .idx 352 353 (.reg 284) (.reg 272) (.imm 31) (.imm 4294967295)) ∧ line 739 = (none, .shfl .idx 559 560 (.reg 284) (.reg 272) (.imm 31) (.imm 4294967295)) ∧
    line 864 = (none, .redux (.add 32) 0 657 (.reg 655) (.reg 656)) ∧ line 410 = (none, .shfl .idx 304 305 (.reg 303) (.reg 294) (.imm 31) (.imm 4294967295)) ∧ line 621 = (none, .shfl .idx 292 461 (.reg 460) (.reg 294) (.imm 31) (.imm 4294967295)) := by decide +kernel
def blkD : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 104864) (.lit 239)) (.lit 2290649225)) (.lit 7)
theorem plain_ops : rd (bankAt 469) (.reg 284) = some (.var 105125) ∧ rd (bankAt 739) (.reg 284) = some (.var 110241) ∧ ((rd (bankAt 621) (.reg 460)).any fun t => match strip t with | .ternary .selp (.binary (.and 32) _ (.lit 4294967280)) (.lit 0) _ => true | _ => false) = true ∧
    ((rd (bankAt 864) (.reg 655)).any fun t => match strip t with | .ternary .selp z (.lit 0) _ => sameT z blkD | _ => false) = true := by decide +kernel
theorem and_16 (x : Nat) : (x &&& 4294967280) % 2 ^ 32 % 2 ^ 32 ≤ 4294967280 ∧ 16 ∣ (x &&& 4294967280) % 2 ^ 32 % 2 ^ 32 := by
  have h1 : x &&& 4294967280 ≤ 4294967280 := Nat.and_le_right
  rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.and_mod_two_pow, show 4294967280 % 2 ^ 4 = 0 by decide, Nat.and_zero]

namespace World
/-- What a load of one word at the head gives. -/
theorem ld_head {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {w x : Nat} {a : Src Nat} (hl : line (W.pc t i) = (none, .ld .weak (.sp .global) w [x] a)) {v : Nat} (ha : (W.st t i).val (env k d t) a = some v) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 192314112) (h3 : v % w = 0) (h4 : 0 < w) :
    ∃ (e : W.E) (n : Nat), W.H.ev e = .own t (t, i) 0 (.acc ⟨gl k v w, .read .weak .ret (.num n)⟩) ∧ (W.st t (i + 1)).regs x = some (n % 2 ^ (8 * w)) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hB := (buf_room W).1
  have hb : (env k d t).bytes (.sp .global) w w v = some (gl k v w) := W.set.glBytes t hB h1 (by omega) h4 h3
  have he : (env k d t).elems (.sp .global) w [x].length v = some [gl k v w] := by
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨_, g1, g2⟩ := hb
    simp only [Env.elems, List.length_singleton, Nat.mul_one, g1, Option.bind_eq_bind, Option.bind_some, List.range_one, List.mapM_cons, List.mapM_nil, Nat.zero_mul, Nat.add_zero, g2, Option.pure_def]
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .global) w [x] a).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
      simp only [Instr.step, loadStep, ha, Option.bind_eq_bind, Option.bind_some, he, Option.pure_def]; exact ⟨_, rfl⟩
    exact N.takes (N.valid_of hl hq)
  obtain ⟨v', ls, u, pk, g1, g2, g3, g4⟩ := N.rec_ld hl hv
  rw [ha] at g1; cases g1
  rw [he] at g2; cases g2
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [g3]; rfl) : ownAt W.runs t i 0 0 = some (.acc ⟨gl k v w, .read .weak .ret (u 0)⟩))
  obtain ⟨n, hn⟩ := head_read W (e := e) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads, Op.mapR]) fun l hl => by
    have hl : l ∈ gl k v w := by simp only [Exec.In, Exec.fp, hev] at hl; exact hl
    obtain ⟨j, h5, h6⟩ := mem_gl hl
    exact ⟨v + j - bufA k, by omega, by rw [show bufA k + (v + j - bufA k) = v + j by omega]; exact h6⟩
  have hu : u 0 = .num n := by simpa [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR] using hn
  refine ⟨e, n, by rw [hev, hu], ?_⟩
  rw [g4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, TState.adv, set_regs, ite_true, hu, Val.loaded]

/-- What a poll of a word gives: a number that ends the loop. -/
theorem spin_head {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {w x y wd m : Nat} {a : Src Nat} {sm : Strength Rd} {cm : Cmp} (hl : line (W.pc t i) = (none, .spin sm (.sp .global) w x a [(.setp cm wd false, y, [.reg x, .imm m])] y true)) (hxy : x ≠ y) {v : Nat} (ha : (W.st t i).val (env k d t) a = some v) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 371311872) (h3 : v % w = 0) (h4 : 0 < w)
    (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ (e : W.E) (n : Nat) (c : Cond), W.H.ev e = .own t (t, i) 1 (.acc ⟨gl k v w, .read sm (.wait c) (.num n)⟩) ∧ AluOp.apply (.setp cm wd false) [n, m] = 0 ∧ (W.st t (i + 1)).regs x = some (n % 2 ^ (8 * w)) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hB := (buf_room W).1
  have hb : (env k d t).bytes (.sp .global) w w v = some (gl k v w) := W.set.glBytes t hB h1 (by omega) h4 h3
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h5]; rfl) : ownAt W.runs t i 1 0 = some (.acc ⟨gl k v w, .read sm (.wait c) (told.own 1)⟩))
  have hans := W.ha.blocks_answers hev rfl
  have hc : c.eval (told.own 1) = some true := by simpa [Op.answers] using hans
  obtain ⟨n, hn⟩ : ∃ n, told.own 1 = .num n := by
    unfold Cond.loop at g3
    obtain ⟨cb, -, g3⟩ := Option.bind_eq_some_iff.1 g3
    cases g3
    cases hz : told.own 1 <;> rw [hz] at hc <;> first | exact ⟨_, rfl⟩ | cases hc
  have hit : ∀ z, iter (env k d t) (W.st t i) x [(.setp cm wd false, y, [.reg x, .imm m])] z = some (((W.st t i).set x z).set y (AluOp.apply (.setp cm wd false) [z, m])) := fun z => by
    have u1 : ∀ xs, (AluOp.setp cm wd false).unspec xs = none := fun _ => rfl
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true]; rfl
  refine ⟨e, n, c, by rw [hev, hn], ?_, ?_⟩
  · rw [hn, Cond.loop_iter g3 (by simp) n, hit, Option.bind_some] at hc
    simpa [TState.set] using hc
  · rw [← h6, hn]
    simp only [Val.loaded, hit, Option.getD_some, TState.adv, TState.set, hxy, ite_false, ite_true]

/-- **A thread's plain numbers are in their ranges, whatever it was told.** -/
theorem plain_given (W : World k d C) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → Given W plainG t i := by
  intro i
  induction i with
  | zero => intro _ _ j hj; omega
  | succ i ih =>
    intro hi hp j hj x hx hne
    by_cases hji : j < i
    · exact ih (by omega) (hp.mono (by omega)) j hji x hx hne
    obtain rfl : j = i := by omega
    have hjl : j < (W.runs t).length := by omega
    have hpj : W.Past t j := hp.mono (by omega)
    have hd : W.Done t j := hp j (by omega)
    have hW := wide plainF_ok plainR_ok plainG_ok hjl.le hpj (ih (by omega) hpj)
    have hlt : x.1 < 100000 := (by decide +kernel : ∀ x ∈ plainG, x.1 < 100000) x hx
    obtain ⟨c1, c2, c3⟩ := ans_change W hjl hlt hne
    obtain ⟨l320, l1144, l346, l355, l665, l469, l739, l864, l410, l621⟩ := plain_lines
    obtain ⟨o469, o739, o621, o864⟩ := plain_ops
    have addr : ∀ {p : Nat} {w : Nat} {a : Src Nat}, W.pc t j = p → headLd p = true → ((∃ x, line p = (none, .ld .weak (.sp .global) w [x] a)) ∨ ∃ sm x b y pos, line p = (none, .spin sm (.sp .global) w x a b y pos)) → ∃ v, (W.st t j).val (env k d t) a = some v ∧ bufA k ≤ v ∧ v + w ≤ bufA k + 192314112 ∧ v % w = 0 ∧ 0 < w := fun {p w a} hpc hok hl => by
      have key : Nat.ble 118 p = true ∧ [1, 2, 4, 8, 16].any (Nat.beq w) = true ∧ (rd (bankAt p) a).any (fun t => (rngAt (allAt facts (plainR ++ plainG) p) p [] t).any (·.le ⟨1, 0, 192314112 - w, w, 0⟩)) = true := by
        unfold headLd at hok
        rcases hl with ⟨x, hl⟩ | ⟨sm, x, b, y, pos, hl⟩ <;> rw [hl] at hok <;> simpa only [Bool.and_eq_true, and_assoc] using hok
      obtain ⟨g1, g2, g3⟩ := key
      rw [ble_dec, decide_eq_true_eq] at g1
      have hK := known (T := allAt facts (plainR ++ plainG) p) hjl hpj (by rw [hpc]; exact g1) (fun _ _ => rfl) (fit hjl.le hpj (by rw [hpc]; exact le_trans (by decide) g1)).1.small fun x hx => (List.mem_append.1 hx).elim (fun h => hW.2 ((W.way t).pc_lt hjl) x (by rw [hpc]; exact h)) (hW.1 x)
      rw [hpc] at hK
      obtain ⟨tm, g4, g5⟩ := (Option.any_eq_true _ _).1 g3
      obtain ⟨r, g6, g7⟩ := (Option.any_eq_true _ _).1 g5
      obtain ⟨y, y1, -, y3, y4⟩ := le_ok (hK.at_ (starts_ok W t) (by simp) g6) g7
      have N := W.nx (List.getElem?_eq_getElem hjl)
      have hw : w ∣ 16 ∧ 0 < w ∧ w ≤ 16 := by
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at g2
        rcases g2 with h | h | h | h | h <;> rw [h] <;> decide
      rw [starts_one] at y1
      have y3 : y ≤ 192314112 - w := y3
      have y4 : y % w = 0 := by have : y % w = 0 % w := y4; rw [this, Nat.zero_mod]
      refine ⟨_, rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t j).pc = p from hpc]; exact g4), ?_⟩
      rw [y1]
      refine ⟨Nat.le_add_right .., by omega, ?_, hw.2.1⟩
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hw.1.trans (buf_room W).2.2), y4, Nat.zero_mod]
    simp only [plainG, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpc : W.pc t j = 300 := by unfold ans at c1 c2; omega
      have h1 := World.param p300 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 214).getD 0) _
      rw [h1]
      rw [show (k.arg 3).field 584 4 = 0 from field_zero W.set.host.buffer.2]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
    · have hpc : W.pc t j = 312 := by unfold ans at c1 c2; omega
      have h1 := World.param p312 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 222).getD 0) _
      rw [h1]
      rw [show (k.arg 3).field 584 4 = 0 from field_zero W.set.host.buffer.2]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
    · have hpc : W.pc t j = 320 := by unfold ans at c1 c2; omega
      obtain ⟨v, g1, g2, g3, g4, g5⟩ := addr hpc (List.all_eq_true.1 headLd_ok 320 (by simp)) (.inl ⟨_, l320⟩)
      obtain ⟨e, n, -, g6⟩ := ld_head hjl hp ((congrArg line hpc).trans l320) g1 g2 g3 g4 g5
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 229).getD 0) _
      rw [g6]; exact num_ok W (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))
    · have hpc : W.pc t j = 346 := by unfold ans at c1 c2; omega
      obtain ⟨v, g1, g2, g3, g4, g5⟩ := addr hpc (List.all_eq_true.1 headLd_ok 346 (by simp)) (.inr ⟨_, _, _, _, _, l346⟩)
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l346
      have hv := spin_valid hjl hl (by omega) ⟨v, g1, g2, by omega, g4, g5⟩
      obtain ⟨e, n, c, -, -, g6⟩ := spin_head hjl hp hl (by decide) g1 g2 (by omega) g4 g5 hv
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 248).getD 0) _
      rw [g6]; exact num_ok W (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))
    · have hpc : W.pc t j = 355 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l355
      obtain ⟨n', vs, h1, h2, h3⟩ := alu_gives hjl hpj hl
      obtain ⟨y1, y2, rfl⟩ := two_vals h2
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 257).getD 0) _
      rw [h1]; exact num_ok W (div_gives h3)
    · have hpc : W.pc t j = 410 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l410
      obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := shfl_gives hjl hpj hd hl (by decide)
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 304).getD 0) _
      rw [g6, Option.getD_some]
      exact num_ok W (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))
    · have hpc : W.pc t j = 469 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l469
      obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := shfl_gives hjl hpj hd hl (by decide)
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 352).getD 0) _
      rw [g6, Option.getD_some]
      rw [hpc, o469] at g5; cases g5
      exact num_ok W ((Nat.mod_le ..).trans (pool_low i' g1.le).1)
    · have hpc : W.pc t j = 621 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l621
      obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := shfl_gives hjl hpj hd hl (by decide)
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 292).getD 0) _
      rw [g6, Option.getD_some]
      rw [hpc] at g5
      obtain ⟨tm', e1, e2⟩ := (Option.any_eq_true _ _).1 o621
      obtain rfl := Option.some.inj (g5.symm.trans e1)
      rw [← strip_eval]
      split at e2
      · rename_i z z' heq
        rw [heq]
        simp only [Term.eval, op_sel, op_and]
        split
        · exact ⟨0, rfl, le_rfl, by decide, rfl⟩
        · obtain ⟨f1, f2⟩ := and_16 (z.eval (W.ρ u i'))
          exact ⟨_, (Nat.zero_add _).symm, Nat.zero_le _, f1, (Nat.modEq_zero_iff_dvd.2 f2)⟩
      · cases e2
    · have hpc : W.pc t j = 665 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l665
      obtain ⟨n', vs, h1, h2, h3⟩ := alu_gives hjl hpj hl
      obtain ⟨y1, y2, rfl⟩ := two_vals h2
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 500).getD 0) _
      rw [h1]; exact num_ok W (div_gives h3)
    · have hpc : W.pc t j = 739 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l739
      obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := shfl_gives hjl hpj hd hl (by decide)
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 559).getD 0) _
      rw [g6, Option.getD_some]
      rw [hpc, o739] at g5; cases g5
      exact num_ok W ((Nat.mod_le ..).trans (pool_low i' g1.le).2)
    · have hpc : W.pc t j = 864 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans l864
      obtain ⟨ins, h1, h2⟩ := red_gives hjl hpj hd hl
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 657).getD 0) _
      rw [h1]
      refine num_ok W ((redux_add (B := 17895697) fun q f hq => ?_).trans (by decide))
      obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := h2 q f hq
      rw [hpc] at g5
      obtain ⟨tm', e1, e2⟩ := (Option.any_eq_true _ _).1 o864
      obtain rfl := Option.some.inj (g5.symm.trans e1)
      rw [g6, ← strip_eval]
      split at e2
      · rename_i z z' heq
        rw [heq, sameT_eq e2]
        simp only [Term.eval, op_sel]
        split
        · exact Nat.zero_le _
        · exact (Nat.mod_le ..).trans ((blk_eval fun _ => W.ρ u i' 104864).le.trans (blk_le _))
      · cases e2
    · have hpc : W.pc t j = 876 := by unfold ans at c1 c2; omega
      have h1 := World.param p876 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 664).getD 0) _
      rw [h1]
      rw [show (k.arg 1).field 0 8 = 0 by rw [W.set.host.statistics]; rfl]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
    · have hpc : W.pc t j = 1144 := by unfold ans at c1 c2; omega
      obtain ⟨v, g1, g2, g3, g4, g5⟩ := addr hpc (List.all_eq_true.1 headLd_ok 1144 (by simp)) (.inl ⟨_, l1144⟩)
      obtain ⟨e, n, -, g6⟩ := ld_head hjl hp ((congrArg line hpc).trans l1144) g1 g2 g3 g4 g5
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 850).getD 0) _
      rw [g6]; exact num_ok W (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))
    · have hpc : W.pc t j = 2921 := by unfold ans at c1 c2; omega
      obtain ⟨n, y, u, iu, -, g1, g2⟩ := read_task (p := 2921) (x := 4) (m := 1) (a := 140448) (by decide) hjl hd hpj hpc (j := 0) (by decide) rfl (by decide)
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 2287).getD 0) _
      rw [g1, Option.getD_some]
      obtain ⟨-, -, -, -, -, -, g3⟩ := g2
      rcases g3 with ⟨-, tm, -, g3⟩ | ⟨-, g3⟩
      · rw [g3]; exact num_ok W (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)))
      · rw [g3]; exact num_ok W (Nat.zero_le _)
    · have hpc : W.pc t j = 5421 := by unfold ans at c1 c2; omega
      have h1 := World.param p5421 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 4940).getD 0) _
      rw [h1]
      rw [show (k.arg 3).field 584 4 = 0 from field_zero W.set.host.buffer.2]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
    · have hpc : W.pc t j = 248 := by unfold ans at c1 c2; omega
      have h1 := World.param p248 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 173).getD 0) _
      rw [h1]
      exact num_ok W ((Nat.mod_le ..).trans ((Nat.div_le_self ..).trans (out_room W).2.2.2))
    · have hpc : W.pc t j = 5427 := by unfold ans at c1 c2; omega
      have h1 := World.param p5427 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 4945).getD 0) _
      rw [h1]
      exact num_ok W ((Nat.mod_le ..).trans ((Nat.div_le_self ..).trans (out_room W).2.2.2))
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.plain_given
