import Kernels.MegaMoe.Short3
import Kernels.MegaMoe.Places7
import Kernels.MegaMoe.Told9

/-! # The poll for a block's marks

A loader polls the word of a block's marks until it differs from what it read last. Before the farewell only the marks at line 4918 change the word, and a thread never reads an older write than it has read: so with each turn more of the marks are behind it. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- What is left of a number by 88. -/
def restT (v : Nat) : Term := .binary (.sub 32) (.var v) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var v) (.lit 3123612579)) (.lit 6)) (.lit 88))
/-- The word of the marks of the block that `v` holds. -/
def wordT (v : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (restT v) (.lit 4))) (.binary (.mulWide 32 false) (restT v) (.lit 4))) (.lit 8426240)) 64 0
theorem line1483 : line 1483 = (none, .spin (.strong .acquire .gpu) (.sp .global) 8 1136 (.disp 1104 64 0) [(.setp .eq 64 false, 1137, [.reg 1136, .reg 1135])] 1137 true) ∧ ((rd (bankAt 1483) (.disp 1104 64 0)).any fun t => sameT (strip t) (wordT 11140)) = true ∧
    rd (bankAt 1483) (.reg 1135) = some (.var 124064) ∧ (124064, some (Term.unary .mov (.var 11964))) ∈ edge 1492 1483 ∧ loneOk 1483 1482 1492 [(1484, 1494)] = true := by decide +kernel
theorem line4918 : line 4918 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 8 1 (.alu (.xor 64)) (.disp 4421 64 0) [.reg 4423]) ∧ ((rd (bankAt 4918) (.disp 4421 64 0)).any fun t => sameT (strip t) (wordT 23468)) = true ∧ (rd (bankAt 4918) (.reg 4423)).isSome := by decide +kernel

theorem word_at {B x : Nat} (hB : B + 371311872 ≤ 2 ^ 64) (hx : x < 88) : ((((B + x % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + x % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 8426240) % 2 ^ 64 + 0) % 2 ^ 64 = B + 8426240 + 8 * x := by omega
theorem rest_num {x : Nat} (hx : x < 2 ^ 32) : x / 88 * 88 % 2 ^ 32 ≤ x ∧ (x - x / 88 * 88 % 2 ^ 32) % 2 ^ 32 = x % 88 := by omega
theorem rest_eval {ρ : Valuation} {v : Nat} (hv : ρ v < 2 ^ 32) : (restT v).eval ρ = ρ v % 88 := by
  have e1 := magic (M := 3123612579) (s := 38) (d := 88) (a := ρ v) (by decide) (by decide) (by decide) (by decide) hv
  have e2 : (ρ v % 2 ^ 32 * (3123612579 % 2 ^ 32) / 2 ^ 32) % 2 ^ 32 / 2 ^ 6 = ρ v / 88 := by
    rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show 3123612579 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hv (by decide))), Nat.div_div_eq_div_mul]; exact e1
  simp only [restT, Term.eval, op_hi, op_shr _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide), op_mul]
  rw [e2, op_sub _ _ _ (rest_num hv).1]; exact (rest_num hv).2
theorem word_eval {ρ : Valuation} {v B : Nat} (h1 : ρ 1036 = B) (hB : B + 371311872 ≤ 2 ^ 64) (hv : ρ v < 2 ^ 32) : (wordT v).eval ρ = B + 8426240 + 8 * (ρ v % 88) := by
  rw [wordT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_wide32, op_add, h1, rest_eval hv]
  exact word_at hB (Nat.mod_lt _ (by decide))

namespace World
/-- The bytes of the marks of block `b`. -/
def marks (_ : World k d C) (b : Nat) : List Loc := gl k (bufA k + 8426240 + 8 * b) 8

/-- **A turn of the poll**: it reads the word, and what it reads is not what it had. -/
theorem poll_ev {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 1483) :
    ∃ (e : W.E) (n : Nat) (c : Cond) (y : Ev Loc), W.H.ev e = .own t (t, i) 1 (.acc ⟨W.marks (W.ρ t i 11140 % 88), .read (.strong .acquire .gpu) (.wait c) (.num n)⟩) ∧ (W.runs t)[i].own[1]? = some [y] ∧ n % 2 ^ 64 ≠ W.ρ t i 124064 % 2 ^ 64 ∧ W.ρ t (i + 1) 11964 = n % 2 ^ 64 := by
  obtain ⟨a1, a2, a3, -, -⟩ := line1483
  have hl : line (W.pc t i) = _ := (congrArg line hpc).trans a1
  have hpi := hp.mono (Nat.le_succ i)
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hx : W.ρ t i 11140 < 2 ^ 32 := by
    obtain ⟨_, _, _, -, b2⟩ := la_word (p := 1380) (x := 4) (by simp) hi hpi (by omega)
    obtain ⟨-, -, -, -, -, -, ⟨-, tm, -, h3⟩ | ⟨-, h3⟩⟩ := b2
    · rw [show W.ρ t i 11140 = _ from h3]; exact Nat.mod_lt _ (by decide)
    · rw [show W.ρ t i 11140 = _ from h3]; decide
  have ha : (W.st t i).val (env k d t) (.disp 1104 64 0) = some (bufA k + 8426240 + 8 * (W.ρ t i 11140 % 88)) := by
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 a2
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = some tm from (congrArg (fun p => rd (bankAt p) _) hpc).trans h1), ← strip_eval, sameT_eq h2, word_eval (buf hi.le hpi (by omega) N.lt) h64 hx]
  have h88 := Nat.mod_lt (W.ρ t i 11140) (show 0 < 88 by decide)
  have hb : (env k d t).bytes (.sp .global) 8 8 (bufA k + 8426240 + 8 * (W.ρ t i 11140 % 88)) = some (W.marks (W.ρ t i 11140 % 88)) := W.set.glBytes t hB (by omega) (by omega) (by decide) (by omega)
  have hn : (W.st t i).regs 1135 = some (W.ρ t i 124064) := rd_ok N.win N.lt32 N.on.2 (a := .reg 1135) (show rd (bankAt (W.st t i).pc) _ = some _ from (congrArg (fun p => rd (bankAt p) _) hpc).trans a3)
  generalize W.ρ t i 124064 = m at *
  have hv := spin_valid hi hl (by omega) ⟨_, ha, by omega, by omega, by omega, by decide⟩
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h5]; rfl) : ownAt W.runs t i 1 0 = some (.acc ⟨W.marks (W.ρ t i 11140 % 88), .read (.strong .acquire .gpu) (.wait c) (told.own 1)⟩))
  have hans := W.ha.blocks_answers hev rfl
  have hc : c.eval (told.own 1) = some true := by simpa [Op.answers] using hans
  obtain ⟨n, hn'⟩ : ∃ n, told.own 1 = .num n := by
    unfold Cond.loop at g3
    obtain ⟨cb, -, g3⟩ := Option.bind_eq_some_iff.1 g3
    cases g3
    cases hz : told.own 1 <;> rw [hz] at hc <;> first | exact ⟨_, rfl⟩ | cases hc
  have hit : ∀ z, iter (env k d t) (W.st t i) 1136 [(.setp .eq 64 false, 1137, [.reg 1136, .reg 1135])] z = some (((W.st t i).set 1136 z).set 1137 (AluOp.apply (.setp .eq 64 false) [z, m])) := fun z => by
    have u1 : ∀ xs, (AluOp.setp .eq 64 false).unspec xs = none := fun _ => rfl
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true, show (1135 : Nat) ≠ 1136 by decide, ite_false, hn]; rfl
  refine ⟨e, n, c, _, by rw [hev, hn'], by rw [← h5]; rfl, ?_, ?_⟩
  · rw [hn', Cond.loop_iter g3 (by simp) n, hit, Option.bind_some] at hc
    have hc : AluOp.apply (.setp .eq 64 false) [n, m] = 0 := by simpa [TState.set] using hc
    rw [op_eq] at hc
    exact fun h => by rw [ite_eq_left h] at hc; cases hc
  · rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, a1]
    change ((W.st t (i + 1)).regs 1136).getD 0 = _
    rw [← h6, hn']
    simp only [Val.loaded, hit, Option.getD_some, TState.adv, TState.set, show (1136 : Nat) ≠ 1137 by decide, ite_false, ite_true]

theorem marks_mem {b : Nat} (hb : b < 88) {l : Loc} (h : l ∈ W.marks b) : ∃ j < 8, k.allocLoc 1 (bufA k + (8426240 + 8 * b + j)) = some l := by
  obtain ⟨j, h1, h2⟩ := mem_gl h
  exact ⟨j, h1, by rwa [show bufA k + (8426240 + 8 * b + j) = bufA k + 8426240 + 8 * b + j by omega]⟩
theorem marks_num {b : Nat} (hb : b < 88) {e : W.E} (hf : W.H.fp e = W.marks b) (hr : W.H.Reads e) : ∃ n, W.H.rv e = .num n :=
  head_read W hr fun l hl => by
    obtain ⟨j, h1, h2⟩ := marks_mem hb (hf ▸ hl : l ∈ W.marks b)
    exact ⟨_, by omega, h2⟩

theorem atom_facts {e : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {fp : List Loc} {sm : Strength (Rd × Wr)} {u : Upd} {v : Val} (h : W.H.ev e = .own t r j (.acc ⟨fp, .rmw sm u none v⟩)) : W.H.fp e = fp ∧ W.H.Reads e ∧ W.H.rv e = v :=
  ⟨by simp only [Exec.fp, h, Ev.fp], by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR]⟩

/-- **A mark**, as an event: an exclusive or on the word, alone in its record. -/
theorem mark_ev {u : Thread k} {m j : Nat} {w : W.E} {y : Ev Loc} (hw : W.H.ev w = .own u (u, m) j y) (hf : y ≠ .fail) (hpc : W.pc u m = 4918) :
    j = 0 ∧ ∃ (b x n : Nat) (z : Ev Loc), b < 88 ∧ (((W.runs u)[m]?).bind (·.own[0]?)) = some [z] ∧ W.H.ev w = .own u (u, m) 0 (.acc ⟨W.marks b, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.xor 64)) [x] 8) none (.num n)⟩) := by
  obtain ⟨a1, a2, a3⟩ := line4918
  obtain ⟨i', n', rc, h, hr, hs⟩ := own_pos hw
  cases h
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of hw
  have N := W.nx hr
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hx : W.ρ u m 23468 < 2 ^ 32 := by
    obtain ⟨z, e, -, g, -⟩ := (wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W m hi.le hp)).1 (23468, ⟨0, 0, 4294967295, 1, 0⟩) (List.mem_append_right _ (by simp [plainG]))
    have e : W.ρ u m 23468 = 0 + z := e
    have g : z ≤ 4294967295 := g
    omega
  have h88 := Nat.mod_lt (W.ρ u m 23468) (show 0 < 88 by decide)
  have ha : (W.st u m).val (env k d u) (.disp 4421 64 0) = some (bufA k + 8426240 + 8 * (W.ρ u m 23468 % 88)) := by
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 a2
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st u m).pc) _ = some tm from (congrArg (fun p => rd (bankAt p) _) hpc).trans h1), ← strip_eval, sameT_eq h2, word_eval (buf hi.le hp (by omega) N.lt) h64 hx]
  have hb : (env k d u).bytes (.sp .global) 8 8 (bufA k + 8426240 + 8 * (W.ρ u m 23468 % 88)) = some (W.marks (W.ρ u m 23468 % 88)) := W.set.glBytes u hB (by omega) (by omega) (by decide) (by omega)
  obtain ⟨tx, h1⟩ := Option.isSome_iff_exists.1 a3
  have hy := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st u m).pc) (.reg 4423) = some tx from (congrArg (fun p => rd (bankAt p) _) hpc).trans h1)
  obtain ⟨v, rfl⟩ := N.rec_red1 ((congrArg line hpc).trans a1) rfl ha hb hy
  have hs' : j = 0 ∧ y = .acc ⟨W.marks (W.ρ u m 23468 % 88), .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.xor 64)) [tx.eval (W.ρ u m) % 2 ^ (8 * 8)] 8) none v⟩ := by
    match j, n', hs with
    | 0, 0, hs => exact ⟨rfl, (Option.some.inj hs).symm⟩
    | 0, n + 1, hs => simp at hs
    | j + 1, _, hs => simp at hs
  obtain ⟨rfl, rfl⟩ := hs'
  generalize W.ρ u m 23468 % 88 = b at *
  generalize tx.eval (W.ρ u m) % 2 ^ (8 * 8) = x at *
  obtain ⟨q1, q2, q3⟩ := atom_facts hw
  obtain ⟨n, hn⟩ := marks_num h88 q1 q2
  have hv : v = .num n := q3.symm.trans hn
  exact ⟨rfl, _, _, n, _, h88, by rw [hr]; rfl, by rw [hw, hv]⟩
end World
end Lachesis.MegaMoe
