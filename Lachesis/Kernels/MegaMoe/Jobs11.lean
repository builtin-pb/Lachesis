import Kernels.MegaMoe.Jobs10

/-! # What the polls before a task of the second matrix have read -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def pollA (o : Nat) : Term := .disp (.binary (.add 64) (.var 1036) (.lit o)) 64 0
def limP : Term := .binary (.add 32) (.binary (.shl 32) (.var 137890) (.lit 3)) (.lit 8)
def body77 : LoopBody Nat := [(.setp .lt 32 false, 2065, [.reg 2064, .reg 2060]), (.mov, 1040, [.imm 2048]), (.mov, 1041, [.imm 2]), (.mov, 1042, [.imm 0]), (.mov, 960, [.reg 1999]), (.mov, 961, [.reg 2000]), (.mov, 1039, [.reg 1040])]
def body74 : LoopBody Nat := [(.setp .lt 32 false, 2062, [.reg 2061, .reg 2060])]
theorem line2674 : line 2674 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2061 (.disp 930 64 0) body74 2062 true) ∧ rd (bankAt 2674) (.disp 930 64 0) = some (pollA 28) ∧ rd (bankAt 2674) (.reg 2060) = some limP := ⟨by rfl, by decide +kernel, by decide +kernel⟩
theorem line2677 : line 2677 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2064 (.disp 947 64 0) body77 2065 true) ∧ rd (bankAt 2677) (.disp 947 64 0) = some (pollA 32) ∧ rd (bankAt 2677) (.reg 2060) = some limP ∧ rd (bankAt 2677) (.reg 1999) = some (.var 137889) ∧ rd (bankAt 2677) (.reg 2000) = some (.var 137890) := ⟨by rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem lim_num {b : Nat} (h : b < 88) : (b * 2 ^ 3 % 2 ^ 32 + 8) % 2 ^ 32 = 8 * b + 8 := by omega
theorem poll_addr {B o : Nat} (h : B + 371311872 ≤ 2 ^ 64) (ho : o ≤ 40) : ((B + o) % 2 ^ 64 + 0) % 2 ^ 64 = B + o := by omega

namespace World
/-- A returned poll has read a number that ends its loop. -/
theorem spin_read {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {x y o : Nat} {a : Src Nat} {body : LoopBody Nat} (hl : line (W.pc t i) = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 x a body y true)) (hb0 : y ∈ x :: body.map (·.2.1))
    (ho : o ∈ ctrL) (ha : (W.st t i).val (env k d t) a = some (bufA k + o)) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) {m : Nat}
    (hit : ∀ z, ∃ s1, iter (env k d t) (W.st t i) x body z = some s1 ∧ s1.regs y = some (if z % 2 ^ 32 < m then 1 else 0)) :
    ∃ (e : W.E) (n : Nat) (c : Cond), W.H.ev e = .own t (t, i) 1 (.acc ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) (.wait c) (.num n)⟩) ∧ m ≤ n % 2 ^ 32 := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have ho' : o % 4 = 0 ∧ o ≤ 40 := by simp only [ctrL, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  have hb : (env k d t).bytes (.sp .global) 4 4 (bufA k + o) = some (gl k (bufA k + o) 4) := W.set.glBytes t hB (by omega) (by omega) (by decide) (by omega)
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h5]; rfl) : ownAt W.runs t i 1 0 = some (.acc ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) (.wait c) (told.own 1)⟩))
  have hans := W.ha.blocks_answers hev rfl
  have hc : c.eval (told.own 1) = some true := by simpa [Op.answers] using hans
  obtain ⟨n, hn⟩ : ∃ n, told.own 1 = .num n := by
    unfold Cond.loop at g3
    obtain ⟨cb, -, g3⟩ := Option.bind_eq_some_iff.1 g3
    cases g3
    cases hz : told.own 1 <;> rw [hz] at hc <;> first | exact ⟨_, rfl⟩ | cases hc
  refine ⟨e, n, c, by rw [hev, hn], ?_⟩
  obtain ⟨s1, h7, h8⟩ := hit n
  rw [hn, Cond.loop_iter g3 hb0 n, h7, Option.bind_some, h8] at hc
  by_contra h9
  rw [ite_eq_left (Nat.lt_of_not_le h9)] at hc
  cases hc

/-- **Both polls have read** that all first tickets up to the task's block are drawn. -/
theorem two_polls {t : Thread k} {j b : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t j = 2677) (hb : W.ρ t j 137890 = b) (hb8 : b < 88) :
    ∀ o, o = 28 ∨ o = 32 → ∃ (i : Nat) (e : W.E) (n : Nat) (c : Cond), i ≤ j ∧ (W.pc t i = 2674 ∨ W.pc t i = 2677) ∧ W.H.ev e = .own t (t, i) 1 (.acc ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) (.wait c) (.num n)⟩) ∧ 8 * b + 8 ≤ n % 2 ^ 32 := by
  have hpj := hp.mono (Nat.le_succ j)
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have adr : ∀ {i p o a}, i < (W.runs t).length → W.Past t i → W.pc t i = p → 118 ≤ p → o ≤ 40 → rd (bankAt p) a = some (pollA o) → (W.st t i).val (env k d t) a = some (bufA k + o) := fun {i p o a} hi hp hpc h118 ho h => by
    have N := W.nx (List.getElem?_eq_getElem hi)
    have e1 := rd_ok N.win N.lt32 N.on.2 (a := a) (t := pollA o) (by rw [show (W.st t i).pc = p from hpc]; exact h)
    have hb := buf hi.le hp (by rw [hpc]; exact h118) N.lt
    unfold pollA at e1
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
    simp only [Term.eval, ofInt_add, op_add, hb] at e1
    rw [e1, poll_addr h64 ho]
  have lm : ∀ {i p}, i < (W.runs t).length → W.pc t i = p → W.ρ t i 137890 = b → rd (bankAt p) (.reg 2060) = some limP → (W.st t i).regs 2060 = some (8 * b + 8) := fun {i p} hi hpc hb h => by
    have N := W.nx (List.getElem?_eq_getElem hi)
    have e1 := rd_ok N.win N.lt32 N.on.2 (a := .reg 2060) (t := limP) (by rw [show (W.st t i).pc = p from hpc]; exact h)
    simp only [limP, Term.eval, op_add, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb] at e1
    rw [lim_num hb8] at e1; exact e1
  have hm : (8 * b + 8) % 2 ^ 32 = 8 * b + 8 := Nat.mod_eq_of_lt (by omega)
  have u1 : ∀ xs, (AluOp.setp .lt 32 false).unspec xs = none := fun _ => rfl
  have u2 : ∀ xs, AluOp.mov.unspec xs = none := fun _ => rfl
  rintro o (rfl | rfl)
  · obtain ⟨m1, m2, m3, m4⟩ := (W.way t).at_ (q := 2674) hj.le hpc (by decide) (by decide +kernel) (by decide)
    have m2 : W.pc t (j - (2677 - 2674)) = 2674 := m2
    have m5 := (W.way t).still' (q := 2674) hj.le hpc (by decide) (by decide +kernel) (by decide) (t := .var 137890) (by decide)
    have m5 : W.ρ t j 137890 = W.ρ t (j - (2677 - 2674)) 137890 := m5
    generalize hi0 : j - (2677 - 2674) = i0 at *
    have r1 := lm m3 m2 (by rw [← m5, hb]) line2674.2.2
    obtain ⟨e, n, c, h1, h2⟩ := spin_read (o := 28) (m := 8 * b + 8) m3 (hp.mono (by omega)) ((congrArg line m2).trans line2674.1) (by decide) (by decide) (adr m3 (hpj.mono (by omega)) m2 (by decide) (by decide) line2674.2.1) (poll2674 m3 (hpj.mono (by omega)) m2) fun z => by
      refine ⟨_, by simp only [iter, body74, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, u1, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
      simp; rw [op_lt, hm]; norm_num
    exact ⟨i0, e, n, c, by omega, .inl m2, h1, h2⟩
  · have N := W.nx (List.getElem?_eq_getElem hj)
    have r1 := lm hj hpc hb line2677.2.2.1
    have r2 : (W.st t j).regs 1999 = _ := rd_ok N.win N.lt32 N.on.2 (a := .reg 1999) (t := .var 137889) (by rw [show (W.st t j).pc = 2677 from hpc]; exact line2677.2.2.2.1)
    have r3 : (W.st t j).regs 2000 = _ := rd_ok N.win N.lt32 N.on.2 (a := .reg 2000) (t := .var 137890) (by rw [show (W.st t j).pc = 2677 from hpc]; exact line2677.2.2.2.2)
    obtain ⟨e, n, c, h1, h2⟩ := spin_read (o := 32) (m := 8 * b + 8) hj hp ((congrArg line hpc).trans line2677.1) (by decide) (by decide) (adr hj hpj hpc (by decide) (by decide) line2677.2.1) (poll2677 hj hpj (W.clean hpj) hpc) fun z => by
      refine ⟨_, by simp only [iter, body77, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, r2, r3, u1, u2, op_mov, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
      simp; rw [op_lt, hm]; norm_num
    exact ⟨j, e, n, c, le_rfl, .inr hpc, h1, h2⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.two_polls
