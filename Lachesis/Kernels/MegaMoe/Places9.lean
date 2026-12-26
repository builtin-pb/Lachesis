import Kernels.MegaMoe.Places8

/-! # What a lane reads for the total of the expert that it stands at -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The word that line 304 stores: the total, and a mark that it is there. -/
def totT : Term := .binary (.or 64) (.binary (.and 64) (.binary (.add 64) (.var 2436) (.var 2396)) (.lit 4294967295)) (.lit 4294967296)
theorem line304 : line 304 = (none, .st (.strong .relaxed .sys) (.sp .global) 8 (.disp 217 64 0) [.reg 213]) ∧ rd (bankAt 304) (.reg 213) = some totT ∧
    rd (bankAt 304) (.disp 217 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.unary .mov (.var 1)) (.lit 8))) (.binary (.mulWide 32 false) (.var 2500) (.lit 8))) (.lit 17152)) 64 0) := by decide +kernel
theorem adr627 : rd (bankAt 627) (.disp 464 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 105632) (.lit 8))) (.lit 17152)) 64 0) := by decide +kernel
theorem tot_num (x : Nat) : AluOp.apply (.or 64) [AluOp.apply (.and 64) [x, 4294967295], 4294967296] = 4294967296 + x % 2 ^ 32 := by
  rw [op_and, op_or, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show x % 2 ^ 32 < 2 ^ 64 by omega), Nat.lor_comm, show (4294967296 : Nat) = 2 ^ 32 * 1 by rfl, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  omega
theorem word_num {B e : Nat} (he : e < 512) (hB : B + 371311872 ≤ 2 ^ 64) : (((B + e % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 17152) % 2 ^ 64 + 0) % 2 ^ 64 = B + 17152 + 8 * e := by omega

theorem word_num' {B e : Nat} (he : e < 512) (hB : B + 371311872 ≤ 2 ^ 64) : ((((B + e % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 0 % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 17152) % 2 ^ 64 + 0) % 2 ^ 64 = B + 17152 + 8 * e := by omega

namespace World
/-- **What line 304 stores for expert `e` is how many rows it has**, and the mark that it is there. -/
theorem put304 (W : World k d C) {t : Thread k} {j j' : Nat} {b : Access Loc Empty .thread} {rc : Rec} {e : W.E} (hev : W.H.ev e = .own t (t, j) j' (.acc b)) (hr : (W.runs t)[j]? = some rc) (hv : Valid (env k d t) (W.st t j) rc (W.st t (j + 1))) (hst : ∃ st ∈ rc.own, Ev.acc b ∈ st) (hpc : W.pc t j = 304) :
    t.2.val < 16 ∧ b = ⟨gl k (bufA k + 17152 + 8 * t.2.val) 8, .write (.strong .relaxed .sys) (4294967296 + rowsOf C (rows k) t.2.val)⟩ := by
  obtain ⟨a1, a2, a3⟩ := line304
  obtain ⟨st, h1, h2⟩ := hst
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of hev
  have hl : line (W.pc t j) = _ := (congrArg line hpc).trans a1
  obtain ⟨v, y, g1, g2, g3, g4, g5⟩ := one_write W hr hv hl h1 h2
  have Nx := W.nx hr
  obtain ⟨-, h64, -⟩ := buf_room W
  have hy := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 213) (by rw [show (W.st t j).pc = 304 from hpc]; exact a2)
  have hva := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 217 64 0) (by rw [show (W.st t j).pc = 304 from hpc]; exact a3)
  have h512 := W.set.tid t
  have h1 : W.ρ t j 1 = t.2.val := by
    obtain ⟨-, -, h2⟩ := (W.way t).inv hi.le
    rw [h2 _ (by decide)]
    change ((env k d t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl
  have h0 : W.ρ t j 2500 = 0 := by
    obtain ⟨z, e, -, g, -⟩ := (wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W j hi.le hp)).1 (2500, ⟨0, 0, 0, 4294967296, 0⟩) (List.mem_append_right _ (by simp [plainG]))
    have e : W.ρ t j 2500 = 0 + z := e
    have g : z ≤ 0 := g
    omega
  have hv' : v = bufA k + 17152 + 8 * t.2.val := by
    have hb := buf hi.le hp (by omega) (by rw [hpc]; decide)
    rw [g1] at hva
    refine (Option.some.inj hva).trans ?_
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, h0, h1, hb, op_mov, op_wide32, op_add]
    exact word_num' h512 h64
  have h16 : t.2.val < 16 := by
    have := in_tab hi hp (lo := 17152) (hi' := 17280) (by rw [hpc]; decide +kernel) (y := (.disp 217 64 0, 8)) (by rw [show line (W.pc t j) = _ from hl]; exact .head _) g1 (j := 0) (o := 17152 + 8 * t.2.val) (by decide) (by omega)
    omega
  refine ⟨h16, ?_⟩
  have hy' : y = 4294967296 + rowsOf C (rows k) t.2.val := by
    rw [g2] at hy
    refine (Option.some.inj hy).trans ?_
    have := total304 W hi hp (.inl hpc)
    simp only [totT, Term.eval]
    rw [tot_num, this]
  have hsm : rowsOf C (rows k) t.2.val ≤ 17280 := (told_lanes W).each _ h16
  rcases b with ⟨fp, op⟩
  have := g4 (by omega) (by omega)
  simp only at this g5
  rw [this, g5, hv', hy', Nat.mod_eq_of_lt (by omega)]

/-- An event of a poll is ordinary. -/
theorem spin_ordinary {t : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) {sm : Strength Rd} {sp : Win} {w x : Nat} {a : Src Nat} {body : LoopBody Nat} {p : Nat} {pos : Bool} (hl : line (W.pc t i) = (none, .spin sm sp w x a body p pos)) : W.H.tcgen05 e = false := by
  obtain ⟨i', n, rc, e1, hr, hm⟩ := own_pos he
  cases e1
  have Nx := W.nx hr
  have hy : y = .fail ∨ ∃ fp u v, y = .acc ⟨fp, .read sm u v⟩ := by
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    rcases Nx.next with hv | hf
    · obtain ⟨told, pick, h⟩ := Nx.step_of hl hv
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> rw [List.mem_singleton] at h2 <;> exact .inr ⟨_, _, _, h2⟩
    · rw [(Nx.fails hl hf).1] at h1
      rw [List.mem_singleton.1 h1, List.mem_singleton] at h2; exact .inl h2
  rcases hy with rfl | ⟨fp, u, v, rfl⟩ <;> simp [Exec.tcgen05, he]
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.put304
#print axioms Lachesis.MegaMoe.World.spin_ordinary
