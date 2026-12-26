import Kernels.MegaMoeEightGpus.RowU
import Kernels.MegaMoeEightGpus.FarewellAll
import Kernels.MegaMoeEightGpus.Pull

/-! # What a kernel reads of the ranks' words, from what the ranks show

`World.sums_of`: a lane that has waited at an expert's sum has heard all eight ranks (`Run.Lone.total`). `World.totals_of`: with what the ranks post (`Run.Posted.count`, `Run.Posted.slot`), a count is the count of this call and a row word one of its rows. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem polls_reg : ∀ P ∈ pollsT, (Instr.dsts (line P.p).2)[0]? = some P.x ∧ P.p < 6503 := by decide +kernel

namespace World
/-- What a wait at an expert's sum gives. -/
theorem sum_heard (L : W.X.Lone) {P : PollAt} (hP : P ∈ pollsT) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = P.p) : W.ρ t (i + 1) (ans P.p 0) = 2 ^ 35 + rowsFor k C (P.off + ln t) := by
  obtain ⟨d1, d2⟩ := polls_reg P hP
  obtain ⟨h48, p, y, h1, -, h2⟩ := poll_seen hP hi hp hpc
  obtain ⟨-, c, u0, u1, pk, hr, -, -, h3⟩ := at_poll hP hi (hp.mono (Nat.le_succ i)) hpc
  have h4 := (L.total h2).1
  obtain rfl : y = _ := ((duo_ev h1 hi hr).resolve_left fun h => absurd h.1 (by decide)).2
  have h5 : u1 = .num (2 ^ 35 + rowsFor k C (P.off + ln t)) := by
    have : W.H.rv p = u1 := by simp [Exec.rv, Exec.acc?, h1, Op.rv?, Op.mapR]
    exact this.symm.trans h4
  have h6 : rowsFor k C (P.off + ln t) ≤ 98304 := W.rows_le h48
  rw [ans_is W hi (by unfold ans; omega) (by rw [hpc]; unfold ans; omega), hpc, Nat.sub_self, d1, Option.bind_some, h3, h5]
  exact Nat.mod_eq_of_lt (show 2 ^ 35 + rowsFor k C (P.off + ln t) < 2 ^ (8 * 8) by omega)

/-- **Whoever waits for an expert's rows from all ranks reads how many they are.** -/
theorem sums_of (L : W.X.Lone) : Sums W where
  lane t i hi hp h := by have := sum_heard L (.head _) hi hp h; rwa [show PollAt.off _ + ln t = ln t from Nat.zero_add _] at this
  lane2 t i hi hp h := sum_heard L (.tail _ (.head _)) hi hp h
  sched t i hi hp h := by have := sum_heard L (.tail _ (.tail _ (.head _))) hi hp h; rwa [show PollAt.off _ + ln t = ln t from Nat.zero_add _] at this
  sched2 t i hi hp h := sum_heard L (.tail _ (.tail _ (.tail _ (.head _)))) hi hp h

theorem high_one {n : Nat} (h : AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [n, 18446744069414584320], 4294967296] = 0) : n ≠ 0 := by
  rintro rfl; revert h; decide

/-- **And the ranks' own words are read as they were meant.** -/
theorem totals_of (L : W.X.Lone) (N : Counted W.X) (V : W.X.Posted (Run.counts C)) (V' : W.X.Posted (Run.slots C)) : Totals W where
  toSums := sums_of L
  count t i hi hp hpc he hln := by
    obtain ⟨-, -, p, n, c, h1, h2, h3⟩ := heard588 hi hp hpc
    rw [Nat.mod_eq_of_lt (show W.ρ t i 106400 < 2 ^ 32 by omega)] at h1
    have rd : (W.X.letters (Run.counts C)).read (W.me, ⟨W.ρ t i 106400, he⟩, ⟨ln t, hln⟩) k.j p := ⟨act_of h1 (by simp [Exec.tcgen05, h1]), _, _, _, _, _, _, _, h1, fp_word W.set.gpu h1⟩
    have hv : W.H.rv p = .num n := by simp [Exec.rv, Exec.acc?, h1, Op.rv?, Op.mapR]
    have h4 := Run.Posted.count L V rd (by rw [show W.X.H.rv p = _ from hv]; exact fun h => high_one h2 (Val.num.inj h))
    obtain rfl := Val.num.inj (hv.symm.trans h4)
    have h5 := W.X.sent_le k.j ⟨ln t, hln⟩ k.r (W.ρ t i 106400)
    rw [h3]
    exact Nat.mod_eq_of_lt (show 2 ^ 32 + C.sent k.j (ln t) k.r (W.ρ t i 106400) < 2 ^ 64 by
      have h5 : C.sent k.j (ln t) k.r (W.ρ t i 106400) ≤ 12288 := h5
      omega)
  slot t i hi hp hpc e q s he hq hs ha := by
    obtain ⟨o, p, n, c, ho, h0, h1, h2, h3⟩ := heard623 N hi hp hpc
    obtain rfl : o = At.slot e q s := by
      rw [h0, show base k.g k.r = C.buffer k.r k.r from W.set.host.buffers k.r W.set.gpu] at ha
      have := Option.some.inj ha; omega
    have h5 := W.X.sent_le k.j ⟨q, hq⟩ k.r e
    have h5 : C.sent k.j q k.r e ≤ 12288 := h5
    have rd : (W.X.letters (Run.slots C)).read (W.me, ⟨e, he⟩, ⟨q, hq⟩, ⟨s, by omega⟩) k.j p := ⟨act_of h1 (by simp [Exec.tcgen05, h1]), _, _, _, _, _, _, _, h1, fp_word W.set.gpu h1⟩
    have hv : W.H.rv p = .num n := by simp [Exec.rv, Exec.acc?, h1, Op.rv?, Op.mapR]
    obtain ⟨x, hx, h6, -⟩ := Run.Posted.slot L V' rd (by rw [show W.X.H.rv p = _ from hv]; exact fun h => h2 (by rw [Val.num.inj h]; rfl))
    obtain rfl := Val.num.inj (hv.symm.trans h6)
    refine ⟨x, hx, ?_⟩
    have h7 : 6 * x.1 + x.2 + 1 < 2 ^ (8 * 4) := (Run.slots_fit W.X).small (w := (W.me, ⟨e, he⟩, ⟨q, hq⟩, ⟨s, by omega⟩)) (j := k.j) ⟨x, hx, rfl⟩
    rw [h3]
    exact Nat.mod_eq_of_lt h7
end World
end Lachesis.MegaMoeEightGpus
