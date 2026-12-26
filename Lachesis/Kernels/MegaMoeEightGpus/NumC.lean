import Kernels.MegaMoeEightGpus.DataTails
import Kernels.MegaMoeEightGpus.CellsJ
import Kernels.MegaMoeEightGpus.NumW
import Kernels.MegaMoeEightGpus.NumM

/-! # What a load of Tensor Memory gives a lane -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (mapM_len)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat}

/-- The load at `p` asks for the rows from `8 K` on, in `m` registers; `b`: 16 numbers on. -/
def ldIs (p K m : Nat) (b : Bool) : Bool := match line p with
  | (none, .tcLd sh false ds a o h) => decide (sh = .s16x256b) && Nat.beq ds.length m && (Nat.beq m 4 || Nat.beq m 8) && decide ds.Nodup && Nat.beq o 0 && Nat.beq h 0 && Nat.ble K 11 && Nat.ble 3512 p && Nat.blt p 5763 && tcL.any (Nat.beq p) && (rd (bankAt p) a).any fun t => [true, false].any fun m => sameT (strip t) (strip (ldT (8 * K) b m))
  | _ => false
/-- The loads of the first epilogue's pieces, each for two of them; and of the second's. -/
theorem piece_loads : (pieces.zipIdx.all fun (g, x) => ldIs g.h0.ld (x / 2 * 2) 8 false && ldIs g.h1.ld (x / 2 * 2) 8 true && Nat.beq g.h0.off (4 * (x % 2)) && Nat.beq g.h1.off (4 * (x % 2))) = true := by decide +kernel
theorem tail_loads : (tails.all fun g => ldIs g.ld0 g.K 4 false && ldIs g.ld1 g.K 4 true) = true := by decide +kernel

theorem cell_num {w4 B f h1 K l j : Nat} (hw : w4 < 4) (hB : B = 0 ∨ B = 16) (hf : f < 2) (hh : h1 ≤ 1) (hK : K ≤ 11) (hl : l < 32) (hj : j < 8) :
    tmemAt (tmemAt (2097152 * w4 + (65536 * B + (192 * f + (96 * h1 + 8 * K)))) 0 0) (l / 4 + 8 * (j % 4 / 2)) (8 * (j / 4) + 2 * (l % 4) + j % 2) = 2 ^ 16 * (32 * w4 + B + (l / 4 + 8 * (j % 4 / 2))) + (192 * f + (96 * h1 + 8 * K + (8 * (j / 4) + 2 * (l % 4) + j % 2))) := by
  unfold tmemAt; omega

theorem pack_not (l : List Nat) : tcPack false l = l := by cases l <;> simp [tcPack]
theorem zip_range {α β : Type} (f : Nat → β) (l : List α) : l.zip ((List.range l.length).map f) = l.zipIdx.map fun x => (x.1, f x.2) := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_zipIdx, List.zip, List.getElem?_zipWith, List.getElem?_map]
  by_cases h : j < l.length
  · rw [List.getElem?_eq_getElem h, List.getElem?_range h]; simp
  · rw [List.getElem?_eq_none (by omega)]; rfl

/-- **What a load gives**: of its row's numbers, those that the product says. -/
theorem loaded (F : Finished W) {kd p : Nat} {sum : Nat → Option Nat} (H : Shows W kd p sum) {D K m : Nat} {b : Bool} (hD : ldIs D K m b = true) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = D)
    {n s : Nat} (hn : W.rnd t i = n + 1) (hj : W.Tasked t.1 n kd (p / 192) s) {q : Nat} (hq : q < m) (hrow : p % 192 = 96 * ((wp t - 8) / 4) + 8 * K + (8 * (q / 4) + 2 * (ln t % 4) + q % 2)) (hr : p % 192 < W.ρ t i 27820)
    {v : Nat} (hv : sum (128 * (2 * s + rk t) + (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q % 4 / 2)))) = some v) : W.ρ t (i + 1) (ans D q) = v := by
  have S := F.totals.toSums
  have hpi : W.Past t i := hp.mono (Nat.le_succ i)
  unfold ldIs at hD
  split at hD
  swap; · cases hD
  rename_i sh ds a o hh hl0
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hds⟩, hm⟩, hnd⟩, rfl⟩, rfl⟩, hK⟩, h85⟩, h91⟩, htc⟩, hT⟩ := hD
  obtain ⟨ta, hta, hT⟩ := (Option.any_eq_true _ _).1 hT
  obtain ⟨m', -, hT⟩ := List.any_eq_true.1 hT
  have htc : D ∈ tcL := by obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 htc; rw [Nat.beq_eq] at h3; rw [h3]; exact h2
  have hl : line (W.pc t i) = (none, .tcLd .s16x256b false ds a 0 0) := (congrArg line hpc).trans hl0
  have hrc := List.getElem?_eq_getElem hi
  have N := W.nx hrc
  have hv0 := done_valid F.told hi (hp i (Nat.lt_succ_self i))
  have h6 : 8 ≤ wp t := (World.tmLoad_at S hrc hpi hv0 (hpc ▸ htc)).1
  have w16 := W.wp_lt t
  obtain ⟨n', a1, a2, a3, a4, -⟩ := load_rows S h6 hi hpi (.inl (by omega))
  obtain rfl : n' = n := by omega
  have h284 : W.ρ t i 284 = wp t := (fit hi.le hpi (by omega)).1.base 284 rfl
  have hph := load_half h6 hi.le (.inl (by omega)) hn
  have hrK : rowK (wp t) (8 * K) (W.ρ t i 27820) = 96 * ((wp t - 8) / 4) + 8 * K := by
    unfold rowK; rw [ite_eq_left (by unfold r16; omega)]
  -- the address, the cells, the registers
  obtain ⟨told, pick, hst⟩ := N.step_of hl hv0
  simp only [Instr.step] at hst
  replace hst := bind_iff.1 hst; obtain ⟨va, c1, hst⟩ := hst
  replace hst := bind_iff.1 hst; obtain ⟨ls, c2, hst⟩ := hst
  unfold tcIssue at hst
  replace hst := bind_iff.1 hst; obtain ⟨⟨r1, z⟩, c4, hst⟩ := hst
  obtain ⟨c3, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
  replace c3 := c3.symm
  have ha : va = 2097152 * (wp t % 4) + ((if b then 1048576 else 0) + (192 * (n' % 2) + (96 * ((wp t - 8) / 4) + 8 * K))) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = D from hpc]; exact hta), ← strip_eval, sameT_eq hT, strip_eval, ldT_eval h284 h6 w16 rfl a4 (by omega), hrK, show W.ρ t i 144545 % 2 = n' % 2 by omega] at c1
    exact (Option.some.inj c1).symm
  have hm8 : m ≤ 8 := by omega
  have cell : ∀ j < m, ls[j]? = some (k.own (.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (j % 4 / 2))) (192 * (n' % 2) + (96 * ((wp t - 8) / 4) + 8 * K + (8 * (j / 4) + 2 * (ln t % 4) + j % 2))))) := fun j hj => by
    unfold Env.tcCells at c2
    have e0 : ∀ (f : Nat → Nat → Nat) (m : Nat), ((List.range m).flatMap fun j => (List.range 1).map (f j)) = (List.range m).map fun j => f j 0 := fun f m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ (n := m), List.flatMap_append, ih, List.map_append]; rfl
    simp only [Bool.false_eq_true, ite_false] at c2
    rw [hds, e0] at c2
    have hlj : j < ls.length := by rw [mapM_len c2, List.length_map, List.length_range]; exact hj
    obtain ⟨x, g1, g2⟩ := mapM_nth c2 (List.getElem?_eq_getElem hlj)
    rw [List.getElem?_map, List.getElem?_range hj] at g1
    cases g1
    have g3 := List.getElem?_eq_getElem hlj
    replace g2 := (Option.ite_none_right_eq_some.1 g2).2
    obtain ⟨B, hB, hBv, hBw⟩ : ∃ B, (B = 0 ∨ B = 16) ∧ (if b then 1048576 else 0) = 65536 * B ∧ (if b then 16 else 0) = B := by cases b <;> [exact ⟨0, .inl rfl, rfl, rfl⟩; exact ⟨16, .inr rfl, rfl, rfl⟩]
    rw [ha, hBv, Setup.lane t] at g2
    rw [hBw]
    have hlt := ln_lt t
    simp only [TcShape.off, reduceCtorEq, false_and, ite_false, Nat.one_mul, Nat.add_zero] at g2
    rw [cell_num (Nat.mod_lt _ (by decide)) hB (Nat.mod_lt _ (by decide)) (by omega) hK hlt (by omega)] at g2
    generalize hR : 32 * (wp t % 4) + B + (ln t / 4 + 8 * (j % 4 / 2)) = R at *
    generalize hY : 192 * (n' % 2) + (96 * ((wp t - 8) / 4) + 8 * K + (8 * (j / 4) + 2 * (ln t % 4) + j % 2)) = Y at *
    have q1 : (2 ^ 16 * R + Y) / 2 ^ 16 = R := by omega
    have q2 : (2 ^ 16 * R + Y) % 2 ^ 16 = Y := by omega
    rw [Setup.cellAt t (by rw [q1]; omega) (by rw [q2]; omega), q1, q2] at g2
    rw [g3]; exact congrArg some (Option.some.inj g2).symm
  have hlen : ls.length = m := by
    have h1 := cell (m - 1) (by omega)
    have h2 := (List.getElem?_eq_some_iff.1 h1).1
    unfold Env.tcCells at c2
    simp only [Bool.false_eq_true, ite_false] at c2
    rw [mapM_len c2, hds]
    simp
  -- the read of its cell
  obtain ⟨r, i0, b1, r1', r5, r2, r3, -⟩ := unit_there F.runs hrc (x := .issue .tcLd) (v0 := 0) (un := ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (told.unit 0 j)⟩) (b0 := ⟨[k.own (.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q % 4 / 2))) (192 * (n' % 2) + p % 192))], .read .weak (.feed .tmem) (told.unit 0 q)⟩)
    (by rw [c3]; rfl) (by rw [c3]; rfl) (List.mem_map.2 ⟨(_, q), List.mk_mem_zipIdx_iff_getElem?.2 (by rw [hrow]; exact cell q hq), rfl⟩)
  have r3 := r3 _ _ _ rfl
  have hfp : W.H.fp r = [k.own (.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q % 4 / 2))) (192 * (n' % 2) + p % 192))] := by
    rw [World.fp_unit r1', r2]; exact map_lone fun l hl => by rw [List.mem_singleton.1 hl]; infer_instance
  have hin : W.H.In r (k.own (.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q % 4 / 2))) (192 * (n' % 2) + p % 192))) := by
    unfold Exec.In; rw [hfp]; exact .head _
  have hR : 32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q % 4 / 2)) < 128 := by have := ln_lt t; split <;> omega
  obtain ⟨q', s1, s2⟩ := H r5 r1' h6 hn hj hR hin v hv
  have hrv : W.H.rv r = told.unit 0 q := by
    have : b1 = ⟨b1.fp, .read .weak (.feed .tmem) (told.unit 0 q)⟩ := by rw [← r3]
    simp only [Exec.rv, Exec.acc?, r1']; rw [this]; simp [Op.rv?]
  rw [hfp] at s1
  obtain rfl : q' = 0 := by
    cases q' with
    | zero => rfl
    | succ q' => simp at s1
  rw [hrv, (res_cell W _ _ _).1] at s2
  -- its register
  obtain ⟨x, hx1⟩ : ∃ x, told.unit 0 q = .num x := by
    cases h9 : told.unit 0 q <;> rw [h9] at s2 <;> first | exact ⟨_, rfl⟩ | cases s2
  rw [hx1] at s2
  have s2 : bits x (32 * 0) 32 = v := Option.some.inj s2
  obtain ⟨dq, hdq⟩ : ∃ dq, ds[q]? = some dq := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hg := (W.way t).gave hi (k := q) (r := dq) (by rw [show line (W.st t i).pc = _ from hl]; exact hdq) (by omega)
  rw [show (W.st t i).pc = D from hpc] at hg
  have hf1 : r1.fails = false := by
    have hf := World.fine_all S F.counted hrc (hp i (Nat.lt_succ_self i))
    rw [c3] at hf
    unfold StepOut.fails at hf ⊢
    simpa using hf
  obtain ⟨u0, c6, c7, -⟩ := meet_gives c4 hf1
  cases c6
  rw [hg, c7]
  subst hds
  rw [hlen]
  rw [pack_not, zip_range, List.foldl_map]
  have hreg := load_regs (fun j => (told.unit 0 j).loaded 4 (pick.num j)) ds 0 (W.st t i) hnd q dq hdq
  rw [show (ds.zipIdx.foldl (fun t x => t.set x.1 ((told.unit 0 x.2).loaded 4 (pick.num x.2))) (W.st t i)).regs dq = _ from hreg, Nat.zero_add, hx1, Option.getD_some, ← s2]
  simp [Val.loaded, bits]
end Lachesis.MegaMoeEightGpus.Num
