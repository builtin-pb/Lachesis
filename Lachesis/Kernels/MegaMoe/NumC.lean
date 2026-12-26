import Kernels.MegaMoe.EpiB1
import Kernels.MegaMoe.CellsY
import Kernels.MegaMoe.Numbers
import Kernels.MegaMoe.SlotP
import Kernels.MegaMoe.EpiM2

/-! # What a load of Tensor Memory gives a lane -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k} {i : Nat}

/-- In an execution of its records a unit's access is there. -/
theorem unit_there (hx : (k.prog d).Executes W.runs W.H) {rc : Rec} (hr : (W.runs t)[i]? = some rc) {u j : Nat} {b0 : Access Loc Nat .unit} (h : (rc.unit[u]?).bind (·[j]?) = some b0) :
    ∃ (r i0 : W.E) (b : Access Loc W.E .unit), W.H.ev r = .unit i0 b ∧ b.fp = b0.fp ∧ (∀ sm x v, b0.op = .read sm x v → b.op = .read sm x v) ∧ (∀ sm v, b0.op = .write sm v → b.op = .write sm v) ∧ ∀ y, (rc.own[0]?).bind (·[u]?) = some y → W.H.ev i0 = .own t (t, i) 0 y := by
  obtain ⟨name, hinj, h1, h2, -⟩ := id hx
  have hn : (k.prog d).evAt W.runs (.unit t i u j) = some (.unit (.own t i 0 u) ⟨b0.fp, b0.op.mapR (.unit t i u)⟩) := by
    simp only [Prog.evAt, hr, Option.bind_some, h, Option.map_some]
  obtain ⟨r, hr1⟩ := h1 _ (by rw [hn]; rfl)
  have h3 := h2 r
  rw [hr1, hn] at h3
  have h3 := Option.some.inj h3
  cases he : W.H.ev r with
  | init => rw [he] at h3; cases h3
  | own => rw [he] at h3; cases h3
  | unit i0 b =>
    rw [he] at h3
    simp only [Event.mapE] at h3
    injection h3 with h4 h5
    have h6 := congrArg Access.fp h5
    have h7 := congrArg Access.op h5
    refine ⟨r, i0, b, he, h6.symm, fun sm x v h => ?_, fun sm v h => ?_, fun y hy => ?_⟩
    · rw [h] at h7
      have h7 : (Op.read sm x v : Op _ .unit) = b.op.mapR name := h7
      cases hb : b.op <;> rw [hb] at h7 <;> simp only [Op.mapR] at h7 <;> cases h7
      rfl
    · rw [h] at h7
      have h7 : (Op.write sm v : Op _ .unit) = b.op.mapR name := h7
      cases hb : b.op <;> rw [hb] at h7 <;> simp only [Op.mapR] at h7 <;> cases h7
      rfl
    · have h8 := h2 i0
      rw [← h4] at h8
      have h9 : (k.prog d).evAt W.runs (.own t i 0 u) = some (.own t (t, i) 0 y) := by
        simp only [Prog.evAt, ownAt, hr, Option.bind_eq_bind, Option.bind_some, hy, Option.map_some]
      rw [h9] at h8
      have h8 := Option.some.inj h8
      cases he : W.H.ev i0 with
      | init => rw [he] at h8; cases h8
      | unit => rw [he] at h8; cases h8
      | own t' r' j' y' =>
        rw [he] at h8
        simp only [Event.mapE] at h8
        injection h8 with a1 a2 a3 a4
        subst a1; subst a2; subst a3; subst a4; rfl

/-- The load at `p` asks for the rows from `8 K` on; `b`: 16 numbers on. -/
def ldIs (p K : Nat) (b : Bool) : Bool := match line p with
  | (none, .tcLd sh false ds a o h) => decide (sh = .s16x256b) && Nat.beq ds.length 4 && decide ds.Nodup && Nat.beq o 0 && Nat.beq h 0 && Nat.ble K 14 && Nat.ble 2985 p && Nat.blt p 5391 && tcL.any (Nat.beq p) && (rd (bankAt p) a).any fun t => [true, false].any fun m => sameT (strip t) (strip (ldT (8 * K) b m))
  | _ => false

/-- **What a load gives**: of its row's numbers, those that the product says. -/
theorem loaded (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) {kd p : Nat} {sum : Nat → Option Nat} (H : Shows W kd p sum) {D K : Nat} {b : Bool} (hD : ldIs D K b = true) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = D)
    {n s : Nat} (hn : World.rnd W t i = n + 1) (hj : Job W t.1 n kd (p / 240) s) {q : Nat} (hq : q < 4) (hrow : p % 240 = 120 * ((wp t - 8) / 4) + 8 * K + (2 * (ln t % 4) + q % 2)) (hr : p % 240 < W.ρ t i 23676)
    {v : Nat} (hv : sum (128 * (2 * s + rk t) + (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q / 2)))) = some v) : W.ρ t (i + 1) (ans D q) = v := by
  have hpi : W.Past t i := hp.mono (Nat.le_succ i)
  unfold ldIs at hD
  split at hD
  swap; · cases hD
  rename_i sh ds a o hh hl0
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hds⟩, hnd⟩, rfl⟩, rfl⟩, hK⟩, h85⟩, h91⟩, htc⟩, hT⟩ := hD
  obtain ⟨ta, hta, hT⟩ := (Option.any_eq_true _ _).1 hT
  obtain ⟨m, -, hT⟩ := List.any_eq_true.1 hT
  have hl : line (W.pc t i) = (none, .tcLd .s16x256b false ds a 0 0) := (congrArg line hpc).trans hl0
  have hrc := List.getElem?_eq_getElem hi
  have N0 := W.nx hrc
  have hd : W.Done t i := hp i (Nat.lt_succ_self i)
  have hv0 : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := good_valid hrc (fine_all TN hrc hd)
  have h6 : 8 ≤ wp t := by
    have h1 := List.all_eq_true.1 lds_at D (by obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 htc; rw [Nat.beq_eq] at h3; rw [h3]; exact h2)
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [← hpc, role hi hpi (by omega)] at h2; simpa [ble_dec] using h2
  have w16 := W.wp_lt t
  obtain ⟨n', a1, a2, a3, a4, -⟩ := load_rows TN hi hpi (by omega) h6
  obtain rfl : n' = n := by omega
  have h284 : W.ρ t i 284 = wp t := (fit hi.le hpi (by omega)).1.base 284 rfl
  -- the address
  have ha : (W.st t i).val (env k d t) a = some (2097152 * (wp t % 4) + ((if b then 1048576 else 0) + (240 * (n' % 2) + rowK (wp t) (8 * K) (W.ρ t i 23676)))) := by
    rw [rd_ok N0.win N0.lt32 N0.on.2 (by rw [show (W.st t i).pc = D from hpc]; exact hta), ← strip_eval, sameT_eq hT, strip_eval, ldT_eval h284 h6 w16 rfl a4 (by omega)]
    have hph : W.ρ t i 140449 % 2 = n' % 2 := by
      have h0 := List.all_eq_true.1 lds_at (W.pc t i) (by rw [hpc]; obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 htc; rw [Nat.beq_eq] at h3; rw [h3]; exact h2)
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h0
      obtain ⟨m', e1, e2⟩ := grown ep_ok grow_ep h0.1.1.2 h0.1.2 ((W.way t).pc_lt hi) hi.le rfl
      rw [rnd_is h6] at a1
      change (cnt (W.st t) 2918 i : Int) = _ at e1; omega
    rw [hph]
  have hrK : rowK (wp t) (8 * K) (W.ρ t i 23676) = 120 * ((wp t - 8) / 4) + 8 * K := by
    unfold rowK; rw [ite_eq_left (by unfold r16; omega)]
  rw [hrK] at ha
  -- the step
  obtain ⟨told, pick, hst⟩ := N0.step_of hl hv0
  simp only [Instr.step] at hst
  replace hst := bind_iff.1 hst; obtain ⟨va, c1, hst⟩ := hst
  rw [ha] at c1; cases c1
  replace hst := bind_iff.1 hst; obtain ⟨ls, c2, hst⟩ := hst
  unfold tcIssue at hst
  replace hst := bind_iff.1 hst; obtain ⟨⟨r1, z⟩, c3, hst⟩ := hst
  obtain ⟨c4, c5⟩ := Prod.mk.inj (Option.some.inj hst)
  subst c5
  have hf1 : r1.fails = false := by
    have := fine_all TN hrc hd
    rw [← c4] at this
    unfold StepOut.fails at this ⊢
    simpa using this
  obtain ⟨u0, c6, c7, -⟩ := meet_gives (by fullmask) c3 hf1
  cases c6
  -- its cells
  obtain ⟨d0, d1, d2, d3, rfl⟩ : ∃ d0 d1 d2 d3, ds = [d0, d1, d2, d3] := by
    match ds, hds with
    | [d0, d1, d2, d3], _ => exact ⟨_, _, _, _, rfl⟩
  have hlane : (env k d t).lane.val = ln t := rfl
  have hlt := ln_lt t
  have cell : ∀ j < 4, ls[j]? = some (.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (j / 2))) (240 * (n' % 2) + (120 * ((wp t - 8) / 4) + 8 * K + (2 * (ln t % 4) + j % 2)))) := fun j hj => by
    unfold Env.tcCells at c2
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Bool.false_eq_true, ite_false, List.range_one, List.map_cons, List.map_nil, Nat.one_mul, Nat.add_zero, reduceCtorEq, false_and] at c2
    have e0 : ((List.range 4).flatMap fun j => [tmemAt (tmemAt (2097152 * (wp t % 4) + ((if b then 1048576 else 0) + (240 * (n' % 2) + (120 * ((wp t - 8) / 4) + 8 * K)))) 0 0) (TcShape.off .s16x256b (env k d t).lane j).1 (TcShape.off .s16x256b (env k d t).lane j).2]) =
        (List.range 4).map fun j => tmemAt (tmemAt (2097152 * (wp t % 4) + ((if b then 1048576 else 0) + (240 * (n' % 2) + (120 * ((wp t - 8) / 4) + 8 * K)))) 0 0) (TcShape.off .s16x256b (env k d t).lane j).1 (TcShape.off .s16x256b (env k d t).lane j).2 := rfl
    rw [e0] at c2
    have hlj : j < ls.length := by rw [mapM_len c2, List.length_map, List.length_range]; exact hj
    obtain ⟨x, g1, g2⟩ := mapM_nth c2 (List.getElem?_eq_getElem hlj)
    rw [List.getElem?_map, List.getElem?_range hj] at g1
    cases g1
    have g3 := List.getElem?_eq_getElem hlj
    replace g2 := (Option.ite_none_right_eq_some.1 g2).2
    obtain ⟨B, hB, hBv, hBw⟩ : ∃ B, (B = 0 ∨ B = 16) ∧ (if b then 1048576 else 0) = 65536 * B ∧ (if b then 16 else 0) = B := by cases b <;> [exact ⟨0, .inl rfl, rfl, rfl⟩; exact ⟨16, .inr rfl, rfl, rfl⟩]
    rw [hBv, hlane] at g2
    rw [hBw]
    have hn2 : n' % 2 < 2 := Nat.mod_lt _ (by decide)
    have hw4 : wp t % 4 < 4 := Nat.mod_lt _ (by decide)
    have hoff : TcShape.off .s16x256b (ln t) j = (ln t / 4 + 8 * (j / 2), 2 * (ln t % 4) + j % 2) := by
      show (ln t / 4 + 8 * (j % 4 / 2), 8 * (j / 4) + 2 * (ln t % 4) + j % 2) = _
      rw [Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.mul_zero, Nat.zero_add]
    simp only [hoff] at g2
    have hh1 : (wp t - 8) / 4 ≤ 1 := by omega
    generalize wp t % 4 = w4 at *
    generalize (wp t - 8) / 4 = h1 at *
    generalize n' % 2 = f at *
    generalize ln t = l0 at *
    have e : tmemAt (tmemAt (2097152 * w4 + (65536 * B + (240 * f + (120 * h1 + 8 * K)))) 0 0) (l0 / 4 + 8 * (j / 2)) (2 * (l0 % 4) + j % 2) = 2 ^ 16 * (32 * w4 + B + (l0 / 4 + 8 * (j / 2))) + (240 * f + (120 * h1 + 8 * K + (2 * (l0 % 4) + j % 2))) := by unfold tmemAt; omega
    rw [e] at g2
    have q1 : (2 ^ 16 * (32 * w4 + B + (l0 / 4 + 8 * (j / 2))) + (240 * f + (120 * h1 + 8 * K + (2 * (l0 % 4) + j % 2)))) / 2 ^ 16 = 32 * w4 + B + (l0 / 4 + 8 * (j / 2)) := by omega
    have q2 : (2 ^ 16 * (32 * w4 + B + (l0 / 4 + 8 * (j / 2))) + (240 * f + (120 * h1 + 8 * K + (2 * (l0 % 4) + j % 2)))) % 2 ^ 16 = 240 * f + (120 * h1 + 8 * K + (2 * (l0 % 4) + j % 2)) := by omega
    rw [W.set.cellAt t (by rw [q1]; omega) (by rw [q2]; omega), q1, q2] at g2
    rw [g3]; exact congrArg some (Option.some.inj g2).symm
  have hlen : ls.length = 4 := by unfold Env.tcCells at c2; rw [mapM_len c2]; simp
  -- the read of its cell
  have hu : ((W.runs t)[i].unit[0]?).bind (·[q]?) = some ⟨[Loc.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q / 2))) (240 * (n' % 2) + p % 240)], .read .weak (.feed .tmem) (told.unit 0 q)⟩ := by
    rw [← c4, hrow]
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_zipIdx, cell q hq, Option.map_some, Nat.zero_add]
  obtain ⟨r, i0, b1, r1', r2, r3, -, r5⟩ := unit_there hx hrc hu
  have r5 := r5 _ (by rw [← c4]; rfl)
  have r3 := r3 _ _ _ rfl
  have hin : W.H.In r (.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q / 2))) (240 * (n' % 2) + p % 240)) := by
    unfold Exec.In; simp only [Exec.fp, r1', r2]; exact List.mem_singleton.2 rfl
  have hR : 32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q / 2)) < 128 := by split <;> omega
  obtain ⟨q', s1, s2⟩ := H r5 r1' h6 a1 hj hR hin v hv
  have hfp : W.H.fp r = [Loc.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q / 2))) (240 * (n' % 2) + p % 240)] := by simp only [Exec.fp, r1', r2]
  have hrv : W.H.rv r = told.unit 0 q := by
    have : b1 = ⟨b1.fp, .read .weak (.feed .tmem) (told.unit 0 q)⟩ := by rw [← r3]
    simp only [Exec.rv, Exec.acc?, r1']; rw [this]; simp [Op.mapR, Op.rv?]
  rw [hfp] at s1
  obtain rfl : q' = 0 := by
    cases q' with
    | zero => rfl
    | succ q' => simp at s1
  rw [hrv, W.he.space, show (k.prog d).space (.cell t.1 (32 * (wp t % 4) + (if b then 16 else 0) + (ln t / 4 + 8 * (q / 2))) (240 * (n' % 2) + p % 240)) = .tmem from rfl] at s2
  -- its register
  obtain ⟨x, hx1⟩ : ∃ x, told.unit 0 q = .num x := by
    cases h9 : told.unit 0 q <;> rw [h9] at s2 <;> first | exact ⟨_, rfl⟩ | cases s2
  rw [hx1] at s2
  have s2 : bits x (32 * 0) 32 = v := Option.some.inj s2
  obtain ⟨dq, hdq⟩ : ∃ dq, [d0, d1, d2, d3][q]? = some dq := ⟨_, List.getElem?_eq_getElem hq⟩
  have hg := (W.way t).gave hi (k := q) (r := dq) (by rw [show line (W.st t i).pc = _ from hl]; exact hdq) (by omega)
  rw [show (W.st t i).pc = D from hpc] at hg
  rw [hg, c7, hlen]
  have hreg := load_regs (fun j => (told.unit 0 j).loaded 4 (pick.num j)) [d0, d1, d2, d3] 0 (W.st t i) hnd q dq hdq
  have hfold : ([d0, d1, d2, d3].zip (tcPack false ((List.range 4).map fun j => (told.unit 0 j).loaded 4 (pick.num j)))).foldl (fun t (d, n) => t.set d n) (W.st t i) = ([d0, d1, d2, d3].zipIdx 0).foldl (fun t (d, j) => t.set d ((told.unit 0 j).loaded 4 (pick.num j))) (W.st t i) := rfl
  rw [hfold]
  erw [hreg]
  rw [Nat.zero_add, hx1, Option.getD_some, ← s2]
  simp [Val.loaded, bits]
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.loaded
