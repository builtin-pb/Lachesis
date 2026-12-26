import Kernels.MegaMoe.Places4
import Kernels.MegaMoe.RowT

/-! # Who writes the words of the blocks of rows, and what a read of one gives -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- A read of a word all of whose writers are atomic with it has the word from one of them, or from the host's bytes alone. -/
theorem one_source {I : Ids} [I.One] {E : Type} {G : Exec I E} (ha : G.Admitted) {r : E} (hr : G.Reads r) (h : ∀ {e l}, G.rf e l r → G.IsInit e ∨ G.AtomicWith r e ∧ ∀ l, G.In r l → G.In e l) :
    (∀ e l, G.rf e l r → G.IsInit e) ∨ ∃ e, ¬G.IsInit e ∧ ∀ l, G.In r l → G.rf e l r := by
  by_cases h0 : ∀ e l, G.rf e l r → G.IsInit e
  · exact .inl h0
  simp only [not_forall] at h0
  obtain ⟨e, l0, h1, h2⟩ := h0
  refine .inr ⟨e, h2, fun l hl => ?_⟩
  obtain ⟨h3, h4⟩ := (h h1).resolve_left h2
  obtain ⟨e', h5⟩ := ha.wf.rf_total r l hr hl
  by_cases he : e' = e
  · exact he ▸ h5
  exfalso
  have hw := (ha.wf.rf_wf _ _ _ h1).1
  obtain ⟨hw', -, hl', -⟩ := ha.wf.rf_wf _ _ _ h5
  have no := ha.atomic h5 h3 (.inr ⟨_, h1⟩)
  rcases h h5 with h6 | ⟨h6, h7⟩
  · exact no (ha.wf.co_init _ _ h6 hw ⟨l, hl', h4 l hl⟩ he)
  · rcases ha.wf.co_total _ _ hw' hw ⟨l, hl', h4 l hl⟩ he with h8 | h8
    · exact no h8
    · exact ha.atomic h1 h6 (.inr ⟨_, h5⟩) h8

/-- A poll of one word against a register. -/
theorem spin_reg {t : Thread k} {i j : Nat} {e : W.E} {fp : List Loc} {sm0 sm : Strength Rd} {c0 : Cond} {u : Val} {w x y m n wd : Nat} {a : Src Nat} {cm : Cmp} (he : W.H.ev e = .own t (t, i) j (.acc ⟨fp, .read sm0 (.wait c0) u⟩)) (hl : line (W.pc t i) = (none, .spin sm (.sp .global) w x a [(.setp cm wd false, y, [.reg x, .reg m])] y true)) (hm : m ≠ x) (hn : (W.st t i).regs m = some n)
    {v : Nat} (ha : (W.st t i).val (env k d t) a = some v) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 371311872) (h3 : v % w = 0) (h4 : 0 < w) : fp = gl k v w ∧ sm0 = sm ∧ j = 1 ∧ ∃ z, u = .num z ∧ AluOp.apply (.setp cm wd false) [z, n] = 0 := by
  obtain ⟨i', n', rc, h, hr, hs⟩ := own_pos he
  cases h
  have hv := valid_of_ev he (by simp) hr
  have N := W.nx hr
  have hb : (env k d t).bytes (.sp .global) w w v = some (gl k v w) := W.set.glBytes t (buf_room W).1 h1 (by omega) h4 h3
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, -⟩ := Prod.mk.inj (Option.some.inj h)
  rw [← h5] at hs
  have hs' : j = 1 ∧ fp = gl k v w ∧ sm0 = sm ∧ c0 = c ∧ u = told.own 1 := by
    match j, n', hs with
    | 0, 0, hs => simp at hs
    | 0, n + 1, hs => simp at hs
    | 1, 0, hs => simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at hs; injection hs with q1 q2; injection q2 with _ q2 q3 q4; injection q3 with q3; exact ⟨rfl, q1.symm, q2.symm, q3.symm, q4.symm⟩
    | 1, n + 1, hs => simp at hs
    | j + 2, _, hs => simp at hs
  obtain ⟨q0, q1, q2, q3, q4⟩ := hs'
  refine ⟨q1, q2, q0, ?_⟩
  have hans := W.ha.blocks_answers he rfl
  have hc : c0.eval u = some true := by simpa [Op.answers] using hans
  rw [q3, q4] at hc
  rw [q4]
  obtain ⟨z, hz⟩ : ∃ z, told.own 1 = .num z := by
    unfold Cond.loop at g3
    obtain ⟨cb, -, g3⟩ := Option.bind_eq_some_iff.1 g3
    cases g3
    cases hz : told.own 1 <;> rw [hz] at hc <;> first | exact ⟨_, rfl⟩ | cases hc
  have hit : ∀ z, iter (env k d t) (W.st t i) x [(.setp cm wd false, y, [.reg x, .reg m])] z = some (((W.st t i).set x z).set y (AluOp.apply (.setp cm wd false) [z, n])) := fun z => by
    have u1 : ∀ xs, (AluOp.setp cm wd false).unspec xs = none := fun _ => rfl
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true, hm, ite_false, hn]; rfl
  refine ⟨z, hz, ?_⟩
  rw [hz, Cond.loop_iter g3 (by simp) z, hit, Option.bind_some] at hc
  simpa [TState.set] using hc

/-- How often warps 0 to 3 have passed their block's two barriers. -/
def dayT : List (Nat × Nat × Int) := [(0, 365, 0), (365, 578, 1), (578, 616, 2), (616, 852, 1), (852, 1170, 2), (5924, 5929, 1)]
theorem dayT_ok : ∀ q < len, potOk (tab dayT) [(364, 1), (577, 1)] q = true := tab_ok (by decide +kernel)
theorem dayT_2 : ((List.range 1138).all fun p => !(Nat.ble 578 p && Nat.blt p 616 || Nat.ble 852 p) || decide (tab dayT p = some 2)) = true := by decide +kernel
theorem zero_lines : ((List.range len).all fun p => !zeroSt p || Nat.beq p 511 || Nat.beq p 778 || (Nat.ble 578 p && Nat.blt p 616 || Nat.ble 852 p && Nat.blt p 1138) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true := by decide +kernel
theorem word511 : inTab 511 155357952 155611392 = true ∧ inTab 778 155357952 155611392 = true := by decide +kernel

namespace World
theorem days {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hw : wp t < 4) : cntL (barLs 1) (W.st t) i = cnt (W.st t) 364 i + cnt (W.st t) 577 i := by
  have no : ∀ m < i, W.pc t m ≠ 2758 ∧ W.pc t m ≠ 5430 := fun m hm => by
    have key : ∀ p ∈ [2758, 5430], ∀ w < 4, ∀ r < 2, (roleAt p).testBit (2 * w + r) = false := by decide +kernel
    constructor <;> intro h
    · have := role (by omega) (hp.mono hm.le) (by rw [h]; decide); rw [h, key _ (by simp) _ hw _ (rk_lt t)] at this; cases this
    · have := role (by omega) (hp.mono hm.le) (by rw [h]; decide); rw [h, key _ (by simp) _ hw _ (rk_lt t)] at this; cases this
  clear hi hp
  induction i with
  | zero => rfl
  | succ i ih =>
    have h0 := no i (Nat.lt_succ_self i)
    have := ih fun m hm => no m (by omega)
    simp only [cntL, cnt, this]
    change (_ + if W.pc t i ∈ [364, 577, 2758, 5430] then 1 else 0) = _ + (if W.pc t i = 364 then 1 else 0) + (_ + if W.pc t i = 577 then 1 else 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false, h0.1, h0.2]
    by_cases h1 : W.pc t i = 364
    · simp [h1]; omega
    · by_cases h2 : W.pc t i = 577 <;> simp [h1, h2]; omega
theorem day {t : Thread k} {i : Nat} {a : Int} (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : wp t < 4) (h : tab dayT (W.pc t i) = some a) : (cntL (barLs 1) (W.st t) i : Int) = a := by
  have := (W.way t).pot dayT_ok hi.le ((W.way t).pc_lt hi) h
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  rw [days hi.le hp hw]; push_cast; omega
/-- What stands before the first barrier. -/
theorem fore_d {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : wp t < 4) (h : W.pc t i < 364) : Fore W t i := by
  have := day (a := 0) hi hp hw (by unfold dayT tab; simp [ble_dec, blt_dec]; omega)
  unfold Fore; rw [ite_eq_left hw]
  refine ⟨by omega, fun h1 => ?_⟩
  simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at h1; omega

/-- The bytes of an access at a line of a table lie there. -/
theorem in_tab {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {lo hi' : Nat} (ht : inTab (W.pc t i) lo hi' = true) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (h : v + j = bufA k + o) : lo ≤ o ∧ o < hi' := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hs := starts_ok W t
  have hW := wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W i hi.le hp)
  unfold inTab at ht
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at ht
  have K : Known (starts k t) (allAt facts (plainR ++ plainG) (W.pc t i)) (W.pc t i) (W.ρ t i) :=
    known hi hp ht.1 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) ht.1)).1.small fun x hx => (List.mem_append.1 hx).elim (hW.2 N.lt x) (hW.1 x)
  have h2 := List.all_eq_true.1 ht.2 y hy
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h2.2
  obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
  obtain ⟨z, z1, z2, z3, -⟩ := le_ok (K.at_ hs (by simp) g3) g4
  have hv' := rd_ok N.win N.lt32 N.on.2 g1
  rw [hv, z1, starts_one] at hv'
  have := Option.some.inj hv'
  have z2 : lo ≤ z := z2
  have z3 : z ≤ hi' - y.2 := z3
  have := h2.1
  omega

/-- **Who writes one of the buffer's words below its places' numbers**: a line that clears, behind the farewell; or a line of the list in its table; or line 335 in the table of rows. -/
theorem writer {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (hlow : o < 155357952) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ st ∈ rc.own, Ev.acc b ∈ st) ∧
      (zeroSt (W.pc t i) = true ∧ Aft W t i ∨ (∃ x ∈ putL, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2) ∨ W.pc t i = 335 ∧ 21140224 ≤ o ∧ o < 22246144) := by
  obtain ⟨t, i, j, b, rc, hev, hr, hv, hp, hst, -, hg, y, hy, v, j2, g1, g2, -, g4⟩ := head_write hl hi hw ho (by omega)
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  refine ⟨t, i, j, b, rc, hev, hr, hv, hp, hst, ?_⟩
  rcases put_by hil hp hg hy g1 g2 g4 (by omega) with ⟨h3, -⟩ | h3 | h3
  · refine .inl ⟨h3, ?_⟩
    have h4 := List.all_eq_true.1 zero_lines _ (List.mem_range.2 ((W.way t).pc_lt hil))
    rw [show (W.st t i).pc = W.pc t i from rfl, h3] at h4
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at h4
    rcases h4 with (h4 | h4) | ⟨h4, h5⟩
    · have := in_tab hil hp (h4 ▸ word511.1) hy g1 g2 g4; omega
    · have := in_tab hil hp (h4 ▸ word511.2) hy g1 g2 g4; omega
    · have h6 := List.all_eq_true.1 (List.all_eq_true.1 h5 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
      rw [role hil hp (by omega)] at h6
      have hw4 : wp t < 4 := by simpa [blt_dec] using h6
      refine .inl ⟨hw4, ?_⟩
      have h7 := List.all_eq_true.1 dayT_2 (W.pc t i) (List.mem_range.2 (by omega))
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h7
      have := day (a := 2) hil hp hw4 (h7.resolve_left (by omega))
      omega
  · exact .inr (.inl h3)
  · exact .inr (.inr h3)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.writer
