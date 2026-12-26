import Kernels.MegaMoe.Rooms
import Kernels.MegaMoe.Once

/-! # The output is stored once, and read by nobody -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem ou0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5454, 0)]) [(5454, 1)] q = true := tab_ok (by decide +kernel)
theorem out_lines : (outLs.all fun p => match line p with | (none, .st .weak (.sp .global) 4 a [_, _, _, _]) => (gtaps (line p).2 == [(a, 16)]) | _ => false) = true := by decide +kernel
theorem late5454 : (roleAt 5454).testBit 16 = true ∧ ((List.range 16).all fun w => Nat.ble 8 w || !((roleAt 5454).testBit (2 * w) || (roleAt 5454).testBit (2 * w + 1))) = true := by decide +kernel

theorem row0 {w c : Nat} (hw : 8 ≤ w ∧ w < 16) (hc : c < 148) : ((w + 4294967288) % 2 ^ 32 * 148 + c) % 2 ^ 32 = 148 * (w - 8) + c := by omega

theorem out_once : (outLs.all fun p => onceOk 5454 [p] [(p + 1, 5872), (5454, 5455), (5872, 5873), (5923, 5924)]) = true := by decide +kernel
namespace World
theorem c3 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1 := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k d t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl
/-- **Which row a lane of the last part copies**: by its warp, its block, and how often it has been at the loop's head. -/
theorem out_row {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5454) : 8 ≤ wp t ∧ W.ρ t i 160416 = 148 * (wp t - 8) + t.1 + 1184 * cnt (W.st t) 5454 i := by
  have hw : 8 ≤ wp t := by
    have h2 := (fit hi hp (by omega)).2 (by rw [hpc]; decide)
    rw [hpc] at h2
    have h3 := List.all_eq_true.1 late5454.2 _ (List.mem_range.2 (W.wp_lt t))
    have h4 := rk_lt t
    rw [Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h3
    rcases h3 with h3 | h3
    · exact h3
    · rcases (show rk t = 0 ∨ rk t = 1 by omega) with h5 | h5 <;> rw [h5] at h2 <;> simp_all
  refine ⟨hw, ?_⟩
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 160416 = 148 * (wp t - 8) + t.1 + 1184 * cnt (W.st t) 5454 i) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have T := W.way t
  have hc := W.set.cta t
  have hpr : W.pc t j = 5453 ∨ W.pc t j = 5871 := by
    have h : predT 5454 = [5453, 5871] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  rcases hpr with h | h
  · have e := edge_far W hj h hq (edge_eq% 5453 5454) (v := 160416) (by find) (by decide)
    have F := (fit hj.le hpj (by omega)).1
    have h1 := T.pot ou0 (i := j) hj.le (T.pc_lt hj) (a := 0) (by rw [show (W.st t j).pc = 5453 from h]; decide +kernel)
    simp only [weigh] at h1
    simp only [Term.eval, op_mov, op_add, op_mad, F.base 284 rfl, c3 hj.le] at e
    have h2 : cnt (W.st t) 5454 (j + 1) = 0 := by
      simp only [cnt, show (W.st t j).pc = 5453 from h]; simp at h1 ⊢; omega
    rw [e, h2]
    have := W.wp_lt t
    rw [Nat.mul_zero, Nat.add_zero]
    exact row0 ⟨hw, this⟩ hc
  · have e := edge_far W hj h hq (edge_eq% 5871 5454) (v := 160416) (by find) (by decide)
    simp only [Term.eval, op_add] at e
    obtain ⟨j0, h1, h2, h3⟩ := T.since_dom d5454 hj.le (by rw [show (W.st t j).pc = 5871 from h]; decide) (T.pc_lt hj)
    have h4 := ih j0 h1.le h2 (hpj.mono h1.le)
    have h5 : W.ρ t j 160416 = W.ρ t j0 160416 := T.hold (H := 5454) (v := 160416) (fun q hq ho => by
      have := List.all_eq_true.1 own5454 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hj.le fun m h4 h5 h6 => by have := h3 m h4 h5; rw [h6] at this; cases this
    have h6 : cnt (W.st t) 5454 (j + 1) = cnt (W.st t) 5454 j0 + 1 := by
      have h7 : cnt (W.st t) 5454 (j0 + 1) = cnt (W.st t) 5454 j0 + 1 := by simp only [cnt, show (W.st t j0).pc = 5454 from h2, ite_true]
      rw [← h7]
      exact cnt_same (by omega) fun m h8 h9 h10 => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h9) with h11 | h11
        · have := h3 m (by omega) h11.le; rw [h10] at this; cases this
        · subst h11; rw [show (W.st t m).pc = 5871 from h] at h10; cases h10
    have h7 := row_out hj.le hpj (by omega)
    have h8 := (out_room W).2.2.2
    rw [e, h6, h5, h4]
    rw [h5, h4] at h7
    omega

theorem out_nums {r l n q b r' l' n' q' b' : Nat} (h : 4096 * r + 16 * l + 512 * n + 4 * q + b = 4096 * r' + 16 * l' + 512 * n' + 4 * q' + b') (h1 : l < 32) (h2 : n < 8) (h3 : q < 4) (h4 : b < 4) (h1' : l' < 32) (h2' : n' < 8) (h3' : q' < 4) (h4' : b' < 4) : r = r' ∧ l = l' ∧ n = n' ∧ q = q' := by omega

/-- A store of the last part, since its loop's head. -/
theorem out_head {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hc : W.pc t i ∈ outLs) : ∃ j < i, W.pc t j = 5454 ∧ W.ρ t i 160416 = W.ρ t j 160416 ∧ cnt (W.st t) 5454 i = cnt (W.st t) 5454 j + 1 := by
  have T := W.way t
  have hr := (by decide : ∀ p ∈ outLs, within [(5455, 5872)] p = true) _ hc
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5454 hi.le hr (T.pc_lt hi)
  have no : ∀ m, j < m → m ≤ i → W.pc t m ≠ 5454 := fun m h4 h5 h6 => by have := h3 m h4 h5; rw [show (W.st t m).pc = 5454 from h6] at this; cases this
  refine ⟨j, h1, h2, T.hold (H := 5454) (v := 160416) (fun q hq ho => by
      have := List.all_eq_true.1 own5454 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hi.le no, ?_⟩
  have h7 : cnt (W.st t) 5454 (j + 1) = cnt (W.st t) 5454 j + 1 := by simp only [cnt, show (W.st t j).pc = 5454 from h2, ite_true]
  rw [← h7]
  exact cnt_same (by omega) fun m h8 h9 => no m (by omega) h9.le
/-- At one place in a record is one event. -/
theorem own_same {e e' : W.E} {t : Thread k} {i j q : Nat} {x : Ev Loc} (h : W.H.ev e = .own t (t, i) j x) (h' : W.H.ev e' = .own t (t, i) j x) (hq : ∀ m, ownAt W.runs t i j m = some x → m = q) : e = e' := by
  obtain ⟨name, h1, h2⟩ := W.named
  obtain ⟨n, m, e1, e2, e3⟩ := Prog.own_name h2 h
  obtain ⟨n', m', e1', e2', e3'⟩ := Prog.own_name h2 h'
  cases e1; cases e1'
  exact h1 (by rw [e2, e2', hq _ e3, hq _ e3'])
/-- The address of store `n` of a row. -/
theorem out_val {t : Thread k} {i n : Nat} {x : Src Nat × Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : outLs[n]? = some (W.pc t i)) (hx : x ∈ gtaps (line (W.pc t i)).2) : (W.st t i).val (env k d t) x.1 = some (Arr.output.addr k + 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hr := (by decide : ∀ p ∈ outLs, 5454 < p ∧ p < 5872) _ (List.mem_of_getElem? hn)
  have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
  have h := List.all_eq_true.1 (List.all_eq_true.1 outs_ok (W.pc t i, n) (List.mk_mem_zipIdx_iff_getElem?.2 hn)) x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h.2
  have h3 := row_out hi.le hp hr
  have h4 := out_at hi.le hp ⟨by omega, by omega⟩
  obtain ⟨-, hB, -, hR⟩ := out_room W
  have h5 : W.ρ t i 2 = ln t := ln_num hi.le
  have h6 := ln_lt t
  rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2, outT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  by_cases h0 : n = 0
  · subst h0
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
    simp only [Term.eval, op_add, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), h4, h5]
    exact congrArg some (out_num (n := 0) hB h3 h6 (by decide) hR _ (by omega))
  · rw [show Nat.beq n 0 = false from by rw [beq_dec, decide_eq_false h0], Bool.cond_false]
    simp only [Term.eval, op_add, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), h4, h5]
    exact congrArg some (out_num hB h3 h6 hn8 hR _ (by omega))

/-- **Who touches the output**: a lane of the last part at store `n` of its row's eight; its element `q` lies where the row, the lane, `n` and `q` say. -/
theorem out_use (TN : Totals W N) {e : W.E} {x : Nat} (hx : x < Arr.size k .output) (hl : W.H.In e (.heap 1 x)) (hi : ¬W.H.IsInit e) :
    ∃ (t : Thread k) (i n q : Nat) (fp : List Loc) (y : Nat), i < (W.runs t).length ∧ W.Past t i ∧ outLs[n]? = some (W.pc t i) ∧ W.H.ev e = .own t (t, i) 0 (.acc ⟨fp, .write .weak y⟩) ∧ (∀ m, ownAt W.runs t i 0 m = some (.acc ⟨fp, .write .weak y⟩) → m = q) ∧ ownAt W.runs t i 0 q = some (.acc ⟨fp, .write .weak y⟩) ∧ q < 4 ∧
      ∃ b < 4, x = 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * q + b := by
  have hbuf : ∀ {o : Nat}, o < 371311872 → k.allocLoc 1 (bufA k + o) = some (.heap 1 x) → False := fun {o} h1 h2 => by
    rw [show bufA k + o = Arr.addr k .buffer + o from rfl, W.set.arr_loc .buffer h1] at h2; cases h2
  rcases dev_use TN hl hi with ⟨t, i, j, b, rc, hev, hr, hv, hp, ⟨st, s1, s2⟩, hg, -, hw, y, g1, v, j', g4, g5, -, g7⟩ | ⟨-, ⟨o, o1, o2, o3⟩ | ⟨-, ⟨o, o1, o2, o3⟩ | ⟨y, y1, z, y2, y3⟩⟩⟩
  · have hil := (List.getElem?_eq_some_iff.1 hr).1
    have hc : W.pc t i ∈ outLs := by
      by_contra hc
      obtain ⟨v', e1, e2, e3, -⟩ := gaddr_all hil hp (told_all TN (fun _ _ => no_trap) hil hp) hc y g1
      rw [g4] at e1; cases e1
      exact hbuf (o := v + j' - bufA k) (by omega) (by rw [show bufA k + (v + j' - bufA k) = v + j' by omega]; exact g7)
    -- the line and its address
    have Nx := W.nx hr
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hc
    have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
    have hln := List.all_eq_true.1 out_lines _ hc
    split at hln
    swap
    · cases hln
    rename_i a x0 x1 x2 x3 heq
    have hy : y = (a, 16) := by
      have := eq_of_beq hln; rw [this] at g1; exact List.mem_singleton.1 g1
    subst hy
    have hv0 : v = Arr.output.addr k + 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n := by
      have := out_val hil hp hn g1
      rw [g4] at this; exact Option.some.inj this
    -- its record
    obtain ⟨told, pick, hst⟩ := Nx.step_of (show line (W.st t i).pc = _ from heq) hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨v', e1, ls, e2, xs, e3, e4, -⟩ := hst
    rw [g4] at e1; cases e1
    have hls : ls.length = 4 := elems_length e2
    have hxs : xs.length = 4 := by simpa using (Front.mapM_getElem? e3).1
    have own : ∀ m : Nat, ownAt W.runs t i 0 m = ((ls.zip xs)[m]?).map fun (l, x) => .acc ⟨l, .write .weak (x % 2 ^ (8 * 4))⟩ := fun m => by
      simp only [ownAt, hr, Option.bind_some, ← e4, List.getElem?_cons_zero, List.getElem?_map]
    obtain ⟨name, n1, n2⟩ := W.named
    obtain ⟨i', q, p1, p2, p3⟩ := Prog.own_name n2 hev
    cases p1
    obtain rfl : j = 0 := by
      simp only [ownAt, hr, Option.bind_some, ← e4] at p3
      rcases j with _ | j
      · rfl
      · simp at p3
    have p3' := p3
    rw [own] at p3'
    obtain ⟨⟨fp, z⟩, p4, p5⟩ := Option.map_eq_some_iff.1 p3'
    injection p5 with p5; subst p5
    have hq : q < 4 := by have := (List.getElem?_eq_some_iff.1 p4).1; rw [List.length_zip, hls, hxs] at this; omega
    have at_ : ∀ {m : Nat} {l : List Loc} {z' : Nat}, (ls.zip xs)[m]? = some (l, z') → ∀ {x' : Nat}, Loc.heap 1 x' ∈ l → x' < Arr.size k .output → ∃ b < 4, x' = 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * m + b := fun {m l z'} h1 {x'} h2 h3 => by
      obtain ⟨-, b, h4, h5⟩ := Env.elems_get e2 (List.getElem?_zip_eq_some.1 h1).1 h2
      rw [W.set.global] at h5
      refine ⟨b, h4, ?_⟩
      have := KLaunch.allocLoc_inj h5 (W.set.arr_loc .output h3)
      omega
    have hin : Loc.heap 1 x ∈ fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    refine ⟨t, i, n, q, fp, _, hil, hp, hn, hev, fun m hm => ?_, p3, hq, at_ p4 hin hx⟩
    rw [own] at hm
    obtain ⟨⟨fp', z'⟩, m1, m2⟩ := Option.map_eq_some_iff.1 hm
    simp only [Ev.acc.injEq, Access.mk.injEq] at m2
    obtain ⟨b1, b2, b3⟩ := at_ p4 hin hx
    obtain ⟨b1', b2', b3'⟩ := at_ m1 (m2.1 ▸ hin) hx
    omega
  · exact (hbuf o2 o3).elim
  · exact (hbuf (by omega) o3).elim
  · exfalso
    rw [W.set.arr_loc y y2] at y3
    have := (Loc.heap.inj (Option.some.inj y3)).1
    simp only [Host, List.mem_cons, List.not_mem_nil, or_false] at y1
    rcases y1 with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)

/-- **The output's bytes are safe**: each is stored once, and by nobody read. -/
theorem safe_output (TN : Totals W N) {x : Nat} (hx : x < Arr.size k .output) : Safe W (.heap 1 x) := by
  have key : ∀ {e}, ¬W.H.IsInit e → W.H.In e (.heap 1 x) → ¬W.H.Reads e ∧ (∃ n, W.H.wv e = .num n) ∧ W.H.obj e = false ∧ (∀ op ∈ W.H.acc? e, op.2.defined) := fun {e} hi hl => by
    obtain ⟨t, i, n, q, fp, y, -, -, -, h, -⟩ := out_use TN hx hl hi
    refine ⟨by simp [Exec.Reads, Exec.acc?, h, Op.mapR, Op.reads], ⟨y, by simp [Exec.wv, Exec.acc?, h, Op.mapR]⟩, by simp [Exec.obj, Exec.acc?, h, Op.mapR, Op.obj], fun op ho => ?_⟩
    simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at ho
    subst ho; rfl
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' hu => (hne ?_).elim, fun {r w} hr hi _ hl _ _ => ((key hi hl).1 hr).elim, fun _ {e} hi _ hl => (key hi hl).2.2.2, fun {a b} _ _ ho hw hi' hl hl' => ?_, fun _ {e} _ _ _ _ => ?_, fun _ {e} h => ?_, fun _ _ {a} _ hi hl _ => ?_⟩
  · obtain ⟨t, i, n, q, fp, y, h1, h2, h3, h4, h5, h5b, h6, b1, h7, h8⟩ := out_use TN hx hl hi
    obtain ⟨t', i', n', q', fp', y', h1', h2', h3', h4', h5', h5b', h6', b1', h7', h8'⟩ := out_use TN hx hl' hi'
    obtain ⟨e1, e2, e3, e4⟩ := out_nums (h8.symm.trans h8') (ln_lt t) (List.getElem?_eq_some_iff.1 h3).1 h6 h7 (ln_lt t') (List.getElem?_eq_some_iff.1 h3').1 h6' h7'
    subst e3 e4
    have hpc : W.pc t i = W.pc t' i' := Option.some.inj (h3.symm.trans h3')
    obtain ⟨j, j1, j2, w1, w3⟩ := out_head h1 (List.mem_of_getElem? h3)
    obtain ⟨j', j1', j2', w1', w3'⟩ := out_head h1' (List.mem_of_getElem? h3')
    obtain ⟨g1, g2⟩ := out_row (by omega) (h2.mono j1.le) j2
    obtain ⟨g1', g2'⟩ := out_row (by omega) (h2'.mono j1'.le) j2'
    have c1 := W.set.cta t; have c2 := W.set.cta t'; have c3 := W.wp_lt t; have c4 := W.wp_lt t'
    rw [w1, w1', g2, g2'] at e1
    obtain rfl : t = t' := thr_ext (by omega) (by omega) e2
    obtain rfl : i = i' := (W.way t).once_eq (List.all_eq_true.1 out_once _ (List.mem_of_getElem? h3)) h1 h1' (List.mem_singleton_self _) (List.mem_singleton.2 hpc.symm) (by omega)
    cases h5b.symm.trans h5b'
    exact own_same h4 h4' h5
  · by_cases hin : W.H.IsInit a
    · obtain ⟨l, v, hv⟩ := hin
      have : v = _ := W.he.initial_value hv
      rw [Exec.wv, hv] at ho
      simp only [this] at ho
      have hl1 : l = .heap 1 x := by simpa [Exec.In, Exec.fp, hv, eq_comm] using hl
      subst hl1
      simp only [KLaunch.prog, KLaunch.init, Loc.init] at ho
      split at ho <;> cases ho
    · obtain ⟨n, h⟩ := (key hin hl).2.1; rw [h] at ho; cases ho
  · rw [W.he.space]; simp [KLaunch.prog, Vars.spaceOf]
  · obtain ⟨-, -, h, -⟩ := h
    rw [W.he.space] at h; simp [KLaunch.prog, Vars.spaceOf] at h
  · obtain ⟨n, h⟩ := (key hi hl).2.1; rw [h]; rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_output
