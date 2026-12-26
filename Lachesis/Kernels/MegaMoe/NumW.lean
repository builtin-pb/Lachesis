import Kernels.MegaMoe.NumV
import Kernels.MegaMoe.SlotP

/-! # The number that a store of the epilogue leaves, byte by byte, and that its load gives back -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- What a line stores, and what its `m`th access writes of that. -/
def putOf : Instr Nat → List (Src Nat) | .st _ _ _ _ xs | .stmatrix _ _ _ xs => xs | _ => []
def putWord : Instr Nat → List Nat → Nat → Nat
  | .st _ _ w _ _, ys, m => ys.getD m 0 % 2 ^ (8 * w)
  | .stmatrix n _ _ _, ys, m => bits (ys.getD (m / (4 / n)) 0) (8 * n * (m % (4 / n))) (8 * n)
  | _, _, _ => 0

theorem piece_inj {c a b w : Nat} (h0 : 0 < w) (h : piece c a w = piece c b w) : a = b := by
  have h1 : (piece c a w)[0]? = (piece c b w)[0]? := by rw [h]
  unfold piece at h1
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range h0] at h1
  have := (sm_inj (Option.some.inj h1)).2; omega
theorem piece_at {c a w j : Nat} (h : j < w) : (piece c a w)[j]? = some (sm c (a + j)) := by
  unfold piece; rw [List.getElem?_map, List.getElem?_range h]; rfl

/-- A transposed store that has done more than meet writes its registers, part by part. -/
theorem stm_ws {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {n : Nat} {tr : Bool} {a : Src Nat} {xs : List (Src Nat)} (hl : line s.pc = (none, .stmatrix n tr a xs)) (hv : Valid e s r s') {st : List (Ev Loc)} (h2 : r.own[2]? = some st) (hf : Ev.fail ∉ st) :
    ∃ (ys : List Nat) (ls : List (List Loc)), xs.mapM (s.val e) = some ys ∧ st = (ls.zip (ys.flatMap fun w => (List.range (4 / n)).map fun h => bits w (8 * n * h) (8 * n))).map fun (fp, y) => .acc ⟨fp, .write .weak y⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, h1, h⟩ := h
  refine ⟨ys, ?_⟩
  split at h
  · rename_i ls hls
    replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
    rcases meet_two (by fullmask) h with ⟨l2, h3⟩ | h3
    · rw [h3] at h2; exact ⟨ls, h1, (Option.some.inj h2).symm⟩
    · rw [h3] at h2; simp at h2
  · replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
    exfalso
    obtain ⟨_, -, h, -⟩ := meet_any h
    split at h
    · simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h
      rw [← h] at h2; simp [StepOut.fail, syncEvs] at h2
      rw [← h2] at hf; exact hf (.head _)
    · simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h
      rw [← h] at h2; simp [StepOut.fail] at h2

variable {c o : Nat} {e x : W.E} {t u : Thread k} {i j p kd r : Nat} {a : Int}

theorem kinds_line {p kd r : Nat} (hx : (p, kd, r) ∈ useL) (hw : puts kd = true) : (∃ a xs, line p = (none, .st .weak (.sp .shared) (wid kd) a xs)) ∧ stg kd = 0 ∨ (∃ a xs, line p = (none, .stmatrix (wid kd) true a xs)) ∧ stg kd = 2 := by
  have h := List.all_eq_true.1 ops_ok _ hx
  unfold opOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  dsimp only at h
  split at h <;> rename_i hl <;> first | cases hw | cases h | skip
  · exact .inl ⟨⟨_, _, hl⟩, rfl⟩
  · exact .inl ⟨⟨_, _, hl⟩, rfl⟩
  · exact .inr ⟨⟨_, _, hl⟩, rfl⟩
  · exact .inr ⟨⟨_, _, hl⟩, rfl⟩

/-- **What a store leaves in a byte.** -/
theorem put_value (V : Epi.Use W c o x u j p kd r a) (hw : puts kd = true) : ∃ m y ys, m < num kd ∧ plc kd r (wp u) (ln u) 0 m ≤ o ∧ o < plc kd r (wp u) (ln u) 0 m + wid kd ∧ W.H.ev x = .own u (u, j) (stg kd) (.acc ⟨piece u.1 (plc kd r (wp u) (ln u) 0 m) (wid kd), .write .weak y⟩) ∧
    (putOf (line p).2).mapM ((W.st u j).val (env k d u)) = some ys ∧ y = putWord (line p).2 ys m := by
  have pk : ∀ kd < 8, puts kd = true → kd < 7 ∧ kd ≠ 3 ∧ 0 < wid kd := by decide
  obtain ⟨hk7, hk3, hwd⟩ := pk _ V.kind.1 hw
  obtain ⟨x0, -, hx0, S, n, hn, h1, h2, y, hev, hd⟩ := V.own hk7
  obtain rfl := hx0 hk3
  obtain ⟨y, rfl⟩ : ∃ z, y = .write .weak z := by
    rcases hd with ⟨-, z, h⟩ | ⟨h, -⟩
    · exact ⟨z, h⟩
    · rw [hw] at h; cases h
  obtain ⟨i', m, rc, g1, g2, g3⟩ := own_pos hev
  cases g1
  obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
  obtain ⟨rc', ls, s1, -, s3, s4, s5, -⟩ := S.ex
  obtain rfl := Option.some.inj (g2.symm.trans s1)
  obtain rfl := Option.some.inj (g4.symm.trans s3)
  have hm : m < num kd := by rw [← s4]; exact (List.getElem?_eq_some_iff.1 g5).1
  obtain ⟨op, s6, s7⟩ := s5 m hm
  have e1 := Option.some.inj (g5.symm.trans s6)
  simp only [Ev.acc.injEq, Access.mk.injEq] at e1
  have hpl := piece_inj hwd e1.1
  have hvv := valid_of_ev hev (by simp) g2
  refine ⟨m, y, ?_⟩
  suffices h : ∃ ys, (putOf (line p).2).mapM ((W.st u j).val (env k d u)) = some ys ∧ y = putWord (line p).2 ys m by
    obtain ⟨ys, h3, h4⟩ := h
    exact ⟨ys, hm, by rw [← hpl]; exact h1, by rw [← hpl]; exact h2, by rw [← hpl]; exact hev, h3, h4⟩
  rcases kinds_line V.mem hw with ⟨⟨a, xs, hl⟩, hst⟩ | ⟨⟨a, xs, hl⟩, hst⟩
  · rw [hst] at g4
    obtain ⟨told, pick, h⟩ := (W.nx g2).step_of ((congrArg line V.pc).trans hl) hvv
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨ls, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨ys, b3, h⟩ := h
    obtain rfl := (Prod.mk.inj (Option.some.inj h)).1
    obtain rfl := Option.some.inj g4
    rw [hl]
    refine ⟨ys, b3, ?_⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at g5
    obtain ⟨⟨l, z⟩, g6, g7⟩ := g5
    have g8 := (List.getElem?_zip_eq_some.1 g6).2
    simp only [Ev.acc.injEq, Access.mk.injEq, Op.write.injEq, true_and] at g7
    simp only [putWord, List.getD_eq_getElem?_getD, g8, Option.getD_some]
    exact g7.2.symm
  · rw [hst] at g4
    obtain ⟨ys, ls, b3, b4⟩ := stm_ws (W.nx g2) ((congrArg line V.pc).trans hl) hvv g4 (fun hf => by
      obtain ⟨m', hm'⟩ := List.mem_iff_getElem?.1 hf
      have hm2 : m' < num kd := by rw [← s4]; exact (List.getElem?_eq_some_iff.1 hm').1
      obtain ⟨_, s8, -⟩ := s5 m' hm2
      rw [hm'] at s8; cases s8)
    rw [hl]
    refine ⟨ys, b3, ?_⟩
    rw [b4, List.getElem?_map, Option.map_eq_some_iff] at g5
    obtain ⟨⟨l, z⟩, g6, g7⟩ := g5
    have g8 := (List.getElem?_zip_eq_some.1 g6).2
    simp only [Ev.acc.injEq, Access.mk.injEq, Op.write.injEq, true_and] at g7
    obtain ⟨-, rfl⟩ := g7
    have hw12 : wid kd = 1 ∨ wid kd = 2 := by
      have : ∀ kd < 8, puts kd = true → stg kd = 2 → wid kd = 1 ∨ wid kd = 2 := by decide
      exact this _ V.kind.1 hw hst
    show z = bits (ys.getD (m / (4 / wid kd)) 0) (8 * wid kd * (m % (4 / wid kd))) (8 * wid kd)
    have flat : ∀ (q : Nat), 0 < q → ∀ (f : Nat → Nat → Nat) (ys : List Nat) (m z : Nat), (ys.flatMap fun w => (List.range q).map (f w))[m]? = some z → z = f (ys.getD (m / q) 0) (m % q) := by
      intro q hq f ys
      induction ys with
      | nil => intro m z h; simp at h
      | cons y ys ih =>
        intro m z h
        rw [List.flatMap_cons] at h
        by_cases hmq : m < q
        · rw [List.getElem?_append_left (by simpa using hmq), List.getElem?_map, List.getElem?_range hmq] at h
          rw [Nat.div_eq_of_lt hmq, Nat.mod_eq_of_lt hmq]; exact (Option.some.inj h).symm
        · rw [List.getElem?_append_right (by simpa using hmq)] at h
          have := ih _ _ h
          simp only [List.length_map, List.length_range] at this
          rw [this, show m / q = (m - q) / q + 1 from Nat.div_eq_sub_div hq (by omega), ← Nat.mod_eq_sub_mod (by omega), List.getD_cons_succ]
    exact flat _ (by rcases hw12 with h | h <;> rw [h] <;> decide) (fun w h => bits w (8 * wid kd * h) (8 * wid kd)) ys m z g8

/-- **A byte that is read is the byte that was stored.** -/
theorem byte_read {l : Loc} {q q' y n : Nat} (hrf : W.H.rf x l e) (h1 : (W.H.fp e)[q]? = some l) (h2 : (W.H.fp x)[q']? = some l) (hy : W.H.wv x = .num y) (h8 : (W.H.space l).bits = 8) (hn : W.H.rv e = .num n) : bits n (8 * q) 8 = bits y (8 * q') 8 := by
  obtain ⟨-, hrd, -, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  rcases W.ha.wf.rv_wf e hrd with ⟨ho, -⟩ | ⟨-, hp⟩
  · rw [hn] at ho; cases ho
  · have := (hp x l hrf).2 q q' (bits y (8 * q') 8) h1 h2 (by rw [h8, hy]; rfl)
    rw [hn, h8] at this
    exact Option.some.inj this
theorem space_sm (c o : Nat) : (W.H.space (sm c o)).bits = 8 := by rw [(home_sm W c o).2.1]; rfl

/-- A read of the epilogue's own bytes gets a number. -/
theorem read_number (TN : Totals W N) (late : OldFirst W) (hr : W.H.Reads e) (h : ∀ l, W.H.In e l → ∃ c o t i p kd r a, l = sm c o ∧ Epi.Use W c o e t i p kd r a ∧ puts kd = false) : ∃ n, W.H.rv e = .num n := by
  refine (W.ha.wf.rv_wf e hr).number fun w l hrf => ?_
  obtain ⟨hw, -, -, hl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨c, o, t, i, p, kd, r, a, rfl, U, hk⟩ := h l hl
  obtain ⟨u, j, p', kd', r', V, h1, -⟩ := source TN late U hk hrf
  obtain ⟨n, hn⟩ := V.data.2.1 (V.writes.2 h1)
  rw [hn]; rfl

/-- The use that a line of the table makes of a byte. -/
theorem use_here (TN : Totals W N) (hx : (p, kd, r) ∈ useL) (hpc : W.pc t i = p) (hi : i < (W.runs t).length) (hof : W.Of e t i) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm c o)) (ho : Ours o) : ∃ a, Epi.Use W c o e t i p kd r a := by
  obtain ⟨b, hb, -⟩ := seg_of hx
  have h0 : cnt (W.st t) 5430 i = 0 := (not_last hi.le (by rw [hpc]; exact hb)).1
  obtain ⟨t', i', p', kd', r', a, U⟩ := use_of TN hl (of_not_init hof) hm ho (.inl fun t2 i2 h2 => by obtain ⟨rfl, rfl⟩ := of_one hof h2; exact h0)
  obtain ⟨rfl, rfl⟩ := of_one hof U.of
  have hp : p' = p := U.pc.symm.trans hpc
  have := List.all_eq_true.1 (List.all_eq_true.1 uses_one _ U.mem) _ hx
  rw [hp, Nat.beq_refl, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl, rfl⟩ := this
  subst hp
  exact ⟨a, U⟩

/-- **What a load of the epilogue's bytes gives**, access by access: the read, its number, and the register. -/
theorem load_value (TN : Totals W N) (hx : (p, kd, r) ∈ useL) (hkd : kd = 1 ∨ kd = 3 ∨ kd = 4) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = p) :
    ∃ x0 < 40, (kd ≠ 3 → x0 = 0) ∧ (kd = 3 → ∀ a ds o1, line p = (none, .ld .weak (.sp .shared) 2 ds a) → (W.st t i).val (env k d t) a = some (sa (rk t) o1) → o1 % 2 = 0 → o1 < 40000 → plc 3 r (wp t) (ln t) x0 0 = o1) ∧ ∀ n < num kd, ∃ (e : W.E) (v : Val) (z : Nat), W.H.ev e = .own t (t, i) 0 (.acc ⟨piece t.1 (plc kd r (wp t) (ln t) x0 n) (wid kd), .read .weak .ret v⟩) ∧ W.ρ t (i + 1) (ans p n) = v.loaded (wid kd) z := by
  have hpi : W.Past t i := hp.mono (Nat.le_succ i)
  have hrc := List.getElem?_eq_getElem hi
  have hd : W.Done t i := hp i (Nat.lt_succ_self i)
  have hv := good_valid hrc (fine_all TN hrc hd)
  have N0 := W.nx hrc
  obtain ⟨x0, h0, h1, S⟩ := use_stg TN hrc hpi hv hx hpc (by omega) (by omega)
  have hst : stg kd = 0 := by rcases hkd with rfl | rfl | rfl <;> rfl
  have hpu : puts kd = false := by rcases hkd with rfl | rfl | rfl <;> rfl
  rw [hst, hpu] at S
  obtain ⟨ds, a, hl, hds⟩ : ∃ ds a, line p = (none, .ld .weak (.sp .shared) (wid kd) ds a) ∧ ds.length = num kd := by
    have h := List.all_eq_true.1 ops_ok _ hx
    unfold opOk at h
    rw [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    dsimp only at h
    split at h <;> rename_i hl <;> first | (rcases hkd with h1 | h1 | h1 <;> cases h1; done) | cases h | skip
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact ⟨_, _, hl, h.1⟩
    · rw [Nat.beq_eq] at h; exact ⟨_, _, hl, h⟩
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact ⟨_, _, hl, h.1.1⟩
  have hnd : ds.Nodup := by
    have h2 : (useL.all fun x => match line x.1 with | (_, .ld _ _ _ ds _) => decide ds.Nodup | _ => true) = true := by decide +kernel
    have := List.all_eq_true.1 h2 _ hx
    rw [hl] at this; exact of_decide_eq_true this
  obtain ⟨va, ls, u, pk, b1, b2, b3, b4⟩ := N0.rec_ld ((congrArg line hpc).trans hl) hv
  refine ⟨x0, h0, h1, fun h3 a' ds' o1 q1 q2 q3 q4 => ?_, fun n hn => ?_⟩
  · subst h3
    rw [q1] at hl; cases hl
    rw [q2] at b1; cases b1
    have hds : ds.length = 1 := hds
    have hs : smBytes = 205940 := rfl
    change Env.elems _ _ 2 _ _ = _ at b2
    rw [show sa (rk t) o1 = adr t.1 o1 by rw [adr_def]; rfl, hds, elems_own W.set (by decide) (by omega) (by decide) q3 (by decide)] at b2
    obtain rfl := Option.some.inj b2
    obtain ⟨rc', ls', s1, -, s3, s4, s5, -⟩ := S.ex
    obtain rfl := Option.some.inj (hrc.symm.trans s1)
    obtain ⟨op, s6, -⟩ := s5 0 (by decide)
    rw [b3] at s3
    obtain rfl := Option.some.inj s3
    simp only [List.range_one, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.getElem?_cons_zero, Option.some.injEq, Ev.acc.injEq, Access.mk.injEq] at s6
    have := piece_inj (w := 2) (by decide) s6.1
    simpa using this.symm
  · obtain ⟨e, y, h2, h3⟩ := S.there hd hn
    obtain ⟨v, rfl⟩ : ∃ v, y = .read .weak .ret v := by
      rcases h3 with ⟨h, -⟩ | ⟨-, h⟩
      · cases h
      · exact h
    obtain ⟨i', m, rc, g1, g2, g3⟩ := own_pos h2
    cases g1
    obtain rfl := Option.some.inj (hrc.symm.trans g2)
    obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
    obtain ⟨rc', ls', s1, -, s3, s4, s5, -⟩ := S.ex
    obtain rfl := Option.some.inj (g2.symm.trans s1)
    obtain rfl := Option.some.inj (g4.symm.trans s3)
    have hm : m < num kd := by rw [← s4]; exact (List.getElem?_eq_some_iff.1 g5).1
    obtain ⟨op, s6, -⟩ := s5 m hm
    have e1 := Option.some.inj (g5.symm.trans s6)
    simp only [Ev.acc.injEq, Access.mk.injEq] at e1
    have hpl := piece_inj (by rcases hkd with rfl | rfl | rfl <;> decide) e1.1
    have hmn : m = n := by
      rcases hkd with rfl | rfl | rfl
      · simp only [plc] at hpl; omega
      · change n < 1 at hn; change m < 1 at hm; omega
      · simp only [plc] at hpl; omega
    subst hmn
    rw [b3] at g4
    obtain rfl := Option.some.inj g4
    rw [List.getElem?_map, Option.map_eq_some_iff] at g5
    obtain ⟨⟨l, z⟩, g6, g7⟩ := g5
    rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at g6
    obtain ⟨l', -, g6⟩ := g6
    simp only [Prod.mk.injEq, Nat.zero_add] at g6
    obtain ⟨rfl, rfl⟩ := g6
    simp only [Ev.acc.injEq, Access.mk.injEq, Op.read.injEq, true_and] at g7
    obtain ⟨-, rfl⟩ := g7
    refine ⟨e, _, pk m, h2, ?_⟩
    obtain ⟨dm, hdm⟩ : ∃ dm, ds[m]? = some dm := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hg := (W.way t).gave hi (k := m) (r := dm) (by rw [show line (W.st t i).pc = _ from (congrArg line hpc).trans hl]; exact hdm) (by rcases hkd with rfl | rfl | rfl <;> (simp only [num, List.getD_cons_zero, List.getD_cons_succ] at hm; omega))
    rw [show (W.st t i).pc = p from hpc, b4] at hg
    have hreg := load_regs (fun j => (u j).loaded (wid kd) (pk j)) ds 0 (W.st t i) hnd m dm hdm
    rw [hg]
    show ((TState.adv _).regs dm).getD 0 = _
    simp only [TState.adv]
    rw [hreg, Option.getD_some, Nat.zero_add]
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.put_value
