import Kernels.GatedDelta.TruthSeed

/-! # What the seeds and the edits of a map do -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The map that a seed or an edit is about. -/
def lineMap (p : Nat) : Fin 4 :=
  if p < 5325 then 0 else if p < 5341 then 1 else if p < 5357 then 2 else if p < 5437 then 0 else if p < 5456 then 1 else if p < 6426 then 2 else 3
/-- The edits of a map's length, and the register that they take it from. -/
def isDim (p : Nat) : Bool := [5423, 5442, 5461, 6513].contains p
def dimReg (p : Nat) : Nat := if p < 6426 then 6487 else 7385

def consts (j : Fin 4) : List (MapField × Nat) :=
  [(.dim 0, 128), (.stride 0, if j.val < 2 then 4096 else 8192), (.dim 2, if j.val < 2 then 16 else 2),
   (.stride 1, 256), (.dim 3, if j.val < 2 then 1 else 16),
   (.stride 2, if j.val < 2 then 0 else 512), (.dim 4, 1), (.stride 3, 0)]

theorem consts_in {j : Fin 4} {f : MapField × Nat} (h : f ∈ consts j) (n : Nat) : f ∈ fields k j n ∧ f.1 ≠ .dim 1 := by
  simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;> simp [fields]

noncomputable def editOk (p : Nat) : Bool := match line p with
  | (none, .tmapReplace (.sp .global) (.disp x 64 (.ofNat o)) f (.reg r)) =>
    Nat.beq (if x = 7345 then 3 else o / 128) (lineMap p) && Nat.blt r regs && !inS (spanOf r) 0 && inS (spanOf r) p && Nat.blt p Site.length &&
    bif isDim p then f == .dim 1 && Nat.beq r (dimReg p) else match defsOf r with
      | [p'] => match line p' with
        | (none, .alu .mov r' [.imm c]) => Nat.beq r r' && (consts (lineMap p)).contains (f, c)
        | (none, .ld .weak (.sp .param) w [r'] (.imm a)) => Nat.beq w 8 && Nat.beq r r' && f == .address && parFits a 8 1 && Nat.beq a (262144 * ([26, 27, 28, 29][lineMap p] + 1))
        | _ => false
      | _ => false
  | _ => false

theorem edits_ok : editLines.all editOk = true := by decide +kernel

theorem tensor_addr (k : KLaunch) (j : Fin 4) : (k.arg [26, 27, 28, 29][j]).field 0 8 = (tensor j).addr k := by fin_cases j <;> rfl

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

/-- What an edit replaces and with what. -/
theorem edit_val (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hp : (H.st t i).pc ∈ editLines) :
    ∃ x o f r v, line (H.st t i).pc = (none, .tmapReplace (.sp .global) (.disp x 64 (o : Nat)) f (.reg r)) ∧ (if x = 7345 then 3 else o / 128) = (lineMap (H.st t i).pc).val ∧ (H.st t i).regs r = some v ∧
      (isDim (H.st t i).pc = true → f = .dim 1 ∧ v = H.num t i (dimReg (H.st t i).pc)) ∧ (isDim (H.st t i).pc = false → f ≠ .dim 1 ∧ ∀ n, (f, v) ∈ fields k (lineMap (H.st t i).pc) n) := by
  have ok := List.all_eq_true.1 edits_ok _ hp
  unfold editOk at ok
  split at ok
  · rename_i x o f r hl
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ok⟩ := ok
    have some_ : ∃ v, (H.st t i).regs r = some v := Option.isSome_iff_exists.1 ((H.st_tape t).full H.setup (hi.trans hn) h5 r h2 h4)
    cases hd : isDim (H.st t i).pc with
    | true =>
      rw [hd] at ok
      simp only [Bool.cond_true, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at ok
      obtain ⟨v, hv⟩ := some_
      exact ⟨x, o, f, r, v, hl, h1, hv, fun _ => ⟨ok.1, by rw [← ok.2, num, hv]; rfl⟩, fun h => by cases h⟩
    | false =>
      rw [hd] at ok
      simp only [Bool.cond_false] at ok
      split at ok
      · rename_i p' hdf
        split at ok
        · rename_i r' c hl'
          simp only [Bool.and_eq_true, Nat.beq_eq, List.contains_iff_mem] at ok
          obtain ⟨rfl, hc⟩ := ok
          have K := (Known.nil (H := H) (t := t) (n := n)).add hn r c (Nat.blt_eq.mpr h2) (.inl h3) fun {i r'} hi hr' hd' => by
            rw [hdf, List.mem_singleton] at hd'
            have hc := (H.st_tape t).fetch H.setup hr'
            rw [hd', hl'] at hc
            exact alu_step (o := .mov) (xs := [.imm c]) (ns := [c]) (by rw [hd']; exact hc) rfl rfl rfl ((H.st_tape t).next hr')
          exact ⟨x, o, f, r, c, hl, h1, K.get hi rfl r (c := c) (by simp) (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h5, h4⟩), fun h => by (cases h), fun _ => ⟨(consts_in (k := k) hc 0).2, fun n => (consts_in hc n).1⟩⟩
        · rename_i w r' a hl'
          simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at ok
          obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hf⟩, ha⟩ := ok
          have e1 : a / 262144 - 1 = [26, 27, 28, 29][lineMap (H.st t i).pc] := by
            rw [ha]; generalize [26, 27, 28, 29][lineMap (H.st t i).pc] = z; clear * -; omega
          have e2 : a % 262144 + 0 * 8 = 0 := by
            rw [ha]; generalize [26, 27, 28, 29][lineMap (H.st t i).pc] = z; clear * -; omega
          have K := (Known.nil (H := H) (t := t) (n := n)).add hn r ((tensor (lineMap (H.st t i).pc)).addr k) (Nat.blt_eq.mpr h2) (.inl h3) fun {i r'} hi hr' hd' => by
            rw [hdf, List.mem_singleton] at hd'
            rw [H.par hr' (past i hi) (by rw [hd']; exact hl') (by simp) hf (j := 0) (x := r) rfl, ← tensor_addr, e1, e2]
          exact ⟨x, o, _, r, (tensor (lineMap (H.st t i).pc)).addr k, hl, h1, K.get hi rfl r (c := (tensor (lineMap (H.st t i).pc)).addr k) (by simp) (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h5, h4⟩), fun h => by (cases h), fun _ => ⟨by simp, fun n => by simp [fields]⟩⟩
        · cases ok
      · cases ok
  · cases ok

theorem edit_addr (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hp : (H.st t i).pc ∈ editLines) {x o : Nat} {f a} (hl : line (H.st t i).pc = (none, .tmapReplace (.sp .global) (.disp x 64 (o : Nat)) f a))
    (hq : (if x = 7345 then 3 else o / 128) = (lineMap (H.st t i).pc).val) : (H.st t i).val (env k d t) (.disp x 64 (o : Nat)) = some (work k t.1 (lineMap (H.st t i).pc)) := by
  have s := H.setup
  have hf := List.all_eq_true.1 edits_form _ hp
  have b1 := (s.work_bounds t.1.isLt (j := 3) (by decide)).2.1
  have b2 := s.below .work
  rw [show editForm (line (H.st t i).pc) = some (x, o) by rw [hl]; rfl] at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hf
  obtain ⟨⟨h3, h5⟩, h⟩ := hf
  rcases h with ⟨⟨⟨rfl, h1⟩, h2⟩, h4⟩ | ⟨⟨rfl, rfl⟩, h4⟩
  · have hx := (known_work hn past).get hi rfl 2303 rfl (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h5, h3⟩)
    rw [disp_val hx (by unfold work at *; omega), ← hq]
    simp only [show ¬(2303 = 7345) by decide, ite_false]
    congr 1; unfold work; omega
  · have hx := (known_work hn past).get hi rfl 7345 rfl (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h5, h3⟩)
    rw [disp_val hx (by omega), ← hq]; rfl

/-- **An edit's record**: it exchanges the whole map, and of a map of the four with at most the step's rows it makes such a map. -/
theorem edit_rec (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc ∈ editLines) :
    ∃ x y, r.own = [[.acc ⟨gl k (work k t.1 (lineMap (H.st t i).pc)) 128, .rmw .weak (.atom .exch [y] 128) none x⟩]] ∧ y < 2 ^ 1024 ∧
      ∀ bits n, x = .num bits → k.mapOf bits = some (view k (lineMap (H.st t i).pc) n) → 0 < n → n ≤ T k →
        (isDim (H.st t i).pc = true → 0 < H.num t i (dimReg (H.st t i).pc) ∧ H.num t i (dimReg (H.st t i).pc) ≤ T k) →
        k.mapOf y = some (view k (lineMap (H.st t i).pc) (if isDim (H.st t i).pc then H.num t i (dimReg (H.st t i).pc) else n)) := by
  have s := H.setup
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  obtain ⟨x, o, f, a, v, hl, hq, hv, h1, h2⟩ := edit_val hn past le_rfl hp
  have ha := edit_addr hn past le_rfl hp hl hq
  have hb := (s.glBytes t (s.buffer .work) (a := work k t.1 (lineMap (H.st t i).pc)) (al := 128) (w := 128)
    (s.work_bounds t.1.isLt (lineMap _).isLt).1 (s.work_bounds t.1.isLt (lineMap _).isLt).2.1 (by decide) le_rfl (s.work_bounds t.1.isLt (lineMap _).isLt).2.2)
  have len := (s.gl_get (s.buffer .work) (s.work_bounds t.1.isLt (lineMap (H.st t i).pc).isLt).1 (s.work_bounds t.1.isLt (lineMap _).isLt).2.1).2.1
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  rw [hl] at hc
  have hva : (H.st t i).val (env k d t) (.reg a) = some v := hv
  obtain ⟨u, z, hst⟩ : ∃ u z, Instr.step (env k d t) (H.st t i) u z (.tmapReplace (.sp .global) (.disp x 64 (o : Nat)) f (.reg a)) = some (r, H.st t (i + 1)) := by
    rcases T.next hr with hv | hn
    · exact Flow.took hc rfl hv
    · exfalso
      have can : Can (env k d t) (H.st t i) (.tmapReplace (.sp .global) (.disp x 64 (o : Nat)) f (.reg a)) := by
        refine ⟨⟨fun _ => .arrived 0, fun _ _ => .arrived 0, fun _ => none⟩, ⟨fun _ => 0, fun _ _ _ => none⟩, ⟨[[.acc ⟨gl k (work k t.1 (lineMap (H.st t i).pc)) 128, .rmw .weak (.atom .exch [0] 128) none (.arrived 0)⟩]], []⟩, (H.st t i).adv, ?_⟩
        simp only [Instr.step, ha, hva, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        simp [guard]
      obtain ⟨_, _, hz⟩ := can.valid hc rfl
      exact hn.noStep.2 _ _ hz
  simp only [Instr.step, ha, hva, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq, exists_const] at hst
  obtain ⟨⟨h3, h4⟩, rfl, -⟩ := hst
  rw [len] at h3
  refine ⟨_, _, rfl, h3, fun bits n hx hm h0 hT hd => ?_⟩
  have fv : (f, v) ∈ fields k (lineMap (H.st t i).pc) (if isDim (H.st t i).pc then H.num t i (dimReg (H.st t i).pc) else n) ∧ (if f = .dim 1 then (if isDim (H.st t i).pc then H.num t i (dimReg (H.st t i).pc) else n) else n) = (if isDim (H.st t i).pc then H.num t i (dimReg (H.st t i).pc) else n) := by
    cases hz : isDim (H.st t i).pc with
    | true => obtain ⟨rfl, rfl⟩ := h1 hz; simp [fields]
    | false => obtain ⟨h5, h6⟩ := h2 hz; exact ⟨h6 _, by simp⟩
  have bd : 0 < (if isDim (H.st t i).pc then H.num t i (dimReg (H.st t i).pc) else n) ∧ (if isDim (H.st t i).pc then H.num t i (dimReg (H.st t i).pc) else n) ≤ GatedDelta.T k := by
    cases hz : isDim (H.st t i).pc with
    | true => exact hd hz
    | false => exact ⟨h0, hT⟩
  have st := view_set (old := n) fv.1 (by have := s.total_le; have := bd.2; omega)
  rw [fv.2] at st
  have hm' : (env k d t).mapOf bits = some (view k (lineMap (H.st t i).pc) n) := hm
  rcases h4 (view k (lineMap (H.st t i).pc) (if isDim (H.st t i).pc then H.num t i (dimReg (H.st t i).pc) else n)) (by rw [hx]; simp only [hm', Option.bind_some, st]; rfl) with h | h
  · exact h
  · exact (h (s.view_reads t _ bd.1 bd.2)).elim

end History
end Lachesis.GatedDelta
