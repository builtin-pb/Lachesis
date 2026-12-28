import Kernels.MegaMhc.Tickets
import Kernels.MegaMhc.SharedSafe
import Kernels.MegaMhc.Writers

/-! # What a step on a buffer makes

Besides the counters' lines, a thread's own lines on a buffer are weak loads and stores of a few words side by side (`Ways.Use.store`, `Ways.Use.load`), so that a step reaches a byte once (`Ways.Use.once`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- How many bytes a line on a buffer has, and that its numbers are multiples of them. -/
def Glo.size : Glo → Nat
  | .count _ | .square | .preSquare _ | .squares | .products _ | .base | .new | .preSquares _ => 4
  | .product .. => 8
  | .y .. | .weight .. | .out .. => 16
def Glo.even : Glo → Bool
  | .y c _ e _ | .weight c _ e => Nat.beq (c % 8) 0 && Nat.beq (e % 16) 0
  | .out c _ _ => Nat.beq (c % 8) 0
  | _ => true
set_option maxRecDepth 100000 in
private theorem sizes_all : (Tag.all.all fun t => t.heap.all fun x => Nat.beq x.2.1 x.2.2.size && x.2.2.even) = true := by decide +kernel

/-- The lines, by their registers. -/
def onGlobal : Instr Nat → Option (Bool × Nat × Nat)
  | .ld .weak (.sp .global) w ds _ => bif decide ds.Nodup then some (false, w, ds.length) else none
  | .st .weak (.sp .global) w _ xs => some (true, w, xs.length)
  | _ => none
set_option maxRecDepth 100000 in
private theorem lines_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with
    | some (.gl st n a) => isCount a || (it.on.isNone && decide (it.args.head? = some a) && match onGlobal (lines it.pc).2 with | some (st', w, m) => (st == st') && Nat.beq (w * m) n && Nat.beq it.args.length (bif st then m + 1 else 1) | none => false)
    | _ => true) = true := by decide +kernel

theorem Glo.count_of {u : Who} {g : Glo} (h : g.buf u ≠ .counters) : isCount g.term = false := by
  cases g <;> first | rfl | exact (h rfl).elim | skip
  all_goals (unfold Glo.term; dsimp only; split <;> rfl)
theorem Glo.whole {t : Tag} (h : t.ok = true) {wr : Bool} {n : Nat} {g : Glo} (hg : (wr, n, g) ∈ t.heap) (u : Who) (a : Spot) : 0 < n ∧ (g.buf u).align % n = 0 ∧ g.off u a % n = 0 := by
  have := List.all_eq_true.1 (List.all_eq_true.1 sizes_all t (Tag.mem_all t h)) _ hg
  rw [Bool.and_eq_true, Nat.beq_eq] at this
  obtain ⟨hn, he⟩ := this
  dsimp only at hn he
  subst hn
  cases g <;> simp only [Glo.even, Bool.and_eq_true, Nat.beq_eq] at he <;> simp only [Glo.size, Glo.off, Glo.buf] <;> refine ⟨by norm_num, ?_, ?_⟩ <;> first | rfl | omega | skip
  all_goals (try split_ifs) <;> first | rfl | omega

section
variable {S : Launches} {X : Run S} {W : Ways X} {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {st wr : Bool} {n : Nat} {g : Glo}

/-- **The record of a line on a buffer.** -/
theorem Ways.global (hx : W.tag u j = some x) (hit : it ∈ x.1.log.items) (hp : it.place = some (.gl st n g.term)) (hi : W.base u j + it.o < (X.all u).length) (hh : X.Here u (W.base u j + it.o)) (hg : (st, n, g) ∈ x.1.heap) (hc : g.buf (W.who u) ≠ .counters) :
    ∃ (w : Nat) (r : Rec), 0 < w ∧ (X.all u)[W.base u j + it.o]? = some r ∧ bif st then
      ∃ ts, it.args = g.term :: ts ∧ n = w * ts.length ∧ r = ⟨[(ts.map (Term.eval (W.val u j))).zipIdx.map fun (y, i) => .acc ⟨glw ⟨S, u.1⟩ (g.buf (W.who u)) (g.off (W.who u) x.2 + i * w) w, .write .weak (y % 2 ^ (8 * w))⟩], []⟩
    else ∃ (ds : List Nat) (v : Nat → Val) (p : Nat → Nat), n = w * ds.length ∧ (lines it.pc).2.dsts = ds ∧ r = ⟨[(List.range ds.length).map fun i => .acc ⟨glw ⟨S, u.1⟩ (g.buf (W.who u)) (g.off (W.who u) x.2 + i * w) w, .read .weak .ret (v i)⟩], []⟩ ∧
      ∀ i d, ds[i]? = some d → (W.st u (W.base u j + it.o + 1)).regs d = some ((v i).loaded w (p i)) := by
  have f := W.fits u
  have H := X.setup u.1
  have hr := List.getElem?_eq_getElem hi
  generalize (X.all u)[W.base u j + it.o] = r at hr
  have ht := List.all_eq_true.1 (List.all_eq_true.1 lines_all x.1 (Tag.mem_all _ (W.tag_ok u hx))) it hit
  rw [hp] at ht
  dsimp only at ht
  rw [Glo.count_of hc, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at ht
  obtain ⟨⟨ho, ha⟩, ht⟩ := ht
  have A := ((W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le hh)).item it hit le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) (Option.isNone_iff_eq_none.1 ho)
  obtain ⟨hf, hb⟩ := heap_range f (show (W.who u).At _ (x.1, x.2) from Who.at_of f.w hx) hg
  rw [W.rows_eq] at hb
  obtain ⟨h1, h2, h3⟩ := Glo.whole (W.tag_ok u hx) hg (W.who u) x.2
  have hm : ((g.buf (W.who u)).addr (Job.ℓ ⟨S, u.1⟩) + g.off (W.who u) x.2) % n = 0 := H.multiple h2 h3
  obtain ⟨ts, hts⟩ : ∃ ts, it.args = g.term :: ts := by
    have ha := of_decide_eq_true ha
    cases h : it.args with
    | nil => rw [h] at ha; cases ha
    | cons t ts => rw [h] at ha; cases ha; exact ⟨ts, rfl⟩
  rw [hts] at ht ⊢
  rw [hts, List.map_cons, Term.eval_given (fun v hv => W.val_low u hx hv) (Glo.given _), Glo.eval H (W.words u) f hf hb] at A
  generalize (lines it.pc).2 = l at A ht ⊢
  cases hl : onGlobal l with
  | none => rw [hl] at ht; cases ht
  | some y =>
  rw [hl] at ht
  obtain ⟨st', w, m⟩ := y
  dsimp only at ht
  unfold onGlobal at hl
  split at hl
  · rename_i ds _
    cases hn : decide ds.Nodup <;> rw [hn] at hl <;> simp only [Bool.cond_true, Bool.cond_false, reduceCtorEq] at hl
    · have hn := of_decide_eq_true hn
      cases hl
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at ht
      obtain ⟨⟨rfl, rfl⟩, h5⟩ := ht
      obtain rfl : ts = [] := by simpa using h5
      obtain ⟨v, p, e1, e2⟩ := A.ld_global H hn hb h1 hm
      exact ⟨_, r, Nat.pos_of_mul_pos_right h1, hr, _, v, p, rfl, rfl, e1, e2⟩
  · rename_i xs
    cases hl
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at ht
    obtain ⟨⟨rfl, rfl⟩, h5⟩ := ht
    have h5 : ts.length = xs.length := by simpa using h5
    exact ⟨_, r, Nat.pos_of_mul_pos_right h1, hr, ts, rfl, by rw [h5], A.st_global H hb h1 hm⟩
  · cases hl

/-- **The record of a line on a buffer.** -/
theorem Ways.Use.global (U : W.Use e u j x it (.gl st n g.term) wr) (hg : (st, n, g) ∈ x.1.heap) (hc : g.buf (W.who u) ≠ .counters) :
    ∃ (w : Nat) (r : Rec), 0 < w ∧ (X.all u)[W.base u j + it.o]? = some r ∧ bif st then
      ∃ ts, it.args = g.term :: ts ∧ n = w * ts.length ∧ r = ⟨[(ts.map (Term.eval (W.val u j))).zipIdx.map fun (y, i) => .acc ⟨glw ⟨S, u.1⟩ (g.buf (W.who u)) (g.off (W.who u) x.2 + i * w) w, .write .weak (y % 2 ^ (8 * w))⟩], []⟩
    else ∃ (ds : List Nat) (v : Nat → Val) (p : Nat → Nat), n = w * ds.length ∧ (lines it.pc).2.dsts = ds ∧ r = ⟨[(List.range ds.length).map fun i => .acc ⟨glw ⟨S, u.1⟩ (g.buf (W.who u)) (g.off (W.who u) x.2 + i * w) w, .read .weak .ret (v i)⟩], []⟩ ∧
      ∀ i d, ds[i]? = some d → (W.st u (W.base u j + it.o + 1)).regs d = some ((v i).loaded w (p i)) := by
  obtain ⟨i0, k0, z0, h0⟩ := U.step.step
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h0
  exact W.global U.tag U.item U.place (List.getElem?_eq_some_iff.1 hr).1 (Run.here h0) hg hc

/-- One of the accesses that a line makes: the `i`-th word of its bytes, by the thread itself. -/
theorem Ways.Use.word (U : W.Use e u j x it (.gl st n g.term) wr) (hg : (st, n, g) ∈ x.1.heap) (hc : g.buf (W.who u) ≠ .counters) :
    ∃ (w i V : Nat) (v : Val), i * w + w ≤ n ∧ X.H.ev e = .own u (u, W.base u j + it.o) 0 (.acc ⟨glw ⟨S, u.1⟩ (g.buf (W.who u)) (g.off (W.who u) x.2 + i * w) w, bif st then .write .weak V else .read .weak .ret v⟩) := by
  obtain ⟨w, r, h0, hr, h⟩ := U.global hg hc
  rcases U.step with ⟨k, z, h1⟩ | ⟨i0, b, z, h1, h2⟩
  · obtain ⟨r', m, hr', hz⟩ := Run.own_pos h1
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    cases st with
    | true =>
      obtain ⟨ts, -, hn, rfl⟩ := h
      rcases k with _ | k <;> [skip; simp at hz]
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hz
      obtain ⟨⟨y, i⟩, h3, rfl⟩ := hz
      have h4 := (List.getElem?_eq_some_iff.1 h3).1
      rw [List.getElem?_zipIdx] at h3
      simp at h3 h4
      obtain ⟨-, -, -, h5⟩ := h3
      refine ⟨w, i, _, .num 0, ?_, h1⟩
      rw [hn, ← Nat.succ_mul, Nat.mul_comm w]
      exact Nat.mul_le_mul_right _ (by omega)
    | false =>
      obtain ⟨ds, v, p, hn, -, rfl, -⟩ := h
      rcases k with _ | k <;> [skip; simp at hz]
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hz
      obtain ⟨i, h3, rfl⟩ := hz
      have h4 := (List.getElem?_eq_some_iff.1 h3).1
      simp only [List.length_range] at h4
      rw [List.getElem?_range h4] at h3; cases h3
      refine ⟨w, _, 0, _, ?_, h1⟩
      rw [hn, ← Nat.succ_mul, Nat.mul_comm w]
      exact Nat.mul_le_mul_right _ (by omega)
  · exfalso
    obtain ⟨u', i', m, j', r', b0, z', name, h3, h4, h5, -⟩ := Run.unit_pos h1
    rw [h2] at h5
    injection h5 with h5 h6
    subst h5; cases h6
    obtain rfl := Option.some.inj (hr.symm.trans h3)
    cases st with
    | true => obtain ⟨ts, -, -, rfl⟩ := h; simp at h4
    | false => obtain ⟨ds, v, p, -, -, rfl, -⟩ := h; simp at h4

/-- **A step stores a byte once.** -/
theorem Ways.Use.once {e' : X.E} (U : W.Use e u j x it (.gl true n g.term) wr) (hg : (true, n, g) ∈ x.1.heap) (hc : g.buf (W.who u) ≠ .counters) (h' : X.From e' u (W.base u j + it.o)) {l : (sid S).Loc} (hl : X.H.In e l) (hl' : X.H.In e' l) : e = e' := by
  obtain ⟨w, r, h0, hr, ts, -, -, rfl⟩ := U.global hg hc
  classical
  have U' : W.Use e' u j x it (.gl true n g.term) (decide (X.H.Writes e')) := ⟨U.tag, U.who, U.item, U.place, h', decide_eq_true_iff⟩
  obtain ⟨_, _, _, _, _, h1⟩ := U.word hg hc
  obtain ⟨_, _, _, _, _, h1'⟩ := U'.word hg hc
  obtain ⟨name, hinj, hn⟩ := X.named
  obtain ⟨i1, m, h3, h5, h4⟩ := Prog.own_name hn h1
  obtain ⟨i2, m', h3', h5', h4'⟩ := Prog.own_name hn h1'
  cases h3; cases h3'
  have key : ∀ {e : X.E} {m : Nat} {fp : List Loc} {op}, X.H.ev e = .own u (u, W.base u j + it.o) 0 (.acc ⟨fp, op⟩) → ownAt X.all u (W.base u j + it.o) 0 m = some (.acc ⟨fp, op⟩) → X.H.In e l → ∃ o, l = hp ⟨S, u.1⟩ (g.buf (W.who u)) o ∧ (o - g.off (W.who u) x.2) / w = m ∧ g.off (W.who u) x.2 ≤ o := by
    intro e m fp op he hm hl
    unfold ownAt at hm
    rw [hr] at hm
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hm
    obtain ⟨⟨y, i⟩, h6, h7⟩ := hm
    rw [List.getElem?_zipIdx] at h6
    simp at h6
    obtain ⟨_, -, -, rfl⟩ := h6
    cases h7
    rw [Exec.In, Exec.fp_own he] at hl
    obtain ⟨l0, h8, rfl⟩ := List.mem_map.1 hl
    obtain ⟨q, h9, rfl⟩ := List.mem_map.1 h8
    have h9 := List.mem_range.1 h9
    refine ⟨_, byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem, ?_, by omega⟩
    rw [show g.off (W.who u) x.2 + m * w + q - g.off (W.who u) x.2 = q + m * w by omega, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt h9, Nat.zero_add]
  obtain ⟨o, e1, e2, -⟩ := key h1 h4 hl
  obtain ⟨o', e1', e2', -⟩ := key h1' h4' hl'
  obtain ⟨-, rfl, -⟩ := hp_inj.1 (e1.symm.trans e1')
  exact hinj (h5.trans (by rw [← e2, e2']; exact h5'.symm))
end
end Lachesis.MegaMhc
