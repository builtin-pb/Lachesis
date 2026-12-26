import Kernels.MegaMoeEightGpus.FarewellReads
import Kernels.MegaMoeEightGpus.Told10
import Kernels.MegaMoeEightGpus.Farewell

/-! # What one kernel shows of itself for the ranks' words

The clauses of `Run.Lone` (`RanksIs.lean`), each for one kernel looked at by itself. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem once1072 : ∀ q < tlen, potOk (tab [(0, 1073, 0), (6487, 6492, 0)]) [(1072, 1)] q = true := tab_ok (by decide +kernel)
theorem once3273 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3274, 0)]) [(3273, 1)] q = true := tab_ok (by decide +kernel)
theorem once5799 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5800, 0), (6492, 6502, 0)]) [(5799, 1)] q = true := tab_ok (by decide +kernel)

/-- A region that a thread leaves by one line alone, from its record `a` on. -/
theorem Way.must_pass {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (_ : Way e rs z st ρ) {S : List (Nat × Nat)} {K a : Nat} : ∀ {i : Nat}, a ≤ i → within S (st a).pc = true → (∀ m, a ≤ m → m < i → within S (st m).pc = true → (st m).pc ≠ K → within S (st (m + 1)).pc = true) → within S (st i).pc = false →
    ∃ j, a ≤ j ∧ j < i ∧ (st j).pc = K := by
  intro i hai h0 step hout
  by_contra hno
  push Not at hno
  have key : ∀ m, a ≤ m → m ≤ i → within S (st m).pc = true := by
    intro m
    induction m with
    | zero => intro h _; obtain rfl : a = 0 := by omega
              exact h0
    | succ m ih =>
      intro h1 h2
      by_cases h3 : a = m + 1
      · rw [← h3]; exact h0
      · exact step m (by omega) (by omega) (ih (by omega) (by omega)) (hno m (by omega) (by omega))
  rw [key i hai le_rfl] at hout; cases hout

namespace World
/-- A line that is behind no visit of itself is visited once. -/
theorem once_at {l : List (Nat × Nat × Int)} {K : Nat} (ok : ∀ q < tlen, potOk (tab l) [(K, 1)] q = true) (hK : tab l K = some 0) (hl : K < tlen) {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h : W.pc t i = K) (h' : W.pc t j = K) : i = j := by
  have key : ∀ {m}, m < (W.runs t).length → W.pc t m = K → cnt (W.st t) K m = 0 := fun {m} hm h => by
    have := (W.way t).pot ok hm.le (a := 0) (by rw [show (W.st t m).pc = _ from h]; exact hl) (by rw [show (W.st t m).pc = _ from h]; exact hK)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  exact (W.way t).visit_eq h h' ((key hi h).trans (key hj h').symm)

theorem word_inj {q o q' o' n n' : Nat} (h : wordAt q o n = wordAt q' o' n') (hn : 0 < n) (hn' : 0 < n') : q = q' ∧ o = o' := by
  have h1 := congrArg (·[0]?) h
  simp only [wordAt, List.getElem?_map, List.getElem?_range hn, List.getElem?_range hn', Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h1
  injection h1 with a b; exact ⟨a, by omega⟩

/-- An access by its record, where that has one event. -/
theorem sole_rec {a : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) {y : Ev Loc} (hr : (W.runs t)[i]'(in_run h) = ⟨[[y]], []⟩) : W.H.ev a = .own t (t, i) 0 y := by
  obtain ⟨rfl, h1⟩ := sole_ev h (in_run h) hr
  rw [h, h1]
theorem there1 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {y : Ev Loc} (hr : (W.runs t)[i] = ⟨[[y]], []⟩) : ∃ a, W.H.ev a = .own t (t, i) 0 y :=
  hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [hr]; rfl) : ownAt W.X.all t i 0 0 = some y)

theorem adds_of {a : W.E} {t : Thread k} {r : k.Th × Nat} {j q o w n : Nat} {s : Rd × Wr} {sc : Scope} {v : Val} (hq : q < 8) (h : W.H.ev a = .own t r j (.acc ⟨bytesOf k q o w, .rmw (.strong s sc) (.atom (.alu (.add (8 * w))) [n] w) none v⟩)) : W.H.Adds sc (wordAt q o w) n a := by
  unfold Exec.Adds; rw [word_length]
  exact ⟨_, _, _, _, _, _, _, h, .inl rfl, fp_word hq h⟩
/-- The line at which the launch writes a word at the head of a buffer. -/
theorem head_line {a : W.E} {t : Thread k} {i j q o : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hw : W.H.Writes a) (hq : q < 8) (hl : W.H.In a (none, .heap q o)) (ho : o < 37632) : (∃ x ∈ headT, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2) ∧ gwr (line (W.pc t i)).2 = true := by
  refine ⟨?_, ?_⟩
  obtain ⟨t', i', j', b', h1, y, -, v, j2, -, -, -, x, h2, h3⟩ := write_head ⟨t, by simp [Exec.thOf, h]⟩ hw hq hl ho
  rw [h] at h1
  obtain ⟨g1, g2, -⟩ := Event.own.inj h1
  obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj g1).2
  obtain rfl : i = i' := congrArg Prod.snd g2
  · exact ⟨x, h2, h3⟩
  rcases lands ⟨t, by simp [Exec.thOf, h]⟩ (.inr hw) hl with ⟨t', i', j', a', L⟩ | ⟨t', i', ⟨-, -, ⟨i0, _, _, h1, -⟩, -⟩⟩
  · have h1 := L.ev
    rw [h] at h1
    obtain ⟨g1, g2, -⟩ := Event.own.inj h1
    obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj g1).2
    obtain rfl : i = i' := congrArg Prod.snd g2
    exact L.writes hw
  · rw [h] at h1; cases h1
theorem adds_at {a : W.E} {q o w n : Nat} {sc : Scope} (hq : q < 8) (hw : 0 < w) (ho : o < 37632) (ha : W.X.Act k.j W.me a) (h : W.H.Adds sc (wordAt q o w) n a) : ∃ (t : Thread k) (i j : Nat) (s : Rd × Wr) (u : Option (Use .thread)) (v : Val) (fp : List Loc),
    W.H.ev a = .own t (t, i) j (.acc ⟨fp, .rmw (.strong s sc) (.atom (.alu (.add (8 * w))) [n] w) u v⟩) ∧ W.H.fp a = wordAt q o w ∧ gwr (line (W.pc t i)).2 = true ∧ ∃ x ∈ headT, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2 := by
  obtain ⟨t, i, j, b, h4, -⟩ := of_act ha
  obtain ⟨t', r, j', fp, s, u, v, h6, h7, h8⟩ := h
  rw [word_length, h4] at h6
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h6
  cases h9
  have hl : W.H.In a (none, .heap q o) := by unfold Exec.In; rw [h8]; exact mem_word.2 ⟨0, hw, by rw [Nat.add_zero]⟩
  obtain ⟨g1, g2⟩ := head_line h4 (by simp [Exec.Writes, Exec.acc?, h4, Op.writes]) hq hl ho
  exact ⟨t, i, j, s, u, v, fp, h4, h8, g2, g1⟩

/-! ## Who does what -/

section
variable (U : W.X.Each Uses) (B : Begins W)
include U B
/-- **Line 1072 signals** to the rank of the lane's number. -/
theorem leave_at {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {a : W.E} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 1072) : ∃ h8 : t.2.val < 8, W.X.ranks.leave k.j W.me ⟨t.2.val, h8⟩ a := by
  obtain ⟨-, h8, u, hr⟩ := at1072 U B (in_run h) (past_of h) hpc
  have h1 := sole_rec h hr
  exact ⟨h8, act_of h1 (by simp [Exec.tcgen05, h1]), adds_of h8 h1, by simp [Exec.rel, Exec.acc?, h1, Op.rel, Op.mapR]⟩
theorem leave_is {d : Fin 8} {a : W.E} (h : W.X.ranks.leave k.j W.me d a) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev a = .own t (t, i) j (.acc b) ∧ W.pc t i = 1072 ∧ t.1.val = 0 ∧ t.2.val = d := by
  obtain ⟨h1, h2, -⟩ := h
  have hs : At.signal (C.turn k.j) = 20 + 4 * ((C.before + k.j) % 2) := rfl
  obtain ⟨t, i, j, s, u, v, fp, h4, h8, gw, x, hx, e1, e2, e3⟩ := adds_at (W := W) d.isLt (by decide) (by rw [hs]; omega) h1 h2
  have hpc : W.pc t i = 1072 := by
    have key : ∀ x ∈ headT, 20 ≤ x.2.1 → x.2.1 < 28 → x.1 = 1072 ∨ x.1 = 1082 := by decide
    have key' : ∀ x ∈ headT, x.2.1 < 20 → x.2.2 ≤ 20 := by decide
    have := key' x hx
    rw [← e1]
    refine (key x hx (by omega) (by omega)).resolve_right fun h => ?_
    rw [← e1, h] at gw; exact absurd gw (by decide +kernel)
  obtain ⟨g1, g2, u', hr⟩ := at1072 U B (in_run h4) (past_of h4) hpc
  have h10 := sole_rec h4 hr
  exact ⟨t, i, j, _, h4, hpc, g1, (word_inj ((fp_word g2 h10).symm.trans h8) (by decide) (by decide)).1⟩
theorem left {d : Fin 8} {a a' : W.E} (h : W.X.ranks.leave k.j W.me d a) (h' : W.X.ranks.leave k.j W.me d a') : a = a' := by
  obtain ⟨t, i, j, b, h1, h2, h3, h4⟩ := leave_is U B h
  obtain ⟨t', i', j', b', g1, g2, g3, g4⟩ := leave_is U B h'
  obtain rfl : t = t' := Prod.ext (Fin.ext (h3.trans g3.symm)) (Fin.ext (h4.trans g4.symm))
  obtain rfl := once_at once1072 (by rfl) (by decide) (in_run h1) (in_run g1) h2 g2
  obtain ⟨-, -, u, hr⟩ := at1072 U B (in_run h1) (past_of h1) h2
  exact own_one (List.getElem?_eq_getElem (in_run h1)) (by rw [hr]; rfl) (sole_rec h1 hr) (sole_rec g1 hr)
end

/-- **Line 3273 owes** the rank of the lane's number, -/
theorem owes_at {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {a : W.E} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 3273) : ∃ h8 : ln t < 8, W.X.ranks.owes k.j W.me ⟨ln t, h8⟩ a := by
  obtain ⟨-, -, h8, u, hr⟩ := at3273 (in_run h) (past_of h) hpc
  have h1 := sole_rec h hr
  exact ⟨h8, act_of h1 (by simp [Exec.tcgen05, h1]), adds_of W.set.gpu h1, by simp [Exec.rel, Exec.acc?, h1, Op.rel, Op.mapR]⟩
/-- **and line 5799 tells it** that the rank's products are there. -/
theorem done_at {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {a : W.E} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 5799) : ∃ h8 : ln t < 8, W.X.ranks.done k.j W.me ⟨ln t, h8⟩ a := by
  obtain ⟨-, -, h8, u, hr⟩ := at5799 (in_run h) (past_of h) hpc
  have h1 := sole_rec h hr
  exact ⟨h8, act_of h1 (by simp [Exec.tcgen05, h1]), adds_of h8 h1, by simp [Exec.rel, Exec.acc?, h1, Op.rel, Op.mapR]⟩
/-- Who adds to a word for the results. -/
theorem back_is {q s n : Nat} {a : W.E} (hq : q < 8) (hs : s < 8) (h1 : W.X.Act k.j W.me a) (h2 : W.H.Adds .sys (wordAt q (At.back s) 8) n a) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev a = .own t (t, i) j (.acc b) ∧ t.1.val = 0 ∧ wp t = 8 ∧
    (W.pc t i = 3273 ∧ n = 2 ^ 64 - 1 ∧ ln t = s ∧ q = k.r ∨ W.pc t i = 5799 ∧ n = 1 ∧ ln t = q ∧ s = k.r) := by
  have hb : At.back s = 128 + 8 * s := rfl
  obtain ⟨t, i, j, s', u, v, fp, h4, h8, gw, x, hx, e1, e2, e3⟩ := adds_at (W := W) hq (by decide) (by rw [hb]; omega) h1 h2
  have key : ∀ x ∈ headT, x.2.1 < 192 → 128 < x.2.2 → x.1 = 3273 ∨ x.1 = 5799 ∨ x.1 = 5857 := by decide
  rcases key x hx (by omega) (by omega) with h | h | h <;> rw [e1] at h
  · obtain ⟨g1, g2, g3, u', hr⟩ := at3273 (in_run h4) (past_of h4) h
    obtain ⟨-, h9⟩ := sole_ev h4 (in_run h4) hr
    have h10 := word_inj ((fp_word W.set.gpu (sole_rec h4 hr)).symm.trans h8) (by decide) (by decide)
    simp only [Ev.acc.injEq, Access.mk.injEq] at h9
    obtain ⟨-, h9⟩ := h9
    injection h9 with _ _ h9
    injection h9 with _ h9
    exact ⟨t, i, j, _, h4, g1, g2, .inl ⟨h, (List.cons.inj h9).1, by unfold At.back at h10; omega, h10.1.symm⟩⟩
  · obtain ⟨g1, g2, g3, u', hr⟩ := at5799 (in_run h4) (past_of h4) h
    obtain ⟨-, h9⟩ := sole_ev h4 (in_run h4) hr
    have h10 := word_inj ((fp_word g3 (sole_rec h4 hr)).symm.trans h8) (by decide) (by decide)
    simp only [Ev.acc.injEq, Access.mk.injEq] at h9
    obtain ⟨-, h9⟩ := h9
    injection h9 with _ _ h9
    injection h9 with _ h9
    exact ⟨t, i, j, _, h4, g1, g2, .inr ⟨h, (List.cons.inj h9).1, h10.1, by unfold At.back at h10; omega⟩⟩
  · rw [h] at gw; exact absurd gw (by decide +kernel)
theorem owed {s : Fin 8} {a a' : W.E} (h : W.X.ranks.owes k.j W.me s a) (h' : W.X.ranks.owes k.j W.me s a') : a = a' := by
  obtain ⟨t, i, j, b, h1, h2, h3, h4 | h4⟩ := back_is W.set.gpu s.isLt h.1 h.2.1
  swap
  · exact absurd h4.2.1 (by decide)
  obtain ⟨t', i', j', b', g1, g2, g3, g4 | g4⟩ := back_is W.set.gpu s.isLt h'.1 h'.2.1
  swap
  · exact absurd g4.2.1 (by decide)
  obtain rfl : t = t' := thr_ext (h2.trans g2.symm) (h3.trans g3.symm) (h4.2.2.1.trans g4.2.2.1.symm)
  obtain rfl := once_at once3273 (by rfl) (by decide) (in_run h1) (in_run g1) h4.1 g4.1
  obtain ⟨-, -, -, u, hr⟩ := at3273 (in_run h1) (past_of h1) h4.1
  exact own_one (List.getElem?_eq_getElem (in_run h1)) (by rw [hr]; rfl) (sole_rec h1 hr) (sole_rec g1 hr)
theorem did {d : Fin 8} {a a' : W.E} (h : W.X.ranks.done k.j W.me d a) (h' : W.X.ranks.done k.j W.me d a') : a = a' := by
  obtain ⟨t, i, j, b, h1, h2, h3, h4 | h4⟩ := back_is d.isLt W.set.gpu h.1 h.2.1
  · exact absurd h4.2.1 (by decide)
  obtain ⟨t', i', j', b', g1, g2, g3, g4 | g4⟩ := back_is d.isLt W.set.gpu h'.1 h'.2.1
  · exact absurd g4.2.1 (by decide)
  obtain rfl : t = t' := thr_ext (h2.trans g2.symm) (h3.trans g3.symm) (h4.2.2.1.trans g4.2.2.1.symm)
  obtain rfl := once_at once5799 (by rfl) (by decide) (in_run h1) (in_run g1) h4.1 g4.1
  obtain ⟨-, -, -, u, hr⟩ := at5799 (in_run h1) (past_of h1) h4.1
  exact own_one (List.getElem?_eq_getElem (in_run h1)) (by rw [hr]; rfl) (sole_rec h1 hr) (sole_rec g1 hr)

/-- What a thread records at a line that updates. -/
theorem red_op {a : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) {sm : Strength (Rd × Wr)} {sp : Win} {n m : Nat} {o : AtomOp} {x : Src Nat} {xs : List (Src Nat)} (hl : line (W.pc t i) = (none, .red sm sp n m o x xs)) : ∃ s u r v, b.op = .rmw s u r v := by
  have hr := List.getElem?_eq_getElem (in_run h)
  have hv := valid_of_ev h (by simp) hr
  obtain ⟨_, q, _, e1, h2, h3⟩ := own_pos h
  cases e1
  rw [hr] at h2; cases h2
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨told, pick, hv⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨_, -, ls, -, ys, -, _, -, hv, -⟩ := hv
  rw [← hv] at h4
  have h4 := List.mem_singleton.1 (List.mem_of_getElem? h4)
  subst h4
  obtain ⟨_, -, h6⟩ := List.mem_map.1 (List.mem_of_getElem? h5)
  injection h6 with h6; subst h6
  exact ⟨_, _, _, _, rfl⟩
theorem sums_red : ∀ p ∈ [362, 399, 436], ∃ sm sp n m o x xs, line p = (none, .red sm sp n m o x xs) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- **Line 858 clears** an expert's sum. -/
theorem clear_at {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {a : W.E} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 858) : ∃ h8 : t.1.val - 1 < 48, W.X.ranks.clear k.j W.me ⟨t.1.val - 1, h8⟩ a := by
  obtain ⟨h1, -, hr⟩ := at858 (in_run h) (past_of h) hpc
  have h2 := sole_rec h hr
  exact ⟨by omega, act_of h2 (by simp [Exec.tcgen05, h2]), _, _, _, _, h2, fp_word W.set.gpu h2⟩
theorem clear_is {e : Fin 48} {a : W.E} (h : W.X.ranks.clear k.j W.me e a) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev a = .own t (t, i) j (.acc b) ∧ W.pc t i = 858 ∧ t.1.val = e + 1 ∧ wp t = 0 := by
  obtain ⟨h1, t', r, j', fp, h6, h8⟩ := h
  obtain ⟨t, i, j, b, h4, -⟩ := of_act h1
  have hs : At.sum e = 33536 + 8 * e := rfl
  have he := e.isLt
  rw [show W.X.H.ev a = _ from h4] at h6
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h6
  cases h9
  have hl : W.H.In a (none, .heap k.r (At.sum e)) := by unfold Exec.In; rw [show W.H.fp a = _ from h8]; exact mem_word.2 ⟨0, by decide, by rw [Nat.add_zero]; rfl⟩
  obtain ⟨⟨x, hx, e1, e2, e3⟩, gw⟩ := head_line h4 (by simp [Exec.Writes, Exec.acc?, h4, Op.writes]) W.set.gpu hl (by omega)
  have key : ∀ x ∈ headT, 33536 < x.2.2 → x.2.1 < 33920 → x.1 = 858 ∨ x.1 ∈ [362, 399, 436, 491, 512, 2721, 2743, 5857] := by decide
  have hpc : W.pc t i = 858 := by
    refine (key x hx (by omega) (by omega)).elim (e1 ▸ ·) fun h => ?_
    rw [e1] at h
    exfalso
    have key : ∀ p ∈ [362, 399, 436, 491, 512, 2721, 2743, 5857], p ∈ [362, 399, 436] ∨ gwr (line p).2 = false := by decide +kernel
    rcases key _ h with h | h
    · obtain ⟨_, _, _, _, _, _, _, h⟩ := sums_red _ h
      obtain ⟨_, _, _, _, h⟩ := red_op h4 h
      cases h
    · rw [h] at gw; cases gw
  obtain ⟨g1, g2, hr⟩ := at858 (in_run h4) (past_of h4) hpc
  have h10 := (word_inj ((fp_word W.set.gpu (sole_rec h4 hr)).symm.trans h8) (by decide) (by decide)).2
  exact ⟨t, i, j, _, h4, hpc, by unfold At.sum at h10; omega, g2⟩
end World
end Lachesis.MegaMoeEightGpus
