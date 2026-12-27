import Kernels.GatedDelta.TruthBar
import Kernels.GatedDelta.TruthLeader

/-! # The first barrier of both groups

It is met at four lines, by warps 0 to 8 and 10, and by each thread once. So a wait that is answered there has heard all 320. -/

namespace Lachesis.GatedDelta
open Front Flow Warp Exec

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

abbrev arrival (c : Nat) (x : Bar) (v : Val) : Ev Loc := .acc ⟨[.bar c x.id], .rmw (.strong (.relaxed, .release) .cta) (.bar (x.count, none) 0 x.size 1) none v⟩
abbrev waiting (c : Nat) (x : Bar) (v v' : Val) : Ev Loc := .acc ⟨[.bar c x.id], .read (.strong .acquire .cta) (.wait (.past v.phase)) v'⟩

namespace History
variable {H : History k d} {t u : Thread k} {n i j : Nat} {r s : Rec}

/-- **Who touches a barrier's word.** -/
theorem on_bar {e : H.E} {c : Nat} {z : Fin 16} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.bar c z)) :
    ∃ (t : Thread k) (i : Nat) (x : Bar) (v v' : Val), i < (H.runs t).length ∧ H.Past t i ∧ ((H.st t i).pc, x) ∈ barLines ∧ t.1.val = c ∧ x.id = z ∧
      ownAt H.runs t i 2 0 = some (arrival c x v) ∧ (H.X.ev e = .own t (t, i) 2 (arrival c x v) ∨ H.X.ev e = .own t (t, i) 3 (waiting c x v v')) := by
  obtain ⟨name, inj, cov, hn, hrest⟩ := id H.graph
  have who : ∀ {t : Thread k} {i : Nat} {r : Rec}, (H.runs t)[i]? = some r → ¬Free r → ∃ x : Bar, ((H.st t i).pc, x) ∈ barLines ∧ ∃ w : Told, r = Tree.meetRecord t (H.st t i).meets (H.st t i).pc x.id.val false (ArgOk x.id.val w.ins)
      (barEvs (.bar t.1 x.id) (x.count, none) 0 x.size 1 true (w.own 2) (w.own 3)) true w := by
    intro t i r hr hf
    have hb : isBar (line (H.st t i).pc).2 = true := by
      by_contra h; exact hf (free_rec hr (by simpa using h))
    have h := List.all_eq_true.1 bar_lines0 _ (List.mem_range.2 ((H.st_tape t).lt H.setup hr))
    rw [hb, Bool.not_true, Bool.false_or, List.any_eq_true] at h
    obtain ⟨⟨p, x⟩, hm, hp⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true hp
    exact ⟨x, hm, cta_form hr (bar_lines1 _ hm)⟩
  unfold Exec.In Exec.fp at hl
  cases he : H.X.ev e with
  | init l' v => exact (hi ⟨l', v, he⟩).elim
  | own t q m y =>
    rw [he] at hl
    obtain ⟨i, j, rfl, -, hx⟩ := Prog.own_name hn he
    obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨st, hst, hj⟩ := bind_getElem_mem hx
    have hl : Loc.bar c z ∈ y.fp := by simpa using hl
    by_cases hf : Free r
    · exfalso
      cases y with
      | acc b => exact hf.1 st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj) c z hl
      | meet l o ins =>
        have := (H.offer hr ⟨m, j, hx⟩).1
        simp only [Ev.fp, List.mem_singleton] at hl
        rw [← hl] at this; cases this
      | _ => cases hl
    obtain ⟨x, hm, w, hrec⟩ := who hr hf
    have hi := (List.getElem?_eq_some_iff.1 hr).1
    refine ⟨t, i, x, w.own 2, w.own 3, hi, H.past_of he, hm, ?_⟩
    rw [hrec] at hx
    unfold Tree.meetRecord at hx hrec
    split at hx
    · rename_i hok
      rw [ite_eq_left hok] at hrec
      have h2 : ∀ c, t.1.val = c → ownAt H.runs t i 2 0 = some (arrival c x (w.own 2)) := by rintro _ rfl; rw [own_at hr, hrec]; rfl
      rcases m with _ | _ | _ | _ | m
      · rcases j with _ | _ | j <;> simp [Tree.met] at hx <;> subst hx <;> simp [Ev.fp] at hl
      · rcases j with _ | j <;> simp [Tree.met] at hx
        subst hx; simp [Ev.fp] at hl
      · rcases j with _ | j <;> simp [Tree.met, barEvs] at hx
        subst hx; simp only [Ev.fp, List.mem_singleton, Loc.bar.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨rfl, rfl, h2 _ rfl, .inl rfl⟩
      · rcases j with _ | j <;> simp [Tree.met, barEvs] at hx
        subst hx; simp only [Ev.fp, List.mem_singleton, Loc.bar.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨rfl, rfl, h2 _ rfl, .inr rfl⟩
      · simp [Tree.met, barEvs] at hx
    · rcases m with _ | _ | m <;> rcases j with _ | j <;> simp at hx <;> subst hx <;> simp [Ev.fp] at hl
  | unit s b =>
    exfalso
    rw [he] at hl
    obtain ⟨t, i, u, j, r, b', hne, hr, hb, hs, hc⟩ := Prog.unit_name hn he
    have hfp : b.fp = b'.fp := congrArg Access.fp hc
    have hl : Loc.bar c z ∈ b'.fp := by rw [← hfp]; simpa using hl
    obtain ⟨us, hus, hj⟩ := bind_getElem_mem hb
    by_cases hf : Free r
    · exact hf.2 us (List.mem_of_getElem? hus) b' (List.mem_of_getElem? hj) c z hl
    · obtain ⟨x, hm, w, hrec⟩ := who hr hf
      rw [hrec] at hus
      unfold Tree.meetRecord at hus
      split at hus <;> simp at hus

/-! ## The warps -/

/-- A stretch that is entered at one branch: the way of its guard. -/
theorem entered {K : Regs} (hn : n ≤ (H.runs t).length) (hK : H.Known t n K) {a b p q : Nat} (hc : closed [(a, b)] [(p, a)] = true) (h0 : Nat.blt 0 a = true) {c v : Nat} {w : Bool} (hl : line p = (some (c, w), .bra q))
    (hv : K.lookup c = some v) (hs : (Nat.blt p Site.length && inS (spanOf c) p) = true) (hi : i ≤ n) (h1 : a ≤ (H.st t i).pc) (h2 : (H.st t i).pc ≤ b) (hlt : (H.st t i).pc < Site.length) :
    a = if (v != 0) == w then q else p + 1 := by
  refine (H.st_tape t).hold H.setup hc [] [] rfl hn (fun _ => a = if (v != 0) == w then q else p + 1) (fun _ h => h) (fun h => by simp [inS] at h; rw [Nat.blt_eq] at h0; omega)
    (fun {i r} hi hr hx => ?_) (fun _ _ h => by cases h) hi hlt (by simp [inS, h1, h2])
  simp only [List.mem_singleton, Prod.mk.injEq] at hx
  have := (branch hr hx.1 hl (hK.get hi.le hx.1 c hv hs)).1
  rw [hx.2] at this; exact this

theorem at_gate (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hp : ((H.st t i).pc, Bar.alloc) ∈ barLines) :
    (wp t < 4 ∧ (H.st t i).pc = 366) ∨ (4 ≤ wp t ∧ wp t < 8 ∧ (H.st t i).pc = 2147) ∨ (wp t = 8 ∧ (H.st t i).pc = 3895) ∨ (wp t = 10 ∧ (H.st t i).pc = 4607) := by
  have K0 := kw hn past
  have w := H.wp_lt t
  have hlen : Site.length = 7598 := by decide
  simp only [barLines, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, and_true, false_or, or_false, List.not_mem_nil] at hp
  have k1 : ∀ x : Fin 12, (AluOp.apply (.setp .gt 32 false) [x.val, 3] = 0 ↔ x.val < 4) := by decide +kernel
  have k2 : ∀ x : Fin 12, (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [x.val, 4294967292], 4] = 0 ↔ 4 ≤ x.val ∧ x.val < 8) := by decide +kernel
  have k3 : ∀ x : Fin 12, (AluOp.apply (.setp .ne 32 false) [x.val, 8] = 0 ↔ x.val = 8) := by decide +kernel
  have k4 : ∀ x : Fin 12, (AluOp.apply (.setp .ne 32 false) [x.val, 10] = 0 ↔ x.val = 10) := by decide +kernel
  rcases hp with hp | hp | hp | hp
  · refine .inl ⟨(k1 ⟨wp t, w⟩).1 (by_contra fun h => ?_), hp⟩
    have := entered hn (K0.alu hn 360 rfl (by decide +kernel) rfl (by decide +kernel)) (a := 364) (b := 366) (p := 363) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) hi (by omega) (by omega) (by omega)
    simp only at h; simp [h] at this
  · refine .inr (.inl ?_)
    refine and_assoc.1 ⟨(k2 ⟨wp t, w⟩).1 (by_contra fun h => ?_), hp⟩
    have := entered hn ((K0.alu hn 2138 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2139 rfl (by decide +kernel) rfl (by decide +kernel)) (a := 2141) (b := 2147) (p := 2140) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) hi (by omega) (by omega) (by omega)
    simp only at h; simp [h] at this
  · refine .inr (.inr (.inl ⟨(k3 ⟨wp t, w⟩).1 (by_contra fun h => ?_), hp⟩))
    have := entered hn (K0.alu hn 3892 rfl (by decide +kernel) rfl (by decide +kernel)) (a := 3894) (b := 3895) (p := 3893) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) hi (by omega) (by omega) (by omega)
    simp only at h; simp [h] at this
  · refine .inr (.inr (.inr ⟨(k4 ⟨wp t, w⟩).1 (by_contra fun h => ?_), hp⟩))
    have := entered hn (K0.alu hn 4604 rfl (by decide +kernel) rfl (by decide +kernel)) (a := 4606) (b := 4607) (p := 4605) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) hi (by omega) (by omega) (by omega)
    simp only at h; simp [h] at this

theorem gates_closed : ∀ p ∈ [366, 2147, 3895, 4607], closed [(0, p)] [] = true ∧ plain (line p).2 = true := by decide +kernel

/-- Once passed, a gate is not met again. -/
theorem gate_once (hi : i < (H.runs t).length) (hj : j < (H.runs t).length) (pi : H.Past t i) (pj : H.Past t j) (gi : ((H.st t i).pc, Bar.alloc) ∈ barLines) (gj : ((H.st t j).pc, Bar.alloc) ∈ barLines) : i = j := by
  have key : ∀ {i j}, i < (H.runs t).length → j < (H.runs t).length → H.Past t i → H.Past t j → ((H.st t i).pc, Bar.alloc) ∈ barLines → ((H.st t j).pc, Bar.alloc) ∈ barLines → ¬i < j := by
    intro i j hi hj pi pj gi gj lt
    have T := H.st_tape t
    have a := at_gate hi.le pi le_rfl gi
    have b := at_gate hj.le pj le_rfl gj
    have hp : (H.st t i).pc = (H.st t j).pc := by omega
    have hm : (H.st t i).pc ∈ [366, 2147, 3895, 4607] := by simp; omega
    obtain ⟨g1, g2⟩ := gates_closed _ hm
    have h := inside g1 (i := i + 1) (j := j) hj.le lt (T.lt H.setup (List.getElem?_eq_getElem hj)) (by simp [inS, hp])
    have hlen : Site.length = 7598 := by decide
    simp only [inS, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
    have := T.on' H.setup (List.getElem?_eq_getElem hi) g2 (by omega)
    omega
  exact le_antisymm (Nat.not_lt.1 (key hj hi pj pi gj gi)) (Nat.not_lt.1 (key hi hj pi pj gi gj))

end History
end Lachesis.GatedDelta
