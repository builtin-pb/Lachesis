import Kernels.MegaMoe.Farewell6
import Kernels.MegaMoe.Farewell8

/-! # What the ten lines do to the buffer's first 28 bytes -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- An access that reads, is plain, and answers to any number. -/
structure Answers (o : Op Empty .thread) : Prop where
  plain : o.obj = false
  all : ∀ n, o.rv? = some (.num n) → o.defined = true
  reads : o.reads = true
  rv : ∀ v, o ≠ .nc v

/-- What a poll records. -/
theorem spin_rec {t : Thread k} {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k d t) ρ s r z) (hv : Valid (env k d t) s r z) {w x y wd : Nat} {a b : Src Nat} {sm : Strength Rd} {cm : Cmp} {sg : Bool} (hl : line s.pc = (none, .spin sm (.sp .global) w x a [(.setp cm wd sg, y, [.reg x, b])] y true)) (hb : (∃ n, b = .imm n) ∨ ∃ q, b = .reg q ∧ q ≠ x ∧ b ∈ (line s.pc).2.srcs) :
    ∃ v l c v0 v1, s.val (env k d t) a = some v ∧ (env k d t).bytes (.sp .global) w w v = some l ∧ r = ⟨[[.acc ⟨l, .read sm (.test c) v0⟩], [.acc ⟨l, .read sm (.wait c) v1⟩]], []⟩ ∧ ∀ n, (c.eval (.num n)).isSome := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, g1, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  refine ⟨v, l, c, _, _, g1, g2, (Prod.mk.inj (Option.some.inj h)).1.symm, fun n => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, s.val (env k d t) b = some m := by
    rcases hb with ⟨n, rfl⟩ | ⟨q, -, -, hb⟩
    · exact ⟨n, rfl⟩
    · rw [hl] at hb
      obtain ⟨tm, -, hm⟩ := N.reads hl b (List.mem_append_right _ hb)
      exact ⟨_, hm⟩
  have hbx : (s.set x n).val (env k d t) b = some m := by
    rcases hb with ⟨_, rfl⟩ | ⟨q, rfl, hq, -⟩
    · exact hm
    · change (if q = x then some n else s.regs q) = _; rw [ite_eq_right hq]; exact hm
  have hx : (s.set x n).val (env k d t) (.reg x) = some n := by change (if x = x then some n else _) = _; rw [ite_eq_left rfl]
  have hu : (AluOp.setp cm wd sg).unspec [n, m] = none := rfl
  have : ∃ s1, iter (env k d t) s x [(.setp cm wd sg, y, [.reg x, b])] n = some s1 ∧ ∃ u, s1.regs y = some u := by
    refine ⟨(s.set x n).set y (AluOp.apply (.setp cm wd sg) [n, m]), ?_, _, by change (if y = y then _ else _) = _; rw [ite_eq_left rfl]⟩
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, hx, hbx, hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  obtain ⟨s1, h1, u, h2⟩ := this
  rw [Cond.loop_iter g3 (by simp) n, h1, Option.bind_some, h2]; rfl

/-- What an update of one word that gives nothing records. -/
theorem red_rec {t : Thread k} {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k d t) ρ s r z) (hv : Valid (env k d t) s r z) {w : Nat} {a : Src Nat} {xs : List (Src Nat)} {sm : Strength (Rd × Wr)} {o : AtomOp} (hl : line s.pc = (none, .red sm (.sp .global) w 1 o a xs)) :
    ∃ l ys v, r = ⟨[[.acc ⟨l, .rmw sm (.atom o ys w) none v⟩]], []⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, g1, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ls, g2, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  have hlen : ls.length = 1 := by
    obtain ⟨_, -, h1⟩ := bind_iff.1 g2
    rw [mapM_length h1, List.length_range]
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hlen
  exact ⟨l, _, _, (Prod.mk.inj (Option.some.inj h)).1.symm⟩

theorem first_lines : line 1144 = (none, .ld .weak (.sp .global) 4 [850] (.disp 174 64 16)) ∧ line 1155 = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 4 1 (.alu (.add 32)) (.disp 857 64 0) [.reg 859]) ∧
    line 1163 = (none, .red (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 863 64 0) [.reg 864]) ∧ line 1165 = (none, .spin (.strong .acquire .sys) (.sp .global) 4 866 (.disp 857 64 0) [(.setp .ne 32 false, 867, [.reg 866, .reg 865])] 867 true) := by decide +kernel

namespace World
/-- **An event at one of the ten lines** stands alone in its stage; it is plain, and answers to any number. At a meeting's lines it is of the whole word, in the device's scope. -/
theorem first_rec {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) {x : Nat × Nat × Nat} (hx : x ∈ firstU) (hpc : x.1 = W.pc t i) {j : Nat} {st : List (Ev Loc)} (hst : (W.runs t)[i].own[j]? = some st) :
    ∃ b : Access Loc Empty .thread, st = [.acc b] ∧ Answers b.op ∧ (b.op.writes = true → W.pc t i ∈ [1132, 5411, 1155, 1163]) ∧ (x.2.1 < 8 → b.fp = gl k (bufA k + x.2.1) 4 ∧ b.op.scope? = some .gpu) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have cnt2 : ∀ {A B : List (Ev Loc)}, [A, B][j]? = some st → st = A ∨ st = B := fun h => by
    match j, h with
    | 0, h => cases h; exact .inl rfl
    | 1, h => cases h; exact .inr rfl
  have cnt1 : ∀ {A : List (Ev Loc)}, [A][j]? = some st → st = A := fun h => by
    match j, h with
    | 0, h => cases h; rfl
  -- the atom of a meeting, and its polls
  have atom : ∀ {o p}, (o, p) ∈ gates → W.pc t i = p → ∃ b : Access Loc Empty .thread, st = [.acc b] ∧ Answers b.op ∧ b.fp = gl k (bufA k + o) 4 ∧ b.op.scope? = some .gpu := fun hg h => by
    obtain ⟨v, pk, h1, -⟩ := gate_rec hg hi hp h hv
    rw [h1] at hst
    refine ⟨_, cnt1 hst, ⟨rfl, fun n hn => ?_, rfl, fun _ h => by cases h⟩, rfl, rfl⟩
    cases hn; rfl
  have poll : ∀ {o p}, (o, p) ∈ gates → W.pc t i = p + 3 ∨ W.pc t i = p + 5 → ∃ b : Access Loc Empty .thread, st = [.acc b] ∧ Answers b.op ∧ b.op.writes = false ∧ b.fp = gl k (bufA k + o) 4 ∧ b.op.scope? = some .gpu := fun {o p} hg h => by
    obtain ⟨-, l3, l5, -, x3, x5⟩ := gate_lines _ hg
    simp only at l3 l5 x3 x5
    have ha := gate_addr hg hi hp (by rcases h with h | h <;> rw [h] <;> simp)
    obtain ⟨g1, g2, g3⟩ := gate_room hg W
    have hb := W.set.glBytes t (buf_room W).1 g1 (g2.trans (by omega)) (show 0 < 4 by decide) g3
    obtain ⟨v, l, c, v0, v1, e1, e2, e3, e4⟩ : ∃ v l c v0 v1, (W.st t i).val (env k d t) (.disp (gateR o).2.1 64 0) = some v ∧ (env k d t).bytes (.sp .global) 4 4 v = some l ∧ (W.runs t)[i] = ⟨[[.acc ⟨l, .read (.strong .acquire .gpu) (.test c) v0⟩], [.acc ⟨l, .read (.strong .acquire .gpu) (.wait c) v1⟩]], []⟩ ∧ ∀ n, (c.eval (.num n)).isSome := by
      rcases h with h | h
      · exact spin_rec N hv ((congrArg line h).trans l3) (.inl ⟨_, rfl⟩)
      · exact spin_rec N hv ((congrArg line h).trans l5) (.inl ⟨_, rfl⟩)
    rw [ha] at e1; cases e1
    rw [hb] at e2; cases e2
    have hob : c.obj = false := by
      cases hc : c.obj with
      | false => rfl
      | true => have := e4 0; cases c <;> first | (simp [Cond.eval] at this; done) | cases hc
    rw [e3] at hst
    rcases cnt2 hst with rfl | rfl
    · refine ⟨_, rfl, ⟨by simp [Op.obj, hob], fun n hn => ?_, rfl, fun _ h => by cases h⟩, rfl, rfl, rfl⟩
      cases hn; exact e4 n
    · refine ⟨_, rfl, ⟨by simp [Op.obj, hob], fun n hn => ?_, rfl, fun _ h => by cases h⟩, rfl, rfl, rfl⟩
      cases hn; exact e4 n
  have fin4 : ∀ {o p}, (o, p) ∈ gates → W.pc t i = p + 3 ∨ W.pc t i = p + 5 → x.2.1 = o → ∃ b : Access Loc Empty .thread, st = [.acc b] ∧ Answers b.op ∧ (b.op.writes = true → W.pc t i ∈ [1132, 5411, 1155, 1163]) ∧ (x.2.1 < 8 → b.fp = gl k (bufA k + x.2.1) 4 ∧ b.op.scope? = some .gpu) := fun hg h ho => by
    obtain ⟨b, h1, h2, h3, h4⟩ := poll hg h
    exact ⟨b, h1, h2, (by rw [h3]; exact fun h => by cases h), fun _ => ho ▸ h4⟩
  obtain ⟨l1, l2, l3, l4⟩ := first_lines
  simp only [firstU, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hpc
  · obtain ⟨b, h1, h2, h3⟩ := atom (o := 0) (by decide) hpc.symm
    exact ⟨b, h1, h2, fun _ => by rw [← hpc]; decide, fun _ => h3⟩
  · exact fin4 (o := 0) (p := 1132) (by decide) (.inl hpc.symm) rfl
  · exact fin4 (o := 0) (p := 1132) (by decide) (.inr hpc.symm) rfl
  · obtain ⟨v, ls, u, pk, -, h2, h3, -⟩ := N.rec_ld ((congrArg line hpc.symm).trans l1) hv
    have hlen : ls.length = 1 := by
      obtain ⟨_, -, h1⟩ := bind_iff.1 h2
      rw [mapM_length h1, List.length_range]; rfl
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hlen
    rw [h3] at hst
    refine ⟨_, cnt1 hst, ⟨rfl, fun n hn => ?_, rfl, fun _ h => by cases h⟩, fun h => (by cases h), fun h => absurd h (by decide)⟩
    have hn : u 0 = .num n := Option.some.inj hn
    simp only [Op.defined, hn]; rfl
  · obtain ⟨l, ys, v, h3⟩ := red_rec N hv ((congrArg line hpc.symm).trans l2)
    rw [h3] at hst
    refine ⟨_, cnt1 hst, ⟨rfl, fun n hn => ?_, rfl, fun _ h => by cases h⟩, fun _ => by rw [← hpc]; decide, fun h => absurd h (by decide)⟩
    cases hn; rfl
  · obtain ⟨l, ys, v, h3⟩ := red_rec N hv ((congrArg line hpc.symm).trans l3)
    rw [h3] at hst
    refine ⟨_, cnt1 hst, ⟨rfl, fun n hn => ?_, rfl, fun _ h => by cases h⟩, fun _ => by rw [← hpc]; decide, fun h => absurd h (by decide)⟩
    cases hn; rfl
  · obtain ⟨v, l, c, v0, v1, -, -, e3, e4⟩ := spin_rec N hv ((congrArg line hpc.symm).trans l4) (.inr ⟨865, rfl, by decide, by rw [show (W.st t i).pc = 1165 from hpc.symm]; decide +kernel⟩)
    have hob : c.obj = false := by
      cases hc : c.obj with
      | false => rfl
      | true => have := e4 0; cases c <;> first | (simp [Cond.eval] at this; done) | cases hc
    rw [e3] at hst
    rcases cnt2 hst with rfl | rfl
    · refine ⟨_, rfl, ⟨by simp [Op.obj, hob], fun n hn => ?_, rfl, fun _ h => by cases h⟩, fun h => (by cases h), fun h => absurd h (by decide)⟩
      cases hn; exact e4 n
    · refine ⟨_, rfl, ⟨by simp [Op.obj, hob], fun n hn => ?_, rfl, fun _ h => by cases h⟩, fun h => (by cases h), fun h => absurd h (by decide)⟩
      cases hn; exact e4 n
  · obtain ⟨b, h1, h2, h3⟩ := atom (o := 4) (by decide) hpc.symm
    exact ⟨b, h1, h2, fun _ => by rw [← hpc]; decide, fun _ => h3⟩
  · exact fin4 (o := 4) (p := 5411) (by decide) (.inl hpc.symm) rfl
  · exact fin4 (o := 4) (p := 5411) (by decide) (.inr hpc.symm) rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.first_rec
