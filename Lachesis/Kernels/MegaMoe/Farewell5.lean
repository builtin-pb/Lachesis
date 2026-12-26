import Kernels.MegaMoe.Farewell4

/-! # Whoever has seen the word turn has heard all blocks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- What the word holds when some blocks have added: the bit that the launches before left, and their numbers. -/
def turned (C : Call) (n : Nat) : Nat := (2 ^ 31 * (C.before % 2) + n) % 2 ^ 32
theorem turned_add {C : Call} {n m c : Nat} (h : n % 2 ^ 32 = turned C m) : (n % 2 ^ 32 + inc c) % 2 ^ 32 = turned C (inc c + m) := by
  rw [h]; unfold turned; omega
theorem turned_bit {C : Call} {n : Nat} (h : n < 2 ^ 31) : 2 ^ 31 ≤ turned C n ↔ C.before % 2 = 1 := by unfold turned; omega
theorem high_byte {m x : Nat} (h : m / 256 ^ 3 % 256 = x / 256 ^ 3 % 256) : 2 ^ 31 ≤ m % 2 ^ 32 ↔ 2 ^ 31 ≤ x % 2 ^ 32 := by omega
theorem four_bytes {n x : Nat} (h0 : n / 256 ^ 0 % 256 = x / 256 ^ 0 % 256) (h1 : n / 256 ^ 1 % 256 = x / 256 ^ 1 % 256) (h2 : n / 256 ^ 2 % 256 = x / 256 ^ 2 % 256) (h3 : n / 256 ^ 3 % 256 = x / 256 ^ 3 % 256) : n % 2 ^ 32 = x % 2 ^ 32 := by omega

namespace World
variable {o p : Nat}

/-- What a poll of a word gives: a number that ends the loop, of whichever comparison. -/
theorem spin_sign {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {w x y wd m : Nat} {a : Src Nat} {sm : Strength Rd} {cm : Cmp} {sg : Bool} (hl : line (W.pc t i) = (none, .spin sm (.sp .global) w x a [(.setp cm wd sg, y, [.reg x, .imm m])] y true)) (hxy : x ≠ y) {v : Nat} (ha : (W.st t i).val (env k d t) a = some v) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 371311872) (h3 : v % w = 0) (h4 : 0 < w)
    (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ (e : W.E) (n : Nat) (c : Cond), W.H.ev e = .own t (t, i) 1 (.acc ⟨gl k v w, .read sm (.wait c) (.num n)⟩) ∧ AluOp.apply (.setp cm wd sg) [n, m] = 0 := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hB := (buf_room W).1
  have hb : (env k d t).bytes (.sp .global) w w v = some (gl k v w) := W.set.glBytes t hB h1 (by omega) h4 h3
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h5]; rfl) : ownAt W.runs t i 1 0 = some (.acc ⟨gl k v w, .read sm (.wait c) (told.own 1)⟩))
  have hans := W.ha.blocks_answers hev rfl
  have hc : c.eval (told.own 1) = some true := by simpa [Op.answers] using hans
  obtain ⟨n, hn⟩ : ∃ n, told.own 1 = .num n := by
    unfold Cond.loop at g3
    obtain ⟨cb, -, g3⟩ := Option.bind_eq_some_iff.1 g3
    cases g3
    cases hz : told.own 1 <;> rw [hz] at hc <;> first | exact ⟨_, rfl⟩ | cases hc
  have hit : ∀ z, iter (env k d t) (W.st t i) x [(.setp cm wd sg, y, [.reg x, .imm m])] z = some (((W.st t i).set x z).set y (AluOp.apply (.setp cm wd sg) [z, m])) := fun z => by
    have u1 : ∀ xs, (AluOp.setp cm wd sg).unspec xs = none := fun _ => rfl
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true]; rfl
  refine ⟨e, n, c, by rw [hev, hn], ?_⟩
  rw [hn, Cond.loop_iter g3 (by simp) n, hit, Option.bind_some] at hc
  simpa [TState.set] using hc

theorem gate_byte (hg : (o, p) ∈ gates) (W : World k d C) {j : Nat} (hj : j < 4) : ∃ l, (gl k (bufA k + o) 4)[j]? = some l ∧ k.allocLoc 1 (bufA k + o + j) = some l := by
  obtain ⟨g1, g2, -⟩ := gate_room hg W
  exact (gl_at W g1 (g2.trans (by omega))).2 j hj

/-- **Whatever writes the word is a block's atom**, of its one thread that comes there, and once. -/
theorem gate_writer (hg : (o, p) ∈ gates) {e : W.E} {l : Loc} (hl : l ∈ gl k (bufA k + o) 4) (hin : W.H.In e l) (hw : W.H.Writes e) (hi : ¬W.H.IsInit e) :
    ∃ (t : Thread k) (i n : Nat), W.H.ev e = .own t (t, i) 0 (gateE k o t.1 (.num n)) ∧ W.pc t i = p ∧ i < (W.runs t).length ∧ W.Past t i := by
  obtain ⟨j, hj, hal⟩ := mem_gl hl
  rw [Nat.add_assoc] at hal
  have ho := gate_o hg
  obtain ⟨t, i, j', b, rc, hev, hr, hv, hp, -, -, hgw, y, hy, v, j2, g1, g2, g3, g4⟩ := head_write hin hi hw hal (by omega)
  obtain ⟨hil, hrc⟩ := List.getElem?_eq_some_iff.1 hr
  obtain ⟨x, hx, h1, h2, h3⟩ := put_low hil hp hgw hy g1 g2 g4 (by omega)
  have hpc : W.pc t i = p := by
    rw [← h1]
    simp only [headL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only at h2 h3 ⊢ <;> omega
  subst hrc
  obtain ⟨u, pk, hrec, -⟩ := gate_rec hg hil hp hpc hv
  obtain ⟨i', n, rc', e1, hr', hn⟩ := own_pos hev
  cases e1
  rw [hr] at hr'; cases hr'
  rw [hrec] at hn
  have : j' = 0 ∧ n = 0 := by
    cases j' with
    | succ j' => simp at hn
    | zero => cases n with
      | succ n => simp at hn
      | zero => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := this
  simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at hn
  rw [← hn] at hev
  obtain ⟨n, hn⟩ := head_read W (e := e) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads, Op.mapR]) fun l hl => by
    have hl : l ∈ gl k (bufA k + o) 4 := by simp only [Exec.In, Exec.fp, hev] at hl; exact hl
    obtain ⟨j, h5, h6⟩ := mem_gl hl
    exact ⟨o + j, by omega, by rw [← Nat.add_assoc]; exact h6⟩
  have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR] using hn
  exact ⟨t, i, n, by rw [hev, hu], hpc, hil, hp⟩

theorem gate_who (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) : wp t = 2 * o ∧ ln t = 0 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := gate_terms _ hg
  obtain ⟨σ, h1, -⟩ := tried hi hp (by rcases gate_o hg with h | h <;> omega) (hpc ▸ h)
  rw [Nat.beq_eq] at h1
  have := ln_lt t
  rcases gate_o hg with h | h <;> obtain ⟨rfl, -⟩ := h <;> simp only at h1 <;> omega
theorem gate_once (hg : (o, p) ∈ gates) {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h : W.pc t i = p) (h' : W.pc t j = p) : i = j := by
  have key : ∀ {m}, m < (W.runs t).length → W.pc t m = p → cnt (W.st t) p m = 0 := fun {m} hm h => by
    have hl := (W.way t).pc_lt hm
    rcases gate_o hg with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := (W.way t).pot gate_once0 hm.le (a := 0) hl (by rw [show (W.st t m).pc = _ from h]; rfl)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    · have := (W.way t).pot gate_once4 hm.le (a := 0) hl (by rw [show (W.st t m).pc = _ from h]; rfl)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  exact (W.way t).visit_eq h h' ((key hi h).trans (key hj h').symm)

open Classical in
/-- The blocks' atoms. -/
noncomputable def adds (W : World k d C) (o : Nat) : Finset W.E := W.he.finite_noninitial.toFinset.filter fun e => W.H.Writes e ∧ ∃ l ∈ gl k (bufA k + o) 4, W.H.In e l

theorem gate_adds (hg : (o, p) ∈ gates) {e : W.E} : e ∈ W.adds o ↔ ∃ (t : Thread k) (i n : Nat), W.H.ev e = .own t (t, i) 0 (gateE k o t.1 (.num n)) ∧ W.pc t i = p ∧ i < (W.runs t).length ∧ W.Past t i := by
  simp only [adds, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, l, h3, h4⟩; exact gate_writer hg h3 h4 h2 h1
  · rintro ⟨t, i, n, h, -⟩
    obtain ⟨l, h1, -⟩ := gate_byte hg W (j := 0) (by decide)
    have h1 := List.mem_of_getElem? h1
    exact ⟨not_init_own h, by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], l, h1, by simp only [Exec.In, Exec.fp, h]; exact h1⟩

theorem gate_strong {a b : W.E} {t u : Thread k} {r r' : Thread k × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨fp, y⟩)) (hx : x.scope? = some .gpu) (hy : y.scope? = some .gpu) : W.H.MorallyStrong a b := by
  have s : ∀ {e : W.E} {t r j z}, W.H.ev e = .own t r j (.acc ⟨fp, z⟩) → z.scope? = some .gpu → ∀ f, W.H.ScopeIncludes e f := fun h hz f => by
    simp [ScopeIncludes, Exec.scope?, Exec.acc?, h, hz]
  exact MorallyStrong.of_acc ha hb (.inr ⟨s ha hx _, s hb hy _⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy)

/-- The word is a counter of these atoms. -/
theorem gate_counted (hg : (o, p) ∈ gates) (W : World k d C) : W.H.CountedFp (gl k (bufA k + o) 4) (W.adds o) where
  ne h := by obtain ⟨l, h1, -⟩ := gate_byte hg W (j := 0) (by decide); rw [h] at h1; cases h1
  writes w l hw hl hin := by
    by_cases hi : W.H.IsInit w
    · exact .inl hi
    · exact .inr (.inl ((gate_adds hg).2 (gate_writer hg hl hin hw hi)))
  rmw a ha := by
    obtain ⟨t, i, n, h, -⟩ := (gate_adds hg).1 ha
    exact ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], by simp only [Exec.fp, h, Ev.fp], not_init_own h, by simp [Exec.wv, Exec.acc?, h, Op.mapR, Upd.eval]⟩
  atomic a ha b hb := by
    obtain ⟨t, i, n, h, -⟩ := (gate_adds hg).1 ha
    obtain ⟨t', i', n', h', -⟩ := (gate_adds hg).1 hb
    exact (gate_strong h h' rfl rfl).atomic
  uniform := ⟨8, fun l hl => gate_bits hl⟩
  fit a ha m hm := by
    obtain ⟨t, i, n, h, -⟩ := (gate_adds hg).1 ha
    have h4 : (gl k (bufA k + o) 4).length = 4 := by
      obtain ⟨g1, g2, -⟩ := gate_room hg W
      exact (gl_at W g1 (g2.trans (by omega))).1
    rw [width_sum (k := 8) fun l hl => gate_bits hl, h4]
    simp [Exec.wv, Exec.acc?, h, Op.mapR, Upd.eval] at hm
    rw [← hm]; exact Nat.mod_lt _ (by decide)
where
  gate_bits {l : Loc} (hl : l ∈ gl k (bufA k + o) 4) : (W.H.space l).bits = 8 := by
    obtain ⟨j, -, hal⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte hal
    rw [hsp]; rfl
end World
end Lachesis.MegaMoe
