import Kernels.MegaMoe.JobsG
import Kernels.MegaMoe.PlacesM

/-! # The words by which tasks are taken are safe

Bytes 28 to 60 of the buffer are only added to and polled, by whole words and in a scope that covers the device, until the farewell; behind it they are only cleared. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem taken_zero : ((List.range len).all fun p => !zeroSt p || [936, 946, 956, 1124].any (Nat.beq p) || match line p with | (none, .st .weak (.sp .global) 4 _ [_]) => true | (none, .st .weak (.sp .global) 8 _ [_]) => besides p 28 60 | _ => false) = true := by decide +kernel
theorem taken_read : ((List.range len).all fun p => gwr (line p).2 || [663, 2674, 2677, 5473].any (Nat.beq p) || (gtaps (line p).2).all fun y => besideO p y 28 60) = true := by decide +kernel
theorem taken_put : ∀ x ∈ putL, x.2.2 ≤ 28 ∨ 60 ≤ x.2.1 ∨ x.1 ∈ drawL := by decide

namespace World
/-- **A use of one of these words**: whole, by a zero behind the farewell, or by an update or a poll before it. -/
def Take (W : World k d C) (e : W.E) : Prop := ∃ (t : Thread k) (i j v : Nat) (op : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨gl k v 4, op⟩) ∧ bufA k ≤ v ∧ v + 4 ≤ bufA k + 371311872 ∧ v % 4 = 0 ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic ∧ (∀ n, W.H.rv e = .num n → ∀ x ∈ W.H.acc? e, x.2.defined = true) ∧
  (op = .write .weak 0 ∧ Aft W t i ∨ (op.scope? = some .gpu ∨ op.scope? = some .sys) ∧ Fore W t i)

/-- **A byte of a word so used is safe.** -/
theorem safe_take {l : Loc} {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (h1 : 28 ≤ o) (h2 : o < 155357952) (H : ∀ {e}, W.H.In e l → ¬W.H.IsInit e → W.H.IsMemOp e → W.Take e) : Safe W l := by
  have hH : Head k l := ⟨o, by omega, ho⟩
  have hsp : W.H.space l = .global := by
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte ho
    rw [hsp]; rfl
  have num : ∀ {w}, W.H.Writes w → W.H.In w l → ∃ n, W.H.wv w = .num n := fun {w} hw hl => by
    by_cases hi : W.H.IsInit w
    · obtain ⟨l', z, hz⟩ := hi
      obtain rfl : l' = l := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl
      have this : (k.prog d).init l' = _ := KLaunch.Holds.init W.set.admits (W.set.host.words.2 o (by omega) (by omega)) (j := 0) (l := l') (by decide) (by
        rw [show inBuffer k o + 0 = bufA k + o by unfold inBuffer; rfl]; exact ho)
      rw [← W.he.initial_value hz] at this
      subst this
      exact ⟨_, by simp only [Exec.wv, hz, Exec.acc?]; rfl⟩
    · exact head_num W w hi hw ⟨l, hl, hH⟩
  have one : ∀ {v v' : Nat}, l ∈ gl k v 4 → l ∈ gl k v' 4 → v % 4 = 0 → v' % 4 = 0 → v = v' := fun {v v'} h3 h4 h5 h6 => by
    obtain ⟨j, h7, h8⟩ := mem_gl h3
    obtain ⟨j', h9, h10⟩ := mem_gl h4
    have := KLaunch.allocLoc_inj h8 h10
    omega
  refine ⟨?_, fun _ _ _ _ hw hl => .inl (num hw hl), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hne hw hm hi hi' hl hl' _
    obtain ⟨t, i, j, v, op, e1, -, -, e2, c1, p1, -, e3⟩ := H hl hi (.inr hw)
    obtain ⟨t', i', j', v', op', f1, -, -, f2, c2, p2, -, f3⟩ := H hl' hi' hm
    obtain rfl := one (by simp only [Exec.In, Exec.fp, e1] at hl; exact hl) (by simp only [Exec.In, Exec.fp, f1] at hl'; exact hl') e2 f2
    rcases e3 with ⟨rfl, e3⟩ | ⟨e3, e4⟩ <;> rcases f3 with ⟨rfl, f3⟩ | ⟨f3, f4⟩
    · refine .inr (.inr (.inr ⟨⟨hw, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩)) <;> simp [Exec.Reads, Exec.Writes, Exec.acc?, Exec.fp, Exec.wv, e1, f1, Op.reads, Op.writes, Op.mapR]
    · exact .inr (.inr (.inl (W.ha.base_cause (grid_cross f1 e1 f4 e3 c2 c1) p2 p1)))
    · exact .inr (.inl (W.ha.base_cause (grid_cross e1 f1 e4 f3 c1 c2) p1 p2))
    · refine .inl (.inl (.of_acc e1 f1 (.inr ⟨?_, ?_⟩) (by rintro v rfl; simp [Op.scope?] at e3) (by rintro v rfl; simp [Op.scope?] at f3)))
      · rcases e3 with e3 | e3 <;> simp [ScopeIncludes, scope?, acc?, e1, e3]
      · rcases f3 with f3 | f3 <;> simp [ScopeIncludes, scope?, acc?, f1, f3]
  · intro hf e hi hm hl op hop
    obtain ⟨t, i, j, v, op', e1, e2, e3, e4, -, -, e5, -⟩ := H hl hi hm
    have hr : ∃ n, W.H.rv e = .num n := by
      by_cases hr : W.H.Reads e
      · refine head_read W hr fun l' hl' => ?_
        obtain ⟨j1, g1, g2⟩ := mem_gl (show l ∈ gl k v 4 by simp only [Exec.In, Exec.fp, e1] at hl; exact hl)
        obtain ⟨j2, g3, g4⟩ := mem_gl (show l' ∈ gl k v 4 by simp only [Exec.In, Exec.fp, e1] at hl'; exact hl')
        have := KLaunch.allocLoc_inj g2 ho
        exact ⟨v + j2 - bufA k, by omega, by rw [show bufA k + (v + j2 - bufA k) = v + j2 by omega]; exact g4⟩
      · refine ⟨0, ?_⟩
        cases op' <;> simp [Exec.Reads, Exec.rv, Exec.acc?, e1, Op.reads, Op.rv?, Op.mapR] at hr ⊢
    obtain ⟨n, hn⟩ := hr
    exact e5 n hn op hop
  · intro a b hco _ hob _ _ hl _
    obtain ⟨n, hn⟩ := num (W.ha.wf.co_wf _ _ hco).1 hl
    rw [hn] at hob; cases hob
  · intro _ e _ _ _ _; rw [hsp]; decide
  · intro _ e hr
    rcases hr.2.2.1 with h | h <;> rw [hsp] at h <;> cases h
  · intro _ _ a hw _ hl _
    obtain ⟨n, hn⟩ := num hw hl
    rw [hn]; rfl

/-- What each half of a poll reads. -/
theorem spin_both {t : Thread k} {i j : Nat} {e : W.E} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) {x y v : Nat} {a : Src Nat} {body : LoopBody Nat} (hl : line (W.pc t i) = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 x a body y true)) (hb0 : y ∈ x :: body.map (·.2.1))
    (ha : (W.st t i).val (env k d t) a = some v) (h1 : bufA k ≤ v) (h2 : v + 4 ≤ bufA k + 371311872) (h3 : v % 4 = 0) (hit : ∀ z, ∃ s1, iter (env k d t) (W.st t i) x body z = some s1 ∧ (s1.regs y).isSome) :
    ∃ (c : Cond) (u : Val), (b = ⟨gl k v 4, .read (.strong .relaxed .sys) (.test c) u⟩ ∨ b = ⟨gl k v 4, .read (.strong .relaxed .sys) (.wait c) u⟩) ∧ ∀ n, (c.eval (.num n)).isSome := by
  obtain ⟨i', n', rc, h, hr, hs⟩ := own_pos he
  cases h
  have hv := valid_of_ev he (by simp) hr
  have N := W.nx hr
  have hb : (env k d t).bytes (.sp .global) 4 4 v = some (gl k v 4) := W.set.glBytes t (buf_room W).1 h1 (by omega) (by decide) h3
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, -⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 hs
  have h6 := List.mem_of_getElem? h6
  have h7 := List.mem_of_getElem? h7
  rw [← h5] at h6
  refine ⟨c, ?_⟩
  have hc : ∀ n, (c.eval (.num n)).isSome := fun z => by
    obtain ⟨s1, h8, h9⟩ := hit z
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h9
    rw [Cond.loop_iter g3 hb0 z, h8]; simp [hw]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
  rcases h6 with rfl | rfl <;> rw [List.mem_singleton] at h7 <;> cases h7
  · exact ⟨_, .inl rfl, hc⟩
  · exact ⟨_, .inr rfl, hc⟩

/-- A draw is such a use. -/
theorem Tix.take {t : Thread k} {i p x : Nat} {e : W.E} (X : W.Tix t i p e x) : W.Take e := by
  have h := ctr_low (c := t.1) (p := p)
  obtain ⟨-, h64, h16⟩ := buf_room W
  refine ⟨t, i, 0, _, _, X.ev, by omega, by omega, by omega, by simp [Exec.tcgen05, X.ev], proxy_own X.ev (by simp), fun n hn y hy => ?_, .inr ⟨.inl rfl, X.fore⟩⟩
  simp only [Exec.acc?, X.ev, Option.mem_def, Option.some.injEq] at hy
  subst hy; rfl

/-- So is a poll before a task of the second matrix. -/
theorem poll_take {t : Thread k} {i j : Nat} {e : W.E} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 2674 ∨ W.pc t i = 2677) : W.Take e := by
  obtain ⟨i', n', rc, h, hr, hs⟩ := own_pos he
  cases h
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of he
  have N := W.nx hr
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hF := fore_sched (poll_who hi hp hpc).1 hi hp (by rcases hpc with h | h <;> rw [h] <;> decide)
  have hb := buf hi.le hp (by omega) N.lt
  have adr : ∀ {p o a}, W.pc t i = p → o ≤ 40 → rd (bankAt p) a = some (pollA o) → (W.st t i).val (env k d t) a = some (bufA k + o) := fun {p o a} hpc ho h => by
    have e1 := rd_ok N.win N.lt32 N.on.2 (a := a) (t := pollA o) (by rw [show (W.st t i).pc = p from hpc]; exact h)
    unfold pollA at e1
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
    simp only [Term.eval, ofInt_add, op_add, hb] at e1
    rw [e1, poll_addr h64 ho]
  have u1 : ∀ xs, (AluOp.setp .lt 32 false).unspec xs = none := fun _ => rfl
  have u2 : ∀ xs, AluOp.mov.unspec xs = none := fun _ => rfl
  have fin : ∀ {o c u}, o ∈ [28, 32] → (b = ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) (.test c) u⟩ ∨ b = ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) (.wait c) u⟩) → (∀ n, (c.eval (.num n)).isSome) → W.Take e := fun {o c u} ho hb hc => by
    have ho' : o % 4 = 0 ∧ o ≤ 32 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    have def_ : ∀ {us : Use .thread}, us = .test c ∨ us = .wait c → W.H.ev e = .own t (t, i) j (.acc ⟨gl k (bufA k + o) 4, .read (.strong .relaxed .sys) us u⟩) → ∀ n, W.H.rv e = .num n → ∀ x ∈ W.H.acc? e, x.2.defined = true := fun {us} hus he n hn x hx => by
      have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hn
      subst hu
      simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rcases hus with rfl | rfl <;> exact hc n
    rcases hb with rfl | rfl
    · exact ⟨t, i, j, _, _, he, by omega, by omega, by omega, by simp [Exec.tcgen05, he], proxy_own he (by simp), def_ (.inl rfl) he, .inr ⟨.inr rfl, hF⟩⟩
    · exact ⟨t, i, j, _, _, he, by omega, by omega, by omega, by simp [Exec.tcgen05, he], proxy_own he (by simp), def_ (.inr rfl) he, .inr ⟨.inr rfl, hF⟩⟩
  have reg : ∀ {p x tm}, W.pc t i = p → rd (bankAt p) (.reg x) = some tm → (W.st t i).regs x = some (tm.eval (W.ρ t i)) := fun {p x tm} hpc h => rd_ok N.win N.lt32 N.on.2 (a := .reg x) (t := tm) (by rw [show (W.st t i).pc = p from hpc]; exact h)
  rcases hpc with hpc | hpc
  · have r1 := reg hpc line2674.2.2
    obtain ⟨c, u, h1, h2⟩ := spin_both he ((congrArg line hpc).trans line2674.1) (by decide) (adr hpc (by decide) line2674.2.1) (by omega) (by omega) (by omega) fun z => ⟨_, by simp only [iter, body74, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, u1, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, by simp⟩
    exact fin (by simp) h1 h2
  · have r1 := reg hpc line2677.2.2.1
    have r2 := reg hpc line2677.2.2.2.1
    have r3 := reg hpc line2677.2.2.2.2
    obtain ⟨c, u, h1, h2⟩ := spin_both he ((congrArg line hpc).trans line2677.1) (by decide) (adr hpc (by decide) line2677.2.1) (by omega) (by omega) (by omega) fun z => ⟨_, by simp only [iter, body77, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, r2, r3, u1, u2, op_mov, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, by simp⟩
    exact fin (by simp) h1 h2

/-- **Who uses one of these words, and how.** -/
theorem takers {l : Loc} {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (h28 : 28 ≤ o) (h60 : o < 60) {e : W.E} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) : W.Take e := by
  have TN := told_all_right W
  obtain ⟨-, h64, h16⟩ := buf_room W
  by_cases hw : W.H.Writes e
  · obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6 | ⟨x, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hl hi hw ho (by omega)
    · have hil := (List.getElem?_eq_some_iff.1 g2).1
      have Nx := W.nx g2
      have h := List.all_eq_true.1 taken_zero _ (List.mem_range.2 Nx.lt)
      rw [show (W.st t i).pc = W.pc t i from rfl, g6.1] at h
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
      -- a word of `w` bytes at `v`
      have word : ∀ {w : Nat} {a x : Src Nat}, line (W.pc t i) = (none, .st .weak (.sp .global) w a [x]) → 0 < w → w ≤ 8 → ∃ v, (W.st t i).val (env k d t) a = some v ∧ v % w = 0 ∧ (bufA k ≤ v → v + w ≤ bufA k + 371311872 → b.fp = gl k v w) ∧ ∃ j' < w, v + j' = bufA k + o := fun {w a x} hln h0 _ => by
        obtain ⟨y, v, k1, k2, k3⟩ := store_fp W.set Nx g3 hln rfl g5 g5'
        obtain rfl : ((a, w * 1) : Src Nat × Nat) = y := List.singleton_inj.1 k1
        obtain ⟨v', y', k4, -, k5, k6, -⟩ := one_write W g2 g3 hln g5 g5'
        obtain rfl : v = v' := Option.some.inj (k2.symm.trans k4)
        obtain ⟨j2, k8, k9⟩ := k3 l (by simp only [Exec.In, Exec.fp, g1] at hl; exact hl)
        exact ⟨v, k4, k5, k6, j2, by omega, KLaunch.allocLoc_inj k9 ho⟩
      rcases h with h | h
      · exfalso
        obtain ⟨w, a, x, hln⟩ : ∃ w a x, line (W.pc t i) = (none, .st .weak (.sp .global) w a [x]) ∧ 0 < w ∧ w ≤ 8 := by
          have key : ∀ p ∈ [936, 946, 956, 1124], ∃ w a x, line p = (none, .st .weak (.sp .global) w a [x]) ∧ 0 < w ∧ w ≤ 8 := by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨8, _, _, by rfl, by decide, by decide⟩
          exact key _ (by simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
        obtain ⟨hln, w0, w8⟩ := hln
        obtain ⟨v, k1, -, -, j', k2, k3⟩ := word hln w0 w8
        have hy : (a, w) ∈ gtaps (line (W.pc t i)).2 := by rw [hln]; exact List.mem_singleton.2 (Prod.ext rfl (Nat.mul_one _).symm)
        have hc : W.pc t i ∈ [936, 946, 956] ∨ W.pc t i = 1124 := by simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
        rcases hc with hc | hc
        · obtain ⟨v', c, h2⟩ := clears8 _ hc
          obtain ⟨v2, h0, -, m, h3, h4⟩ := clears_at hil g4 h2 hy
          obtain rfl : v = v2 := Option.some.inj (k1.symm.trans h0)
          simp only [Bool.cond_true] at h4
          omega
        · obtain ⟨h2, h3, h4⟩ := at1124 hil g4 hc
          rw [hc, line1124.1, List.mem_singleton] at hy
          cases hy
          rw [k1] at h4
          have := Option.some.inj h4
          omega
      · split at h
        · rename_i a x hln
          obtain ⟨v, -, k2, k3, j', k4, k5⟩ := word hln (by decide) (by decide)
          have hroom : bufA k ≤ v ∧ v + 4 ≤ bufA k + 371311872 := by omega
          have k3 := k3 hroom.1 hroom.2
          obtain ⟨sm, k10⟩ := zero_write W g2 g3 g6.1 g5 g5'
          obtain ⟨_, _, -, -, -, -, k7⟩ := one_write W g2 g3 hln g5 g5'
          obtain ⟨z1, z2⟩ := zero_ev g1 g6.1
          rcases b with ⟨fp, op⟩
          simp only at k3 k7 k10
          subst k3
          obtain rfl : op = .write .weak 0 := by rw [k7] at k10 ⊢; injection k10 with _ k10 k11; rw [k11]
          exact ⟨t, i, j, v, _, g1, hroom.1, hroom.2, k2, z1, z2, fun n _ x hx => by simp only [Exec.acc?, g1, Option.mem_def, Option.some.injEq] at hx; subst hx; rfl, .inl ⟨rfl, g6.2⟩⟩
        · rename_i a x hln
          exfalso
          obtain ⟨v, k1, -, -, j', k4, k5⟩ := word hln (by decide) (by decide)
          have hy : (a, 8) ∈ gtaps (line (W.pc t i)).2 := by rw [hln]; exact .head _
          unfold besides at h
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · have := in_tab hil g4 h hy k1 k4 k5; omega
          · have := in_tab hil g4 h hy k1 k4 k5; omega
        · cases h
    · have hy := (taken_put x g6).resolve_left (by omega) |>.resolve_left (by omega)
      obtain ⟨_, X⟩ := tix_ev g1 g7.symm hy
      exact X.take
    · omega
  · obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6, g7, y, g8, v, j', g9, g10, g11, g12⟩ := head_use TN hl hi ho (by omega)
    have hil := (List.getElem?_eq_some_iff.1 g2).1
    have hg : gwr (line (W.pc t i)).2 = false := by
      by_contra hg
      have := gwr_writes g2 g3 g6 (by simpa using hg) g5 g5'
      apply hw
      rcases b with ⟨fp, op⟩
      cases op <;> simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR] at this ⊢
    have h := List.all_eq_true.1 taken_read _ (List.mem_range.2 (W.nx g2).lt)
    rw [show (W.st t i).pc = W.pc t i from rfl, hg] at h
    simp only [Bool.false_or, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h
      rcases h with h | h | h | h
      · exfalso
        obtain ⟨a1, a2, -⟩ := line663
        rw [h, a1, List.mem_singleton] at g8; subst g8
        obtain ⟨e, h1, s, h2, h3⟩ := poll663 TN hil g4 h
        have h4 := rd_ok (W.nx g2).win (W.nx g2).lt32 (W.nx g2).on.2 (a := .disp 497 64 0) (by rw [show (W.st t i).pc = 663 from h]; exact a2)
        rw [g9, h3] at h4
        have := Option.some.inj h4
        simp only at g10
        omega
      · exact poll_take g1 (.inl h)
      · exact poll_take g1 (.inr h)
      · exfalso
        obtain ⟨h2, h3⟩ := at5473 hil g4 h y g8
        rw [g9] at h2
        have := Option.some.inj h2
        omega
    · exfalso
      have hb := List.all_eq_true.1 h y g8
      unfold besideO at hb
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hb
      obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 hb.2
      obtain ⟨r, h3, h4⟩ := (Option.any_eq_true _ _).1 h2
      have hK := known_at hil g4 (owed_all TN t i hil.le g4) hb.1
      have hv' := rd_ok (W.nx g2).win (W.nx g2).lt32 (W.nx g2).on.2 h1
      simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
      rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
      · obtain ⟨z, z1, z2, z3, -⟩ := le_ok (hK.at_ (starts_ok W t) (by simp) h3) h5
        rw [g9, z1, starts_one] at hv'
        have := Option.some.inj hv'
        simp only at z2 z3
        omega

/-- **The counters by which tasks are taken are safe.** -/
theorem safe_taken (W : World k d C) : SafeBuf W 28 60 := fun _ _ h1 h2 h3 => safe_take h3 h1 (by omega) fun hl hi _ => takers h3 h1 h2 hl hi
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_taken
