import Kernels.MegaMoeEightGpus.Told9
import Kernels.MegaMoeEightGpus.ToldT

/-! # What the rank tells the owners: its counts and its announcements -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem mark_eq (n : Nat) : n + 4294967296 = 2 ^ 32 + n := by omega
theorem bits_all (y : Nat) (w : Nat) : bits y (8 * w * 0) (8 * w) = y % 2 ^ (8 * w) := by simp [bits]
/-- **Which lines store or add for all devices**, by what they record. -/
theorem far_op {t : Thread k} {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) (h : gwr (line s.pc).2 = true) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) :
    (∀ n, b.op = .write (.strong .relaxed .sys) n → s.pc ∈ [355, 392, 429, 480]) ∧
    ∀ o n u v, b.op = .rmw (.strong o .sys) (.atom (.alu (.add 64)) [n] 8) u v → s.pc ∈ [362, 399, 436] ∨ n = 2 ^ 64 - 1 ∨ n = 1 := by
  have hf := List.all_eq_true.1 far_lines _ (List.mem_range.2 N.lt)
  have ht := List.all_eq_true.1 taps_there _ (List.mem_range.2 N.lt)
  have h2 : tapG (line s.pc).2 = true := by
    revert h; cases (line s.pc).2 <;> intro h <;> first | exact h | cases h
  rw [h2, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  unfold farSt at hf
  rw [hl] at h ht hf
  obtain ⟨hg, -⟩ := ht
  dsimp only at h hg
  subst hg
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  cases i with
  | st sem sp n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine ⟨fun n' hn => ?_, fun _ _ _ _ hn => by cases hn⟩
    injection hn with _ h7
    subst h7
    have h : glob sp = true := h
    simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hf.2
  | atom sem sp n o0 x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    refine ⟨fun _ hn => (by cases hn), fun _ _ _ _ hn => ?_⟩
    injection hn with _ h7
    subst h7
    have h : glob sp = true := h
    simp [h] at hf
  | red sem sp n m o0 a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, h9, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine ⟨fun _ hn => (by cases hn), fun o' n' _ _ hn => ?_⟩
    injection hn with _ h7 h8
    subst h7
    injection h8 with h10 h11 h12
    subst h10; subst h12
    have h : glob sp = true := h
    simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq, Option.isNone_none, true_and] at hf
    obtain ⟨⟨rfl, hx⟩, hf⟩ := hf
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hx
    have hj : j = 0 := by
      have h13 : ls.length = 1 := by
        rw [Env.elems_one] at h1
        obtain ⟨l', -, rfl⟩ := Option.map_eq_some_iff.1 h1; rfl
      have := List.snd_lt_of_mem_zipIdx h5
      omega
    subst hj
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h9
    obtain ⟨y, h13, _, rfl, rfl⟩ := h9
    have h14 : n' = y % 2 ^ 64 := by have := (List.cons.inj h11).1; rw [← this]; exact bits_all y 8
    have lit : ∀ {c : Nat}, [x].all (isLit s.pc · c) = true → y = c := fun {c} h => by
      simp only [List.all_cons, List.all_nil, Bool.and_true, isLit, Option.any_eq_true] at h
      obtain ⟨tm, h15, h16⟩ := h
      rw [rd_ok N.win N.lt32 N.on.2 h15, ← strip_eval, sameT_eq h16] at h13
      exact (Option.some.inj h13).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hf with (hf | ⟨-, hf⟩) | ⟨-, hf⟩
    · exact .inl (hf.resolve_left (by decide))
    · right; left; rw [h14, lit hf]; norm_num
    · right; right; rw [h14, lit hf]; norm_num
  | _ => cases h

namespace World
/-- The rank, among the eight. -/
def me (W : World k C) : Fin 8 := ⟨k.r, W.set.gpu⟩
/-- The rank of expert `e`, and the expert's number there. -/
def rankOfE (e : Nat) : Fin 8 := ⟨e / 48 % 8, Nat.mod_lt _ (by decide)⟩
def expertOfE (e : Nat) : Fin 48 := ⟨e % 48, Nat.mod_lt _ (by decide)⟩
theorem rankOfE_val {e : Nat} (h : e < 384) : (rankOfE e).val = e / 48 := Nat.mod_eq_of_lt (by omega)
theorem ofE_eq {d : Fin 8} {e : Fin 48} : rankOfE (48 * d + e) = d ∧ expertOfE (48 * d + e) = e := by
  have h1 := d.isLt; have h2 := e.isLt
  exact ⟨Fin.ext (by unfold rankOfE; dsimp only; omega), Fin.ext (by unfold expertOfE; dsimp only; omega)⟩

theorem act_of {a : W.E} {t : Thread k} {q : k.Th × Nat} {j : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t q j (.acc b)) (ht : W.H.tcgen05 a = false) : W.X.Act k.j W.me a := ⟨k.th t, W.set.number, ⟨_, _, _, h⟩, ht⟩
theorem of_act {a : W.E} (h : W.X.Act k.j W.me a) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev a = .own t (t, i) j (.acc b) ∧ W.H.tcgen05 a = false := by
  obtain ⟨⟨κ, t⟩, ht, ⟨q, j, b, h⟩, h3⟩ := h
  obtain rfl : κ = k.κ := Fin.ext (ht.trans W.set.number.symm)
  obtain ⟨i, n, rc, rfl, -⟩ := own_pos h
  exact ⟨t, i, j, b, h, h3⟩
/-- What a thread does itself at a rank's buffer is of a line that touches global memory by an operand. -/
theorem far_line {a : W.E} {t : Thread k} {i j m o : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hw : W.H.Writes a) (hl : W.H.In a (none, .heap m o)) :
    (∀ n, b.op = .write (.strong .relaxed .sys) n → W.pc t i ∈ [355, 392, 429, 480]) ∧
    ∀ o n u v, b.op = .rmw (.strong o .sys) (.atom (.alu (.add 64)) [n] 8) u v → W.pc t i ∈ [362, 399, 436] ∨ n = 2 ^ 64 - 1 ∨ n = 1 := by
  rcases lands (mine_own h) (.inr hw) hl with ⟨t', i', j', a', L⟩ | ⟨t', i', ⟨-, -, ⟨i0, _, _, h1, -⟩, -⟩⟩
  · have h1 := L.ev
    rw [h] at h1
    obtain ⟨h2, h3, -, h4⟩ := Event.own.inj h1
    obtain rfl := k.th_inj h2
    obtain rfl : i = i' := congrArg Prod.snd h3
    cases h4
    obtain ⟨rc, hr, hv, st, hst, hb⟩ := L.has
    exact far_op (W.nx hr) hv (L.writes hw) hst hb
  · rw [h] at h1; cases h1

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn

/-- **The last lane's store** (355, 392, 429): how many rows and places the rank sends to the expert, at the expert's rank. -/
theorem ev_pu {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = x.pu) :
    W.H.ev a = .own t (t, i) 0 (.acc ⟨bytesOf k (x.of t / 48) (At.count (x.of t % 48) k.r) 8, .write (.strong .relaxed .sys) (2 ^ 32 + C.sent k.j k.r (x.of t / 48) (x.of t % 48))⟩) := by
  have hi := ev_len h
  have h1 := at_pu hx hi (past_of h) hpc (total_held U B Kn hx hi (past_of h) (.inl hpc)).1
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [h1])
  rw [h, mark_eq]
/-- **and its add** (362, 399, 436). -/
theorem ev_re {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = x.re) :
    ∃ u, W.H.ev a = .own t (t, i) 0 (.acc ⟨bytesOf k (x.of t / 48) (At.sum (x.of t % 48)) 8, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [2 ^ 32 + C.sent k.j k.r (x.of t / 48) (x.of t % 48)] 8) none u⟩) := by
  have hi := ev_len h
  obtain ⟨u, h1⟩ := at_re hx hi (past_of h) hpc (total_held U B Kn hx hi (past_of h) (.inr hpc)).1
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [h1])
  exact ⟨u, by rw [h, mark_eq]⟩

/-- **Lines 362, 399 and 436 announce**, as `Run.ranks` asks. -/
theorem announce_at {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = x.re) : W.X.ranks.announce k.j W.me (rankOfE (x.of t)) (expertOfE (x.of t)) a := by
  obtain ⟨-, -, h3, -⟩ := lane_low (ev_len h) (past_of h) hx (by rw [hpc]; simp)
  obtain ⟨u, h1⟩ := ev_re U B Kn hx h hpc
  have hd := rankOfE_val h3
  have hf : W.H.fp a = Run.words (.total (rankOfE (x.of t)) (expertOfE (x.of t))) := by rw [fp_word (by omega) h1]; show _ = wordAt _ _ _; rw [hd]; rfl
  have hs : C.sent k.j k.r (x.of t / 48) (x.of t % 48) = C.sent k.j W.me (rankOfE (x.of t)) (expertOfE (x.of t)) := by rw [hd]; rfl
  refine ⟨act_of h1 (by simp [Exec.tcgen05, h1]), ?_, by simp [Exec.rel, Exec.acc?, h1, Op.rel]⟩
  unfold Exec.Adds
  rw [show (Run.words (.total (rankOfE (x.of t)) (expertOfE (x.of t)))).length = 8 from word_length]
  rw [hs] at h1
  exact ⟨_, _, _, _, _, _, _, h1, .inl rfl, hf⟩
/-- **Lines 355, 392 and 429 store the rank's count**, as `counts` asks. -/
theorem count_put_at {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = x.pu) : (W.X.letters (Run.counts C)).put (rankOfE (x.of t), expertOfE (x.of t), W.me) k.j a := by
  obtain ⟨-, -, h3, -⟩ := lane_low (ev_len h) (past_of h) hx (by rw [hpc]; simp)
  have h1 := ev_pu U B Kn hx h hpc
  have hd := rankOfE_val h3
  have hf : W.H.fp a = wordAt (rankOfE (x.of t)) (At.count (expertOfE (x.of t)) k.r) 8 := by rw [fp_word (by omega) h1, hd]; rfl
  have hs : C.sent k.j k.r (x.of t / 48) (x.of t % 48) = C.sent k.j W.me (rankOfE (x.of t)) (expertOfE (x.of t)) := by rw [hd]; rfl
  rw [hs] at h1
  exact ⟨act_of h1 (by simp [Exec.tcgen05, h1]), _, rfl, _, _, _, _, h1, hf⟩
/-- The block and the lane of a last lane are the expert's. -/
theorem last_teller {x y : Turn3} (hx : x ∈ turns3) (hy : y ∈ turns3) {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : W.pc t i = x.pu ∨ W.pc t i = x.re) (h2 : W.pc u j = y.pu ∨ W.pc u j = y.re) (he : x.of t = y.of u) : x = y ∧ t = u := by
  obtain ⟨-, a, a1, a2, a3⟩ := total_held U B Kn hx hi hp h1
  obtain ⟨-, b, b1, b2, b3⟩ := total_held U B Kn hy hj hq h2
  obtain ⟨-, g1, -⟩ := lane_low hi hp hx (by rcases h1 with h | h <;> rw [h] <;> simp)
  obtain ⟨-, g2, -⟩ := lane_low hj hq hy (by rcases h2 with h | h <;> rw [h] <;> simp)
  rw [← he] at b1 b3
  have hab : a = b := by
    rcases a3 b b1 with h | h
    · exact h.symm
    · rcases b3 a a1 with h' | h'
      · exact h'
      · exact (W.ha.co_cycle h h').elim
  obtain ⟨rfl, h3⟩ := turn_ext hx hy g1 g2 he
  exact ⟨rfl, Prod.ext (Fin.ext (a2.symm.trans ((congrArg (fun e => (W.H.ctaOf e).2) hab).trans b2))) (Fin.ext h3)⟩

theorem announce_is {d : Fin 8} {e : Fin 48} {a : W.E} (h : W.X.ranks.announce k.j W.me d e a) : ∃ x ∈ turns3, ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev a = .own t (t, i) j y ∧ W.pc t i = x.re ∧ x.of t = 48 * d + e := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨t, i, j, b, h4, h5⟩ := of_act h1
  obtain ⟨t', r, j', fp, o, u, v, h6, h7, h8⟩ := h2
  rw [show (Run.words (.total d e)).length = 8 from word_length] at h6
  rw [show W.X.H.ev a = _ from h4] at h6
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h6
  cases h9
  have hl : W.H.In a (none, .heap d (At.sum e + 0)) := by unfold Exec.In; rw [show W.H.fp a = _ from h8]; exact mem_word.2 ⟨0, by decide, rfl⟩
  have hs := sent_low W (d := d) (e := e)
  have hpc := ((far_line h4 (by simp [Exec.Writes, Exec.acc?, h4, Op.writes]) hl).2 _ _ _ _ rfl).resolve_right (by change ¬(2 ^ 32 + C.sent k.j k.r d e = _ ∨ _); omega)
  obtain ⟨x, hx, hpc⟩ : ∃ x ∈ turns3, W.pc t i = x.re := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with h | h | h
    exacts [⟨_, .head _, h⟩, ⟨_, .tail _ (.head _), h⟩, ⟨_, .tail _ (.tail _ (.head _)), h⟩]
  refine ⟨x, hx, t, i, j, _, h4, hpc, ?_⟩
  obtain ⟨-, -, h10, -⟩ := lane_low (ev_len h4) (past_of h4) hx (by rw [hpc]; simp)
  obtain ⟨u', h11⟩ := ev_re U B Kn hx h4 hpc
  have h12 := (fp_word (by omega) h11).symm.trans h8
  have h13 := congrArg (·[0]?) h12
  simp only [Run.words, wordAt, List.getElem?_map] at h13
  have h14 := Front.Loc.heap.inj (Prod.mk.inj (Option.some.inj h13)).2
  have := e.isLt
  unfold At.sum at h14
  omega
/-- **One announcement for each expert** (`Run.Lone.announced`). -/
theorem announced_one {d : Fin 8} {e : Fin 48} {a a' : W.E} (h : W.X.ranks.announce k.j W.me d e a) (h' : W.X.ranks.announce k.j W.me d e a') : a = a' := by
  obtain ⟨x, hx, t, i, j, y, h1, h2, h3⟩ := announce_is U B Kn h
  obtain ⟨x', hx', t', i', j', y', g1, g2, g3⟩ := announce_is U B Kn h'
  obtain ⟨rfl, rfl⟩ := last_teller U B Kn hx hx' (ev_len h1) (ev_len g1) (past_of h1) (past_of g1) (.inr h2) (.inr g2) (h3.trans g3.symm)
  obtain rfl := only_once (turn_once x hx).2.2.2.2 (by have := turn_late x hx; omega) (ev_len h1) (ev_len g1) h2 g2
  obtain ⟨u, h4⟩ := ev_re U B Kn hx h1 h2
  obtain ⟨u', h5⟩ := ev_re U B Kn hx g1 g2
  obtain ⟨u2, h6⟩ := at_re hx (ev_len h1) (past_of h1) h2 (total_held U B Kn hx (ev_len h1) (past_of h1) (.inr h2)).1
  exact own_one (List.getElem?_eq_getElem (ev_len h1)) (by rw [h6]; rfl) h4 h5
end
end World
end Lachesis.MegaMoeEightGpus
