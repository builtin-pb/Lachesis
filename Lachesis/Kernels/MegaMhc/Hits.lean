import Kernels.MegaMhc.Ways
import Proofs.Kit.Warp.Footprint

/-! # Which places a line's step touches, by its operands

`StepOut.Hits r wr l`: an access of the record `r`, its units' too, names `l`; `wr` says that it writes. For the lines with one address `At.hits_simple` gives the bytes from it, and `At.hits_quiet` says that the lines with none touch only the words of meetings, barriers and the allocator. -/

namespace Lachesis.MegaMhc
open Front Flow

def _root_.Lachesis.StepOut.Hits {L : Type} (r : StepOut L) (wr : Bool) (l : L) : Prop :=
  (∃ st ∈ r.own, ∃ b, Ev.acc b ∈ st ∧ l ∈ b.fp ∧ b.op.writes = wr) ∨ ∃ us ∈ r.unit, ∃ b ∈ us, l ∈ b.fp ∧ b.op.writes = wr

/-- The window and the bytes from the first operand on that a line names, if that is all it does. -/
def simple : Instr Nat → Option (Win × Nat)
  | .ld _ w n ds _ => some (w, n * ds.length)
  | .st _ w n _ xs => some (w, n * xs.length)
  | .atom _ w n .. | .spin _ w n .. => some (w, n)
  | .redAsync _ n _ _ _ none => some (.sp .global, n)
  | .mbInit .. | .waitLoop .. => some (.sp .shared, 8)
  | .arrive _ w .. => some (w, 8)
  | .commit _ none => some (.cluster, 8)
  | _ => none
/-- Such a line writes, or it only reads. -/
def stores : Instr Nat → Bool
  | .ld .. | .spin .. | .waitLoop .. => false
  | _ => true
/-- The lines that name no byte and no cell. -/
def still : Instr Nat → Bool
  | .alu .. | .approx .. | .unpack .. | .bra .. | .fence .. | .bar .. | .barWarp .. | .shfl .. | .elect .. | .policy .. | .prefetchMap .. | .groupCommit .. | .asyncWait .. | .setmaxnreg .. | .tcWait .. | .exit => true
  | _ => false

section
variable {L : Type} [DecidableEq L] {e : Env Nat L} {s s' : State} {i : Instr Nat} {ns : List Nat} {r : StepOut L} {wr : Bool} {l : L}

theorem val_known {s0 : State} (hf : ∀ d n, s.regs d = some n → s0.regs d = some n) : ∀ {a : Src Nat} {n : Nat}, s.val e a = some n → s0.val e a = some n
  | .reg d, n, h => hf d n h
  | .imm _, _, h => h
  | .shared _, _, h => h
  | .disp x w k, n, h => by
    simp only [TState.val] at h ⊢
    cases hx : s.regs x with
    | none => rw [hx] at h; cases h
    | some y => rw [hf _ _ hx]; rw [hx] at h; exact h
theorem vals_known {s0 : State} (hf : ∀ d n, s.regs d = some n → s0.regs d = some n) : ∀ {as : List (Src Nat)} {ns : List Nat}, as.mapM (s.val e) = some ns → as.mapM (s0.val e) = some ns
  | [], _, h => h
  | a :: as, ns, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨x, h1, y, h2, h3⟩ := h
    exact ⟨x, val_known hf h1, y, vals_known hf h2, h3⟩

/-- What a line touches is what a step of it does, on the operands as they are. -/
theorem At.hits (A : At e s i ns r s') (h : r.Hits wr l) :
    ∃ (s0 : State) (told : Lachesis.Told) (pick : Pick) (r0 : StepOut L) (z : State), Instr.step e s0 told pick i = some (r0, z) ∧ r0.Hits wr l ∧ i.srcs.mapM (s0.val e) = some ns := by
  obtain ⟨g, hc, hg⟩ := A.here
  have key : ∀ {s0 : State} {r0 : StepOut L} {z : State}, s0.pc = s.pc → (∀ d n, s.regs d = some n → s0.regs d = some n) → Valid e s0 r0 z → r0.Hits wr l →
      ∃ (s0 : State) (told : Lachesis.Told) (pick : Pick) (r0 : StepOut L) (z : State), Instr.step e s0 told pick i = some (r0, z) ∧ r0.Hits wr l ∧ i.srcs.mapM (s0.val e) = some ns := by
    intro s0 r0 z hp hf hv hh
    unfold Valid at hv
    rw [hp, hc] at hv
    rcases post_of_step hv with ⟨-, told, pick, h1⟩ | ⟨-, rfl, -⟩
    · exact ⟨s0, told, pick, r0, z, h1, hh, vals_known hf A.args⟩
    · rcases hh with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  rcases A.next with hv | hv
  · exact key rfl (fun _ _ h => h) hv h
  · cases hv with
    | error =>
      rcases h with ⟨_, h, b, hb, _⟩ | ⟨_, h, _⟩
      · simp [StepOut.fail] at h; subst h; simp at hb
      · simp [StepOut.fail] at h
    | @unset _ _ _ _ full _ _ _ hf does _ =>
      refine key (s0 := { s with regs := full }) rfl hf does ?_
      rcases h with ⟨st, h, b, hb, h'⟩ | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl ⟨st, h, b, hb, h'⟩
        · rw [List.mem_singleton] at h; subst h; simp at hb
      · exact .inr h

theorem bytes_mem {w : Win} {al k n : Nat} {ls : List L} (h : e.bytes w al k n = some ls) (hl : l ∈ ls) : ∃ q < k, e.locate w 1 (n + q) = some l := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨q, hq, h⟩ := mapM_mem h l hl
  exact ⟨q, List.mem_range.1 hq, h⟩
theorem elems_mem {w : Win} {k m n : Nat} {ls : List (List L)} (h : e.elems w k m n = some ls) {fp : List L} (hf : fp ∈ ls) (hl : l ∈ fp) : ∃ q < k * m, e.locate w 1 (n + q) = some l := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨i, hi, h⟩ := mapM_mem h fp hf
  obtain ⟨j, hj, h⟩ := mapM_mem h l hl
  rw [List.mem_range] at hi hj
  refine ⟨i * k + j, ?_, by rw [← Nat.add_assoc]; exact h⟩
  calc i * k + j < i * k + k := by omega
    _ = k * (i + 1) := by ring
    _ ≤ k * m := Nat.mul_le_mul_left _ hi

set_option linter.unusedSimpArgs false in
theorem At.hits_simple (A : At e s i ns r s') (h : r.Hits wr l) {w : Win} {n : Nat} (hs : simple i = some (w, n)) : wr = stores i ∧ ∃ q < n, e.locate w 1 (ns.headD 0 + q) = some l := by
  obtain ⟨s0, told, pick, r0, z, h1, hh, hv⟩ := A.hits h
  clear A h
  have hd : ∀ {a : Src Nat} {as : List (Src Nat)}, (a :: as).mapM (s0.val e) = some ns → s0.val e a = some (ns.headD 0) := fun {a as} h => by
    obtain ⟨x, h1, _, _, rfl⟩ : ∃ x, s0.val e a = some x ∧ ∃ y, as.mapM (s0.val e) = some y ∧ x :: y = ns := by simpa [List.mapM_cons, Option.bind_eq_some_iff] using h
    exact h1
  cases i <;> simp only [simple, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hs
  case ld sem w' k ds a =>
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, h2, ls, h3, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    rcases hh with ⟨st, h, b, hb, h4, h5⟩ | ⟨_, h, _⟩
    · rw [List.mem_singleton] at h; subst h
      obtain ⟨⟨fp, j⟩, h6, h7⟩ := List.mem_map.1 hb
      cases h7
      exact ⟨h5.symm, elems_mem h3 (List.fst_mem_of_mem_zipIdx h6) h4⟩
    · cases h
  case st sem w' k a xs =>
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, h2, ls, h3, ys, -, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    rcases hh with ⟨st, h, b, hb, h4, h5⟩ | ⟨_, h, _⟩
    · rw [List.mem_singleton] at h; subst h
      obtain ⟨⟨fp, j⟩, h6, h7⟩ := List.mem_map.1 hb
      cases h7
      exact ⟨h5.symm, elems_mem h3 (List.of_mem_zip h6).1 h4⟩
    · cases h
  case redAsync _ _ _ _ _ mb =>
    cases mb <;> simp only [simple, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.mapM_none] at h1
    obtain ⟨v, h2, ls, h3, _, _, _, _, _, rfl, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    simp [StepOut.Hits, Op.writes] at hh
    exact ⟨hh.2, bytes_mem h3 hh.1⟩
  case commit _ mb =>
    cases mb <;> simp only [simple, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp [Instr.step, Env.dests, Option.bind_eq_some_iff] at h1
    obtain ⟨v, h2, ls, h3, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    simp [StepOut.Hits, Op.writes, Access.signal] at hh
    exact ⟨hh.2, bytes_mem h3 hh.1⟩
  all_goals
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
  case mbInit =>
    obtain ⟨v, h2, ls, h3, _, _, _, _, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    simp [StepOut.Hits, Op.writes] at hh
    exact ⟨hh.2, bytes_mem h3 hh.1⟩
  case atom =>
    obtain ⟨v, h2, ls, h3, _, _, _, _, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    simp [StepOut.Hits, Op.writes] at hh
    exact ⟨hh.2, bytes_mem h3 hh.1⟩
  case arrive =>
    obtain ⟨v, h2, ls, h3, _, _, _, _, _, _, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    simp [StepOut.Hits, Op.writes] at hh
    exact ⟨hh.2, bytes_mem h3 hh.1⟩
  case spin =>
    obtain ⟨v, h2, ls, h3, _, _, _, _, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    simp [StepOut.Hits, Op.writes, or_and_right, exists_or] at hh
    exact ⟨hh.2, bytes_mem h3 hh.1⟩
  case waitLoop =>
    obtain ⟨v, h2, ls, h3, _, -, _, -, _, -, _, -, rfl, -⟩ := h1
    cases (hd hv).symm.trans h2
    simp [StepOut.Hits, Op.writes, or_and_right, exists_or] at hh
    exact ⟨hh.2, bytes_mem h3 hh.1⟩
set_option linter.unusedSimpArgs false in
theorem At.hits_still (hp : e.pair = none) (A : At e s i ns r s') (h : r.Hits wr l) (hs : still i = true) :
    (∃ b, l = e.bar b) ∨ e.wg = some l ∨ ∃ μ m, l = e.meet μ m := by
  obtain ⟨s0, told, pick, r0, z, h1, hh, -⟩ := A.hits h
  clear A h
  by_cases hq : ∃ a, i = .prefetchMap a
  · obtain ⟨a, rfl⟩ := hq
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨_, -, _, -, rfl, -⟩ := h1
    simp [StepOut.Hits] at hh
  let e' : Env Nat L := { e with locate := fun _ _ _ => none, multi := [], round := fun _ => e.bar 0, alloc := none }
  have h1 : Instr.step e' s0 told pick i = some (r0, z) := by
    rw [← h1]; cases i <;> simp only [still, Bool.false_eq_true] at hs
    case prefetchMap a => exact (hq ⟨a, rfl⟩).elim
    all_goals rfl
  obtain ⟨hu, pre, sync, post, he, hsy, hpre, hpost⟩ := Warp.instr_fp (env := e') hp h1
  have place {wr : Bool} (h : Warp.Placed e' i wr l) : (∃ b, l = e.bar b) ∨ e.wg = some l ∨ ∃ μ m, l = e.meet μ m := by
    rcases h with ⟨_, _, _, h, _⟩ | h | ⟨_, h⟩ | h | h
    · cases h
    · exact .inl h
    · exact .inl ⟨0, h⟩
    · cases h
    · exact .inr (.inl h)
  have meet {l' : L} {μ m : Nat} (h : l = e.meet μ m) : (∃ b, l = e.bar b) ∨ e.wg = some l ∨ ∃ μ m, l = e.meet μ m := .inr (.inr ⟨μ, m, h⟩)
  have bes {sy la : Bool} {b : Access L Empty .thread} (hb : Warp.Beside (Warp.Placed e' i) e' s0 (i.maskAt e' s0) sy la (.acc b)) (hl : l ∈ b.fp) :
      (∃ b, l = e.bar b) ∨ e.wg = some l ∨ ∃ μ m, l = e.meet μ m := by
    rcases hb with hb | ⟨-, -, hf, -⟩
    · exact place (hb l hl)
    · rw [hf, List.mem_singleton] at hl; exact meet (l' := l) hl
  rcases hh with ⟨st, hst, b, hb, hl, -⟩ | ⟨us, hus, b, hb, hl, -⟩
  · rw [he, List.mem_append, List.mem_append] at hst
    rcases hst with (hst | hst) | hst
    · exact bes (hpre st hst _ hb) hl
    · rcases hsy with rfl | ⟨x, ord, told, rfl⟩
      · cases hst
      · cases ord <;> simp [syncEvs, meetEv] at hst <;> rcases hst with rfl | rfl <;> simp at hb <;> subst hb <;> simp at hl <;> exact meet (l' := l) hl
    · exact bes (hpost st hst _ hb) hl
  · exact place (hu us hus b hb l hl)

end

/-! ## Events -/

variable {S : Launches} {X : Run S}

/-- The step `n` of thread `u` did `e` itself, or gave it to a unit. -/
def Run.From (X : Run S) (e : X.E) (u : Threads S) (n : Nat) : Prop :=
  (∃ k z, X.H.ev e = .own u (u, n) k z) ∨ ∃ i b z, X.H.ev e = .unit i b ∧ X.H.ev i = .own u (u, n) 0 z

theorem Run.From.thread {e : X.E} {u : Threads S} {n : Nat} (h : X.From e u n) : X.H.thOf e = some u := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h, h'⟩ <;> simp [Exec.thOf, *]

theorem Run.hits {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) :
    ∃ (u : Threads S) (n : Nat) (r : Rec) (wr : Bool), X.From e u n ∧ (X.all u)[n]? = some r ∧ (wr = true ↔ X.H.Writes e) ∧ ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ r.Hits wr l' := by
  obtain ⟨name, -, -, hn, -⟩ := X.he
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | own u r j x =>
    cases x with
    | acc b =>
      obtain ⟨n, j', h1, -, h4⟩ := Prog.own_name hn he
      cases h1
      obtain ⟨rc, hr, h5⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
      refine ⟨u, _, rc, b.op.writes, .inl ⟨_, _, he⟩, hr, ?_, fun l hl => ?_⟩
      · simp only [Exec.Writes, Exec.acc?, he]
        cases b with | mk fp op => cases op <;> simp [Op.writes, Op.mapR]
      · unfold Exec.In at hl
        rw [Exec.fp_own he] at hl
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        exact ⟨l', rfl, .inl ⟨st, List.mem_of_getElem? h6, b, List.mem_of_getElem? h7, hl', rfl⟩⟩
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
  | unit i0 b =>
    obtain ⟨u, n, v, j, rc, b0, -, hr, h5, h6, h7⟩ := Prog.unit_name hn he
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
    have h10 : ∃ x, X.H.ev i0 = .own u (u, n) 0 x := by
      have := hn i0
      rw [h6] at this
      simp only [Prog.evAt, Option.map_eq_some_iff] at this
      obtain ⟨x, -, h⟩ := this
      cases h11 : X.H.ev i0 <;> rw [h11] at h <;> cases h
      exact ⟨_, rfl⟩
    obtain ⟨x, h10⟩ := h10
    have hfp : b.fp = b0.fp := congrArg Access.fp h7
    have hop : b.op.writes = b0.op.writes := by
      have h := congrArg (fun a : Access Loc _ .unit => a.op.writes) h7
      simpa using h
    refine ⟨u, n, rc, b.op.writes, .inr ⟨_, _, _, he, h10⟩, hr, ?_, fun l hl => ?_⟩
    · simp only [Exec.Writes, Exec.acc?, he]; simp
    · unfold Exec.In at hl
      rw [Exec.fp_unit he] at hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨l', rfl, .inr ⟨un, List.mem_of_getElem? h8, b0, List.mem_of_getElem? h9, hfp ▸ hl', hop.symm⟩⟩

/-- **Every access is of an item of a leg**, whose record names what it does. -/
theorem Ways.hits (W : Ways X) {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) :
    ∃ (u : Threads S) (j : Nat) (x : Tag × Spot) (it : Item) (r : Rec) (s' : State) (wr : Bool), W.tag u j = some x ∧ it ∈ x.1.log.items ∧ X.From e u (W.base u j + it.o) ∧ (wr = true ↔ X.H.Writes e) ∧
      (it.on = none → At (env ⟨S, u.1⟩ u.2) (W.st u (W.base u j + it.o)) (lines it.pc).2 (it.args.map (Term.eval (W.val u j))) r s') ∧
      ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ r.Hits wr l' := by
  obtain ⟨u, n, r, wr, h1, h2, h3, h4⟩ := X.hits hi hm
  obtain ⟨i, k, z, h5⟩ : ∃ i k z, X.H.ev i = .own u (u, n) k z := by
    rcases h1 with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
    exacts [⟨e, k, z, h⟩, ⟨i, 0, z, h⟩]
  obtain ⟨j, x, hx, it, hit, rfl, his⟩ := W.of_event u h5
  exact ⟨u, j, x, it, r, _, wr, hx, hit, h1, h3, fun ho => his.at_ (W.coded u) ((W.tape u).next h2) ho, h4⟩
end Lachesis.MegaMhc
