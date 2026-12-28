import Kernels.Llama4RoutingNext.Tree
import Kernels.Llama4RoutingNext.Host
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Lines

/-! # One rule for each kind of line -/

namespace Lachesis.Llama4RoutingNext
open Front Flow

abbrev Regs := List (Nat × Nat)

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat}

/-- The premise on the loads: the parameter's return the launch's, and the count of active tokens, in its register on line 15, is `cw`. -/
def Ok (k : KLaunch) (d : KDecoded) (t : Thread k) (cw : Nat) (s : TState Reg) (r : Rec) : Prop :=
  Warp.ParamOk (Warp.paramVal d k) (env k d t) s r ∧ (s.pc = 15 → ∀ v, s.regs 15 = some v → v = cw)

def Knows (s : State) (b : Regs) : Prop := ∀ ⦃x v⦄, b.lookup x = some v → s.regs x = some v

structure At (s : State) (pc m : Nat) (b : Regs) : Prop where
  pc : s.pc = pc
  mt : s.meets = m
  kn : Knows s b

/-- From line `pc`, after `m` meetings and with the registers `b`, the thread follows `T`, in at most `n` steps. -/
def Go (k : KLaunch) (d : KDecoded) (t : Thread k) (cw n pc m : Nat) (b : Regs) (T : Tree) : Prop := ∀ s, At s pc m b → Sim k (env k d t) (Ok k d t cw) n s T

theorem Knows.add {s : State} {b : Regs} (hr : Knows s b) (x v : Nat) : Knows (s.set x v) ((x,v)::b) := by
  intro a n ha
  by_cases he : a = x
  · simpa [List.lookup_cons, TState.set, he] using ha
  simp only [TState.set, he, ↓reduceIte]
  exact hr (by simpa [List.lookup_cons, show (a == x) = false by simpa] using ha)

/-- An operand's value, with the shared window at 0. -/
def opd (b : Regs) : Src Reg → Option Nat
  | .reg r => b.lookup r
  | .imm n => some n
  | .shared n => some n
  | .disp r w j => (b.lookup r).map fun v => ofInt w (v + j)

theorem Knows.opd (h : Setup k d) {s : State} {b : Regs} (hs : Knows s b) {a : Src Reg} {v : Nat} (he : opd b a = some v) : s.val (env k d t) a = some v := by
  cases a with
  | reg => exact hs he
  | imm => exact he
  | shared => simpa [Llama4RoutingNext.opd, TState.val, h.window t] using he
  | disp r w j =>
    cases hr : b.lookup r with
    | none => simp [Llama4RoutingNext.opd, hr] at he
    | some n => simpa [Llama4RoutingNext.opd, hr, TState.val, hs hr] using he

/-- The operands' values. -/
def vals (b : Regs) : List (Src Reg) → Option (List Nat)
  | [] => some []
  | a :: as => match opd b a, vals b as with
    | some n, some ns => some (n :: ns)
    | _, _ => none

theorem Knows.opds (h : Setup k d) {s : State} {b : Regs} (hs : Knows s b) : ∀ {as : List (Src Reg)} {ns : List Nat}, vals b as = some ns → as.mapM (s.val (env k d t)) = some ns
  | [], ns, he => he
  | a :: as, ns, he => by
    unfold vals at he
    split at he
    · rename_i n xs hn hx
      cases he
      simp [hs.opd h hn, Knows.opds h hs hx]
    · cases he

section
variable {n pc m : Nat} {b b' : Regs} {T : Tree} {g : Guard Reg} {i : Instr Reg}

theorem Go.mono {n' : Nat} (h : Go k d t cw n pc m b T) (hn : n ≤ n') : Go k d t cw n' pc m b T := fun s hs => (h s hs).mono hn

/-- Keep some registers. -/
theorem Go.keep (h : Go k d t cw n pc m b' T) (hb : b'.all (fun z => b.lookup z.1 == some z.2) = true) : Go k d t cw n pc m b T := by
  intro s hs
  refine h s ⟨hs.pc, hs.mt, fun x v hx => hs.kn ?_⟩
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp hx
  simpa using (List.all_eq_true.1 hb) (x, v) (by simp)

theorem keeps_nil : ([] : Regs).foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True := trivial

theorem Go.sel (hb : b'.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) (h : Go k d t cw n pc m b' T) : Go k d t cw n pc m b T := by
  intro s hs
  refine h s ⟨hs.pc, hs.mt, fun x v hx => hs.kn ?_⟩
  have : ∀ z ∈ b', b.lookup z.1 = some z.2 := by
    clear h hx
    induction b' with
    | nil => simp
    | cons z b' ih => exact List.forall_mem_cons.2 ⟨hb.1, ih hb.2⟩
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp hx
  exact this (x, v) (by simp)

theorem Go.leave {σ R D T} (h : Go k d t cw n pc m b T) (hl : ∀ f n, R f n → D f n) : Go k d t cw (n + 1) pc m b (.free σ R D T) := fun s hs => .inr (.inl ⟨σ, R, D, T, rfl, hl, h s hs⟩)

/-- A line whose step makes no record. -/
theorem Go.silent {pc' : Nat} (h : Setup k d) (hp : Nat.blt pc 2919 = true) (hc : line pc = (g, i))
    (hg : ∀ s, At s pc m b → g.eval (env k d t) s = some true)
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z → r = ⟨[], []⟩ ∧ z.meets = s.meets ∧ At z pc' m b')
    (cont : Go k d t cw n pc' m b' T) : Go k d t cw (n + 1) pc m b T := by
  intro s hs
  have hl := h.code t hp
  rw [hc, ← hs.pc] at hl
  refine .inr (.inr ⟨(can s hs).valid hl (hg s hs), fun r z hv _ => .inl ?_⟩)
  obtain ⟨rfl, hm, hz⟩ := did s r z hs (took hl (hg s hs) hv)
  exact ⟨⟨rfl, .inl rfl⟩, hm, cont z hz⟩

theorem Go.skip (h : Setup k d) (hp : Nat.blt pc 2919 = true) (hc : line pc = (g, i))
    (hg : ∀ s, At s pc m b → g.eval (env k d t) s = some false) (cont : Go k d t cw n (pc + 1) m b T) : Go k d t cw (n + 1) pc m b T := by
  intro s hs
  have hl := h.code t hp
  rw [hc, ← hs.pc] at hl
  obtain ⟨can, after⟩ := Flow.skip hl (hg s hs)
  refine .inr (.inr ⟨⟨_, _, can⟩, fun r z hv _ => .inl ?_⟩)
  obtain ⟨rfl, rfl⟩ := after r z hv
  exact ⟨⟨rfl, .inl rfl⟩, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.mt, hs.kn⟩⟩

theorem guard_eval {s : State} {r v : Nat} (hs : At s pc m b) (hv : b.lookup r = some v) :
    Guard.eval (env k d t) s (some (r, true)) = some (v != 0) := by simp [Guard.eval, TState.val, hs.kn hv]

theorem alu_can (h : Setup k d) {o : AluOp} {x : Nat} {as : List (Src Reg)} {ns : List Nat} (hs : vals b as = some ns)
    (hl : as.length = o.arity) (hu : o.unspec ns = none) (s) (ha : At s pc m b) : Can (env k d t) s (.alu o x as) :=
  ⟨.all, .all (o.apply ns), ⟨[], []⟩, (s.set x (o.apply ns)).adv, by simp [Instr.step, ha.kn.opds h hs, hl, guard, AluOp.gives, hu]⟩

theorem alu_did (h : Setup k d) {o : AluOp} {x : Nat} {as : List (Src Reg)} {ns : List Nat} (hs : vals b as = some ns)
    (hl : as.length = o.arity) (hu : o.unspec ns = none) (s r z) (ha : At s pc m b) (ht : Took (env k d t) s (.alu o x as) r z) :
    r = ⟨[], []⟩ ∧ z.meets = s.meets ∧ At z (pc + 1) m ((x, o.apply ns) :: b) := by
  obtain ⟨_, _, hc⟩ := ht
  simp [Instr.step, ha.kn.opds h hs, hl, Option.guard_eq_some', Option.bind_eq_some_iff, AluOp.gives, hu] at hc
  obtain ⟨hy, rfl, rfl⟩ := hc
  exact ⟨rfl, rfl, by simp [TState.adv, TState.set, ha.pc], ha.mt, hy ▸ ha.kn.add _ _⟩

theorem Go.alu (h : Setup k d) {o : AluOp} {x : Nat} {as : List (Src Reg)} {ns : List Nat} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .alu o x as)) (hs : vals b as = some ns) (hl : as.length = o.arity) (hu : o.unspec ns = none)
    (cont : ∀ v, v = o.apply ns → Go k d t cw n (pc + 1) m ((x, v) :: b) T) : Go k d t cw (n + 1) pc m b T :=
  .silent h hp hc (fun _ _ => rfl) (alu_can h hs hl hu) (alu_did h hs hl hu) (cont _ rfl)

theorem Go.aluTo (h : Setup k d) {o : AluOp} {x w : Nat} {as : List (Src Reg)} {ns : List Nat} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .alu o x as)) (hs : vals b as = some ns) (hl : as.length = o.arity) (hu : o.unspec ns = none) (hw : o.apply ns = w)
    (cont : Go k d t cw n (pc + 1) m ((x, w) :: b) T) : Go k d t cw (n + 1) pc m b T := .alu h hp hc hs hl hu fun _ hv => hv ▸ hw ▸ cont

theorem Go.aluIf (h : Setup k d) {o : AluOp} {x r w : Nat} {as : List (Src Reg)} {ns : List Nat} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (some (r, true), .alu o x as)) (hr : b.lookup r = some w) (hs : vals b as = some ns) (hl : as.length = o.arity) (hu : o.unspec ns = none)
    (yes : w ≠ 0 → ∀ v, v = o.apply ns → Go k d t cw n (pc + 1) m ((x, v) :: b) T) (no : w = 0 → Go k d t cw n (pc + 1) m b T) : Go k d t cw (n + 1) pc m b T := by
  by_cases hw : w = 0
  · exact .skip h hp hc (fun s ha => by rw [guard_eval ha hr, hw]; rfl) (no hw)
  · exact .silent h hp hc (fun s ha => by rw [guard_eval ha hr]; simp [hw]) (alu_can h hs hl hu) (alu_did h hs hl hu) (yes hw _ rfl)

theorem Go.bra (h : Setup k d) {r w q : Nat} (hp : Nat.blt pc 2919 = true) (hc : line pc = (some (r, true), .bra q)) (hr : b.lookup r = some w)
    (yes : w ≠ 0 → Go k d t cw n q m b T) (no : w = 0 → Go k d t cw n (pc + 1) m b T) : Go k d t cw (n + 1) pc m b T := by
  by_cases hw : w = 0
  · exact .skip h hp hc (fun s ha => by rw [guard_eval ha hr, hw]; rfl) (no hw)
  · refine .silent h hp hc (fun s ha => by rw [guard_eval ha hr]; simp [hw]) (fun s _ => ⟨.all, .all, _, _, rfl⟩) ?_ (yes hw)
    rintro s r z ha ⟨_, _, hc⟩
    cases hc
    exact ⟨rfl, rfl, rfl, ha.mt, ha.kn⟩

theorem Go.jump (h : Setup k d) {q : Nat} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .bra q)) (cont : Go k d t cw n q m b T) : Go k d t cw (n + 1) pc m b T := by
  refine .silent h hp hc (fun _ _ => rfl) (fun s _ => ⟨.all, .all, _, _, rfl⟩) ?_ cont
  rintro s r z ha ⟨_, _, hc⟩
  cases hc
  exact ⟨rfl, rfl, rfl, ha.mt, ha.kn⟩

theorem Go.unpack (h : Setup k d) {x y v : Nat} {a : Src Reg} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .unpack 32 [x, y] a)) (ha : opd b a = some v)
    (cont : Go k d t cw n (pc + 1) m ((y, bits v 32 32) :: (x, bits v 0 32) :: b) T) : Go k d t cw (n + 1) pc m b T := by
  refine .silent h hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, ⟨[], []⟩, ((s.set x (bits v 0 32)).set y (bits v 32 32)).adv, by rw [Instr.step, hs.kn.opd h ha]; rfl⟩) ?_ cont
  rintro s r z hs ⟨_, _, hc⟩
  rw [Instr.step, hs.kn.opd h ha] at hc; cases hc
  exact ⟨rfl, rfl, by simp [TState.adv, TState.set, hs.pc], hs.mt, (hs.kn.add _ _).add _ _⟩

/-! ## Records -/

/-- A line that makes a record. -/
theorem Go.record (h : Setup k d) (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, i))
    (can : ∀ s, At s pc m b → ∃ r z, Valid (env k d t) s r z)
    (did : ∀ s r z, At s pc m b → Valid (env k d t) s r z → Ok k d t cw s r →
      (Quiet k r ∧ z.meets = s.meets ∧ Sim k (env k d t) (Ok k d t cw) n z T) ∨
      (∃ σ R D D' k', T = .free σ R D k' ∧ Stores R r ∧ (∀ f n, D' f n → D f n ∨ Stored r f n) ∧ z.meets = s.meets ∧ Sim k (env k d t) (Ok k d t cw) n z (.free σ R D' k')) ∨
      ∃ σ a k' ans, T = .act σ a k' ∧ Did (env k d t) s.meets a ans r ∧ z.meets = s.meets + a.meets ∧ Sim k (env k d t) (Ok k d t cw) n z (k' ans)) :
    Go k d t cw (n + 1) pc m b T := fun s hs => .inr (.inr ⟨can s hs, fun r z hv ho => (did s r z hs hv ho).imp_right (.imp_right .inl)⟩)

theorem fetch (h : Setup k d) {s : State} (hs : At s pc m b) (hp : Nat.blt pc 2919 = true) (hc : line pc = (g, i)) : (env k d t).code[s.pc]? = some (g, i) := by
  have := h.code t hp
  rwa [hc, ← hs.pc] at this

theorem ParamOk.value {ds : List Reg} {s : State} {r : Rec} {w j v addr : Nat} {a : Src Reg} {u : Val} (ho : Ok k d t cw s r)
    (hc : (env k d t).code[s.pc]? = some (none, .ld .weak (.sp .param) w ds a)) (hw : 0 < w)
    (ha : s.val (env k d t) a = some addr) (hr : Warp.ReadAt r j u) (hv : Loaded w u v) : v = Warp.paramVal d k w addr j := by
  obtain ⟨x, z, ha', rfl, hz⟩ := ho.1 _ _ _ _ _ hc hw.ne' _ _ hr
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact Eq.trans hv hz

/-- One field of the parameter. -/
theorem Go.arg (h : Setup k d) (off : Nat) {w x addr : Nat} {a : Src Reg} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x] a))
    (ha : opd b a = some addr) (haddr : addr = 262144 + off) (hs : (0 < w ∧ 8 % (w * 1) = 0 ∧ off % (w * 1) = 0 ∧ off + w * 1 ≤ 200))
    (cont : Go k d t cw n (pc + 1) m ((x, par k off w) :: b) T) : Go k d t cw (n + 1) pc m b T := by
  subst haddr
  obtain ⟨fps, he, hlen, ht, hv⟩ := h.field_elems t hs.1 Nat.one_pos hs.2.1 hs.2.2.1 hs.2.2.2
  obtain ⟨fp, rfl⟩ := List.length_eq_one_iff.mp hlen
  refine .record h hp hc (fun s hs => progress_ld (fetch h hs hp hc) (hs.kn.opd h ha) (by simp [he])) ?_
  intro s r z hs' hval ho
  have hl := fetch h (t := t) hs' hp hc
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv hl hval
  rw [TState.num_of_val (hs'.kn.opd h ha), List.length_singleton, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u, v⟩, _ | _⟩ <;> simp at hcs
  have e0 := ParamOk.value ho hl hs.1 (hs'.kn.opd h ha) (j := 0) ⟨_, _, rfl⟩ (hload (u, v) (.head _))
  rw [hv 0 Nat.one_pos] at e0
  simp only [Nat.zero_mul, Nat.add_zero] at e0
  refine .inl ⟨⟨rfl, .inr ⟨_, rfl, ?_⟩⟩, rfl, cont _ ⟨by simp [TState.adv, TState.set, hs'.pc], hs'.mt, ?_⟩⟩
  · intro x hx; obtain rfl := List.mem_singleton.1 hx; exact ht _ (.head _)
  · rw [← e0]; exact hs'.kn.add _ _

/-- The load of the count of active tokens, which may return any number, -/
theorem Go.count (h : Setup k d) {x addr : Nat} {a : Src Reg} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .ldNc 4 [x] a)) (ha : opd b a = some addr)
    (h0 : Arr.live.addr k ≠ 0) (he : (env k d t).bytes (.sp .global) 4 4 addr = some (word k .live 0))
    (cont : ∀ v, Go k d t cw n (pc + 1) m ((x, v) :: b) T) : Go k d t cw (n + 1) pc m b T := by
  refine .record h hp hc (fun s hs => progress_ldNc (fetch h hs hp hc) (hs.kn.opd h ha) (by simp [Env.elems_one, he])) ?_
  intro s r z hs hval _
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldNc (fetch h hs hp hc) hval
  rw [TState.num_of_val (hs.kn.opd h ha), List.length_singleton, Env.elems_one, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u, v⟩, _ | _⟩ <;> simp at hcs
  refine .inl ⟨⟨rfl, .inr ⟨_, rfl, ?_⟩⟩, rfl, cont v _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.mt, hs.kn.add _ _⟩⟩
  intro x hx; obtain rfl := List.mem_singleton.1 hx; exact ⟨h0, rfl⟩

/-- is what it is, on the next line. -/
theorem Go.counted (h : Setup k d) {o : AluOp} {x v : Nat} {as : List (Src Reg)} {ns : List Nat} (hc : line 15 = (none, .alu o x as)) (hs : vals ((15, v) :: b) as = some ns) (hl : as.length = o.arity)
    (hu : o.unspec ns = none) (cont : v = cw → Go k d t cw n 16 m ((x, o.apply ns) :: (15, v) :: b) T) : Go k d t cw (n + 1) 15 m ((15, v) :: b) T := by
  intro s ha
  have hf := h.code t (i := 15) rfl
  rw [hc, ← ha.pc] at hf
  refine .inr (.inr ⟨(alu_can h hs hl hu s ha).valid hf rfl, fun r z hv ho => .inl ?_⟩)
  obtain ⟨rfl, hm, hz⟩ := alu_did h hs hl hu s r z ha (took hf rfl hv)
  exact ⟨⟨rfl, .inl rfl⟩, hm, cont (ho.2 ha.pc v (ha.kn rfl)) z hz⟩

/-- Two neighboring fields. -/
theorem Go.arg2 (h : Setup k d) (off : Nat) {w x y addr : Nat} {a : Src Reg} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x, y] a))
    (ha : opd b a = some addr) (haddr : addr = 262144 + off) (hs : (0 < w ∧ 8 % (w * 2) = 0 ∧ off % (w * 2) = 0 ∧ off + w * 2 ≤ 200))
    (cont : Go k d t cw n (pc + 1) m ((y, par k (off + w) w) :: (x, par k off w) :: b) T) : Go k d t cw (n + 1) pc m b T := by
  subst haddr
  obtain ⟨fps, he, hlen, ht, hv⟩ := h.field_elems t hs.1 Nat.two_pos hs.2.1 hs.2.2.1 hs.2.2.2
  rcases fps with _ | ⟨fp, _ | ⟨fp', _ | _⟩⟩ <;> simp at hlen
  refine .record h hp hc (fun s hs => progress_ld (fetch h hs hp hc) (hs.kn.opd h ha) (by simp [he])) ?_
  intro s r z hs' hval ho
  have hl := fetch h (t := t) hs' hp hc
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv hl hval
  rw [TState.num_of_val (hs'.kn.opd h ha)] at hfs
  rw [show [x, y].length = 2 from rfl, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u, v⟩, _ | ⟨⟨u', v'⟩, _ | _⟩⟩ <;> simp at hcs
  have e0 := ParamOk.value ho hl hs.1 (hs'.kn.opd h ha) (j := 0) ⟨_, _, rfl⟩ (hload (u, v) (.head _))
  have e1 := ParamOk.value ho hl hs.1 (hs'.kn.opd h ha) (j := 1) ⟨_, _, rfl⟩ (hload (u', v') (.tail _ (.head _)))
  rw [hv 0 (by decide)] at e0
  rw [hv 1 (by decide)] at e1
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at e0 e1
  refine .inl ⟨⟨rfl, .inr ⟨_, rfl, ?_⟩⟩, rfl, cont _ ⟨by simp [TState.adv, TState.set, hs'.pc], hs'.mt, ?_⟩⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ht _ (.head _)
    · obtain rfl := List.mem_singleton.1 hx; exact ht _ (.tail _ (.head _))
  · rw [← e0, ← e1]; exact (hs'.kn.add _ _).add _ _

/-- A load the tree asks for. -/
theorem Go.ld (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {w x addr : Nat} {a : Src Reg} {fp : Fp} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .ld .weak sp w [x] a)) (ha : opd b a = some addr) (he : (env k d t).bytes sp w w addr = some fp)
    (cont : ∀ v, Go k d t cw n (pc + 1) m ((x, v) :: b) (K [v])) : Go k d t cw (n + 1) pc m b (.act σ (.ld w [fp]) K) := by
  refine .record h hp hc (fun s hs => progress_ld (fetch h hs hp hc) (hs.kn.opd h ha) (by simp [Env.elems_one, he])) ?_
  intro s r z hs hval _
  obtain ⟨l, u, v, rfl, hf, hrd, rfl⟩ := valid_ld (fetch h hs hp hc) hval
  rw [TState.num_of_val (hs.kn.opd h ha), he] at hf
  cases hf
  refine .inr (.inr ⟨σ, _, K, [v], rfl, ?_, by simp [Act.meets, TState.adv, TState.set], cont v _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.mt, hs.kn.add _ _⟩⟩)
  exact Did.ld (cs := [(u, v)]) rfl (by simpa using hrd)

theorem Go.ld4 (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {w x0 x1 x2 x3 addr : Nat} {a : Src Reg} {f0 f1 f2 f3 : Fp} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .ld .weak sp w [x0, x1, x2, x3] a)) (ha : opd b a = some addr) (he : (env k d t).elems sp w 4 addr = some [f0, f1, f2, f3])
    (cont : ∀ v0 v1 v2 v3, Go k d t cw n (pc + 1) m ((x3, v3) :: (x2, v2) :: (x1, v1) :: (x0, v0) :: b) (K [v0, v1, v2, v3])) :
    Go k d t cw (n + 1) pc m b (.act σ (.ld w [f0, f1, f2, f3]) K) := by
  refine .record h hp hc (fun s hs => progress_ld (fetch h hs hp hc) (hs.kn.opd h ha) (by simp [he])) ?_
  intro s r z hs hval _
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv (fetch h hs hp hc) hval
  rw [TState.num_of_val (hs.kn.opd h ha), show [x0, x1, x2, x3].length = 4 from rfl, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u0, v0⟩, _ | ⟨⟨u1, v1⟩, _ | ⟨⟨u2, v2⟩, _ | ⟨⟨u3, v3⟩, _ | _⟩⟩⟩⟩ <;> simp at hcs
  refine .inr (.inr ⟨σ, _, K, [v0, v1, v2, v3], rfl, ?_, by simp [Act.meets, TState.adv, TState.set], cont v0 v1 v2 v3 _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.mt, ?_⟩⟩)
  · exact Did.ld (cs := [(u0, v0), (u1, v1), (u2, v2), (u3, v3)]) rfl hload
  · exact (((hs.kn.add _ _).add _ _).add _ _).add _ _

theorem Go.st (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {x' v addr : Nat} {a x : Src Reg} {fp : Fp} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .st .weak sp 4 a [x])) (ha : opd b a = some addr) (hx : opd b x = some v) (he : (env k d t).bytes sp 4 4 addr = some fp)
    (hv : v % 2 ^ 32 = x') (cont : Go k d t cw n (pc + 1) m b (K [])) : Go k d t cw (n + 1) pc m b (.act σ (.st fp x') K) := by
  refine .record h hp hc (fun s hs => progress_st (fetch h hs hp hc) (hs.kn.opd h ha) (by simp [Env.elems_one, he]) (vs := [v]) (by simp [hs.kn.opd h hx])) ?_
  intro s r z hs hval _
  obtain ⟨l, rfl, hf, rfl⟩ := valid_st (fetch h hs hp hc) hval
  rw [TState.num_of_val (hs.kn.opd h ha), he] at hf
  cases hf
  rw [TState.num_of_val (hs.kn.opd h hx)]
  refine .inr (.inr ⟨σ, _, K, [], rfl, ?_, by simp [Act.meets, TState.adv], cont _ ⟨by simp [TState.adv, hs.pc], hs.mt, hs.kn⟩⟩)
  subst hv; exact Did.st

/-- A store of words of a region, which are then among those written. -/
theorem Go.stFree (h : Setup k d) {σ : Nat} {R D D' : Words} {sp : Win} {addr : Nat} {a : Src Reg} {xs : List (Src Reg)} {fps : List Fp} {vs : List Nat} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .st .weak sp 4 a xs)) (ha : opd b a = some addr) (hx : vals b xs = some vs) (he : (env k d t).elems sp 4 xs.length addr = some fps)
    (hR : ∀ z ∈ fps.zip vs, R z.1 (z.2 % 2 ^ 32)) (hD : ∀ f u, D' f u → D f u ∨ ∃ z ∈ fps.zip vs, f = z.1 ∧ u = z.2 % 2 ^ 32) (cont : Go k d t cw n (pc + 1) m b (.free σ R D' T)) : Go k d t cw (n + 1) pc m b (.free σ R D T) := by
  refine .record h hp hc (fun s hs => progress_st (fetch h hs hp hc) (hs.kn.opd h ha) (by simp [he]) (hs.kn.opds h hx)) ?_
  intro s r z hs hval _
  obtain ⟨ls, ns, hf, hns, rfl, rfl⟩ := valid_stv (fetch h hs hp hc) hval
  rw [TState.num_of_val (hs.kn.opd h ha), he] at hf
  cases hf
  obtain rfl : ns = vs := Option.some.inj (hns.symm.trans (hs.kn.opds h hx))
  refine .inr (.inl ⟨σ, R, D, D', T, rfl, ⟨rfl, _, rfl, ?_⟩, ?_, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.mt, hs.kn⟩⟩)
  · intro x hx
    obtain ⟨⟨l, n⟩, hm, rfl⟩ := List.mem_map.1 hx
    exact ⟨l, _, rfl, hR _ hm⟩
  · intro f u hu
    refine (hD f u hu).imp_right fun ⟨z, hz, h1, h2⟩ => ?_
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hz
    exact ⟨j, by simp [hj, h1, h2]⟩

theorem Go.atom (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {x v y addr : Nat} {a c : Src Reg} {fp : Fp} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .atom (.strong (.relaxed, .relaxed) .gpu) sp 4 (.alu (.add 32)) x a [c])) (ha : opd b a = some addr) (hx : opd b c = some v)
    (he : (env k d t).bytes sp 4 4 addr = some fp) (hy : v % 2 ^ 32 = y)
    (cont : ∀ v, Go k d t cw n (pc + 1) m ((x, v) :: b) (K [v])) : Go k d t cw (n + 1) pc m b (.act σ (.atom fp y) K) := by
  subst hy
  refine .record h hp hc (fun s hs => (show Can _ _ _ from ⟨.all, .all, ?_⟩).valid (fetch h hs hp hc) rfl) ?_
  · simp [Instr.step, hs.kn.opd h ha, hs.kn.opd h hx, he, AtomOp.arity, AluOp.arity]
  intro s r z hs hval _
  obtain ⟨_, _, hr⟩ := took (fetch h hs hp hc) rfl hval
  simp [Instr.step, hs.kn.opd h ha, hs.kn.opd h hx, he, AtomOp.arity, AluOp.arity, Option.guard_eq_some', Option.bind_eq_some_iff] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact .inr (.inr ⟨σ, _, K, [_], rfl, Did.atom (Val.loads ..), by simp [Act.meets, TState.adv, TState.set], cont _ _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.mt, hs.kn.add _ _⟩⟩)

theorem Go.fence (h : Setup k d) {o s'} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .fence (.thread o s'))) (cont : Go k d t cw n (pc + 1) m b T) : Go k d t cw (n + 1) pc m b T := by
  refine .record h hp hc (fun s hs => (show Can _ _ _ from ⟨.all, .all, _, _, rfl⟩).valid (fetch h hs hp hc) rfl) ?_
  intro s r z hs hval _
  obtain ⟨_, _, hr⟩ := took (fetch h hs hp hc) rfl hval
  cases hr
  exact .inl ⟨⟨rfl, .inr ⟨_, rfl, by simp [QuietEv]⟩⟩, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.mt, hs.kn⟩⟩

theorem Go.exit (h : Setup k d) (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .exit)) : Go k d t cw (n + 2) pc m b .done := by
  refine .record h hp hc (fun s hs => (show Can _ _ _ from ⟨.all, .all, _, _, rfl⟩).valid (fetch h hs hp hc) rfl) ?_
  intro s r z hs hval _
  obtain ⟨_, _, hr⟩ := took (fetch h hs hp hc) rfl hval
  cases hr
  exact .inl ⟨⟨rfl, .inr ⟨_, rfl, by simp [QuietEv]⟩⟩, rfl, .inl ⟨rfl, by simp [Exited]⟩⟩

/-! ## Meetings -/

theorem all_false {ins : Offers} {p : Offer → Bool} (h : ins.all p = false) : ∃ q o, ins q = some o ∧ p o = false := by
  by_contra hn
  push Not at hn
  have : ins.all p = true := by
    simp only [Offers.all, List.all_eq_true]
    intro q _
    cases hq : ins q with
    | none => rfl
    | some o => have := hn q o hq; simpa using this
  rw [this] at h; cases h

theorem Go.meeting (h : Setup k d) {i : Instr Reg} {σ : Nat} {a : Act} {K : List Nat → Tree} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, i))
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z →
      (∃ ans, Did (env k d t) m a ans r ∧ z.meets = m + a.meets ∧ Sim k (env k d t) (Ok k d t cw) n z (K ans)) ∨
      Failed (env k d t) m a r) : Go k d t cw (n + 1) pc m b (.act σ a K) := by
  intro s hs
  refine .inr (.inr ⟨(can s hs).valid (fetch h hs hp hc) rfl, fun r z hv _ => ?_⟩)
  rcases did s r z hs (took (fetch h hs hp hc) rfl hv) with ⟨ans, hd, hm, hk⟩ | hf
  · exact .inr (.inr (.inl ⟨σ, a, K, ans, rfl, hs.mt.symm ▸ hd, hs.mt.symm ▸ hm, hk⟩))
  · exact .inr (.inr (.inr ⟨σ, a, K, rfl, hs.mt.symm ▸ hf⟩))

theorem Go.shfl (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {md : ShflMode} {x p v bv cv j arg : Nat} {ok : Bool} {src : Fin 32} {a y z' mk : Src Reg} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .shfl md x p a y z' mk)) (hk : opd b mk = some 4294967295) (ha : opd b a = some v) (hb : opd b y = some bv) (hz : opd b z' = some cv)
    (hsrc : shflSrc md (t.2.val % 32) bv cv = (j, ok)) (hj : j % 32 = src.val) (harg : v % 2 ^ 32 = arg)
    (cont : ∀ w, Go k d t cw n (pc + 1) (m + 1) ((p, if ok then 1 else 0) :: (x, w) :: b) (K [w])) : Go k d t cw (n + 1) pc m b (.act σ (.shfl pc arg src) K) := by
  subst harg
  have hsrc : ∀ s : State, shflSrc md (env k d t).lane bv cv = (j, ok) := fun _ => hsrc
  refine .meeting h hp hc (fun s hs => ⟨.all, .all, ?_⟩) ?_
  · simp only [Instr.step, hs.kn.opd h ha, hs.kn.opd h hb, hs.kn.opd h hz, hsrc s, Option.bind_eq_bind, Option.bind_some, meetStep, Instr.mask, hs.kn.opd h hk]
    simp only [guard, show 4294967295 % 2 ^ 32 = full from rfl, full_names, ↓reduceIte, Option.pure_def, Option.bind_some]
    exact ⟨_, _, rfl⟩
  rintro s r z hs ⟨told, pick, hr⟩
  simp only [Instr.step, hs.kn.opd h ha, hs.kn.opd h hb, hs.kn.opd h hz, hsrc s, Option.bind_eq_bind, Option.bind_some, meetStep, Instr.mask, hs.kn.opd h hk] at hr
  simp only [guard, show 4294967295 % 2 ^ 32 = full from rfl, full_names, ↓reduceIte, Bool.and_true, Option.pure_def, Option.bind_some, Option.some.injEq] at hr
  have hq : (⟨j % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = src := Fin.ext hj
  rw [hq] at hr
  cases hn : MeetOk s told.ins with
  | true =>
    cases ho : told.ins src with
    | none =>
      simp only [hn, ho, ↓reduceIte, Option.map_none, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have := Failed.lone (e := env k d t) (m := m) (site := pc) (arg := v % 2 ^ 32) ho
      exact .inr (by simpa [meetRec, syncEvs, meetEv, hs.pc, hs.mt] using this)
    | some o =>
      simp only [hn, ho, ↓reduceIte, Option.map_some, Option.isSome_some, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine .inl ⟨[o.arg], ?_, by simp [hs.mt, Act.meets], cont o.arg _ ⟨by simp [TState.adv, TState.set, hs.pc], by simp [hs.mt], ?_⟩⟩
      · have := Did.shfl (e := env k d t) (m := m) (site := pc) (arg := v % 2 ^ 32) ho
        simpa [meetRec, syncEvs, meetEv, hs.pc, hs.mt] using this
      · exact (hs.kn.add _ _).add _ _
  | false =>
    simp only [hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨q, o, hq, ho⟩ := all_false hn
    have := Failed.off (e := env k d t) (m := m) (a := .shfl pc (v % 2 ^ 32) src) (arg := v % 2 ^ 32) rfl hq (.inl (by simpa [hs.pc] using ho)) ⟨by rintro _ _ _ ⟨⟩; rfl, by simp⟩
    exact .inr (by simpa [meetEv, StepOut.fail, hs.pc, hs.mt] using this)

theorem Go.elect (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {x p : Nat} (hp : Nat.blt pc 2919 = true) (h1 : ∃ y, opd b y = some 4294967295 ∧
    line pc = (none, .elect x p y))
    (cont : Go k d t cw n (pc + 1) (m + 1) ((p, if k.leader t.1 (t.2 / 32) full % 32 = t.2 % 32 then 1 else 0) :: (x, k.leader t.1 (t.2 / 32) full % 32) :: b) (K [])) : Go k d t cw (n + 1) pc m b (.act σ (.elect pc) K) := by
  obtain ⟨y, hy, hc⟩ := h1
  have led := KLaunch.env_elected k d t.1 (t := t.2) (by have := h.nthreads; have := t.2.isLt; omega)
  have me : (Fin.ofNat 32 (k.leader t.1 (t.2 / 32) full) = (env k d t).lane) = (k.leader t.1 (t.2 / 32) full % 32 = t.2 % 32) := propext Fin.ext_iff
  refine .meeting h hp hc (fun s hs => ⟨.all, .all, ?_⟩) ?_
  · simp only [Instr.step, Option.bind_eq_bind, meetStep, Instr.mask, Option.bind_some, hs.kn.opd h hy, show 4294967295 % 2 ^ 32 = full from rfl, show (env k d t).elected full = _ from led, guard, full_names, ↓reduceIte, Option.pure_def]
    exact ⟨_, _, rfl⟩
  rintro s r z hs ⟨told, pick, hr⟩
  simp only [Instr.step, Option.bind_eq_bind, meetStep, Instr.mask, Option.bind_some, hs.kn.opd h hy, show 4294967295 % 2 ^ 32 = full from rfl, show (env k d t).elected full = _ from led, me] at hr
  simp only [guard, full_names, ↓reduceIte, Bool.and_true, Option.pure_def, Option.bind_some, Option.some.injEq] at hr
  cases hn : MeetOk s told.ins with
  | true =>
    simp only [hn, ↓reduceIte, Option.isSome_some, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine .inl ⟨[], ?_, by simp [hs.mt, Act.meets], cont _ ⟨by simp [TState.adv, TState.set, hs.pc], by simp [hs.mt], (hs.kn.add _ _).add _ _⟩⟩
    simpa [meetRec, syncEvs, meetEv, hs.pc, hs.mt] using Did.elect (e := env k d t) (m := m) (site := pc) (told := told)
  | false =>
    simp only [hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨q, o, hq, ho⟩ := all_false hn
    have := Failed.off (e := env k d t) (m := m) (a := .elect pc) (arg := 0) rfl hq (.inl (by simpa [hs.pc] using ho)) ⟨by simp, by simp⟩
    exact .inr (by simpa [meetEv, StepOut.fail, hs.pc, hs.mt] using this)

theorem Go.bar (h : Setup k d) {σ : Nat} {K : List Nat → Tree} (hp : Nat.blt pc 2919 = true)
    (hc : line pc = (none, .bar (.imm 0) (.imm 0) .sync)) (cont : Go k d t cw n (pc + 1) (m + 1) b (K [])) : Go k d t cw (n + 1) pc m b (.act σ (.bar pc) K) := by
  refine .meeting h hp hc (fun s hs => ?_) ?_
  · obtain ⟨r, z, hv⟩ : ∃ r z, Valid (env k d t) s r z := ⟨_, _, bar_valid (ins := fun _ => none) (fetch h hs hp hc) hs.pc hs.mt (by rfl) (by rfl) (.num 0) (.num 0) (.num 0) (.num 0)⟩
    obtain ⟨told, pick, hc⟩ := took (fetch h hs hp hc) rfl hv
    exact ⟨told, pick, r, z, hc⟩
  rintro s r z hs ⟨_, _, hr⟩
  have hv := valid_of (fetch h hs hp hc) hr
  rcases barSync_step (fetch h hs hp hc) hs.mt hv with ⟨ins, u0, w0, u, w, -, rfl, rfl⟩ | ⟨ins, hi, rfl, rfl⟩
  · refine .inl ⟨[], ?_, by simp [TState.adv, hs.mt, Act.meets], cont _ ⟨by simp [TState.adv, hs.pc], by simp [TState.adv, hs.mt], hs.kn⟩⟩
    rw [hs.pc]; exact Did.bar
  · right
    rw [Bool.and_eq_false_iff] at hi
    rw [hs.pc] at hi ⊢
    rcases hi with hi | hi <;> obtain ⟨q, o, hq, ho⟩ := all_false hi
    · exact Failed.off (a := .bar pc) (b := true) rfl hq (.inl (by simpa [hs.pc] using ho)) ⟨by simp, by simp⟩
    · simpa [badRec, hs.pc] using Failed.off (e := env k d t) (m := m) (a := .bar pc) (arg := 0) rfl hq (.inr ⟨rfl, by simpa using ho⟩) ⟨by simp, by simp⟩

end

end Lachesis.Llama4RoutingNext
