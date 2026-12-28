import Kernels.TopK.Tree
import Kernels.TopK.Half
import Proofs.Kit.Flow.Silent
import Proofs.Kit.AluTotal

/-! # One rule for each kind of line -/

namespace Lachesis.TopK
open Front Flow

abbrev Regs := List (Nat × Nat)

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The premise on the parameter's loads. -/
abbrev Ok (k : KLaunch) (d : KDecoded) (t : Thread k) := Warp.ParamOk (Warp.paramVal d k) (env k d t)

/-- Where the thread's block's part of the shared window begins. -/
def win (k : KLaunch) (t : Thread k) : Nat := rk k t.1 * W24

def Knows (s : State) (b : Regs) : Prop := ∀ ⦃x v⦄, b.lookup x = some v → s.regs x = some v

structure At (s : State) (pc : Nat) (b : Regs) : Prop where
  pc : s.pc = pc
  kn : Knows s b

/-- From line `pc`, with the registers `b`, the thread follows `T` for `l` steps, with at most `n` quiet records before the next node. -/
def Go (k : KLaunch) (d : KDecoded) (t : Thread k) (l n pc : Nat) (b : Regs) (T : Tree) : Prop := ∀ s, At s pc b → Sim (env k d t) (Ok k d t) l n s T

theorem Knows.add {s : State} {b : Regs} (hr : Knows s b) (x v : Nat) : Knows (s.set x v) ((x,v)::b) := by
  intro a n ha
  by_cases he : a = x
  · simpa [List.lookup_cons, TState.set, he] using ha
  simp only [TState.set, he, ↓reduceIte]
  exact hr (by simpa [List.lookup_cons, show (a == x) = false by simpa] using ha)

/-- An address with a displacement. -/
abbrev dis (w v : Nat) (j : Int) : Nat := ofInt w (v + j)

/-- An operand's value, with the shared window at `w`. -/
def opd (w : Nat) (b : Regs) : Src Reg → Option Nat
  | .reg r => b.lookup r
  | .imm n => some n
  | .shared n => some (w + n)
  | .disp r w j => (b.lookup r).map fun v => ofInt w (v + j)

theorem Knows.opd (h : Setup k d) {s : State} {b : Regs} (hs : Knows s b) {a : Src Reg} {v : Nat} (he : opd (win k t) b a = some v) : s.val (env k d t) a = some v := by
  cases a with
  | reg => exact hs he
  | imm => exact he
  | shared => simpa [TopK.opd, TState.val, h.window t, win] using he
  | disp r w j =>
    cases hr : b.lookup r with
    | none => simp [TopK.opd, hr] at he
    | some n => simpa [TopK.opd, hr, TState.val, hs hr] using he

/-- The operands' values. -/
def vals (w : Nat) (b : Regs) : List (Src Reg) → Option (List Nat)
  | [] => some []
  | a :: as => match opd w b a, vals w b as with
    | some n, some ns => some (n :: ns)
    | _, _ => none

theorem Knows.opds (h : Setup k d) {s : State} {b : Regs} (hs : Knows s b) : ∀ {as : List (Src Reg)} {ns : List Nat}, vals (win k t) b as = some ns → as.mapM (s.val (env k d t)) = some ns
  | [], ns, he => he
  | a :: as, ns, he => by
    unfold vals at he
    split at he
    · rename_i n xs hn hx
      cases he
      simp [hs.opd h hn, Knows.opds h hs hx]
    · cases he

theorem Knows.isSet (h : Setup k d) {s : State} {b : Regs} (hs : Knows s b) {a : Src Reg} {v : Nat} (he : TopK.opd (win k t) b a = some v) : (s.val (env k d t) a).isSome := by rw [hs.opd h he]; rfl
theorem Knows.sets (h : Setup k d) {s : State} {b : Regs} (hs : Knows s b) : ∀ {as : List (Src Reg)} {ns : List Nat}, vals (win k t) b as = some ns → ∀ a ∈ as, (s.val (env k d t) a).isSome
  | [], ns, he, _, h => by cases h
  | a :: as, ns, he, a', ha => by
    unfold vals at he
    split at he
    · rename_i n xs hn hx
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hs.isSet h hn
      · exact Knows.sets h hs hx a' ha
    · cases he

/-- The registers after a load of `ds`: answer `i` on is in `a`. -/
def putAll : List Nat → Nat → List Nat → Regs → Regs
  | [], _, _, b => b
  | x :: ds, i, a, b => putAll ds (i + 1) a ((x, a.getD i 0) :: b)

theorem Knows.put : ∀ {ds : List Nat} {cs : List (Val × Nat)} {s : State} {pre : List Nat} {b : Regs}, cs.length = ds.length → Knows s b →
    Knows ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s) (putAll ds pre.length (pre ++ cs.map (·.2)) b)
  | [], [], s, pre, b, _, h => h
  | x :: ds, c :: cs, s, pre, b, hl, h => by
    have := Knows.put (ds := ds) (cs := cs) (s := s.set x c.2) (pre := pre ++ [c.2]) (b := (x, c.2) :: b) (by simpa using hl) (h.add _ _)
    simpa [putAll] using this
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

theorem Knows.putNot {z : State} : ∀ {ds : List Nat} {pre : List Nat} {b : Regs}, (∀ x ∈ ds, (z.regs x).isSome) → (∀ x v, b.lookup x = some v → x ∈ ds ∨ z.regs x = some v) →
    Knows z (putAll ds pre.length (pre ++ ds.map fun x => (z.regs x).getD 0) b)
  | [], pre, b, _, h => fun x v hx => (h x v hx).resolve_left (by simp)
  | x :: ds, pre, b, hd, h => by
    have := Knows.putNot (z := z) (ds := ds) (pre := pre ++ [(z.regs x).getD 0]) (b := (x, (z.regs x).getD 0) :: b) (fun y hy => hd y (.tail _ hy)) (fun y v hy => by
      rw [List.lookup_cons] at hy
      by_cases he : y = x
      · subst he
        simp only [beq_self_eq_true, Option.some.injEq] at hy
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hd y (.head _))
        right; rw [← hy, hu]; rfl
      · rw [show (y == x) = false by simpa] at hy
        rcases h y v hy with h | h
        · exact .inl ((List.mem_cons.1 h).resolve_left he)
        · exact .inr h)
    simpa [putAll] using this

section
variable {n pc : Nat} {l : Nat} {b b' : Regs} {T : Tree} {g : Guard Reg} {i : Instr Reg}

theorem Go.mono {n' : Nat} (h : Go k d t l n pc b T) (hn : n ≤ n') : Go k d t l n' pc b T := fun s hs => (h s hs).up hn

theorem Go.dn (h : Go k d t l n pc b T) : Go k d t (l - 1) n pc b T := fun s hs => (h s hs).low (Nat.sub_le _ _)

/-- Keep some registers. -/
theorem Go.sel (hb : b'.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) (h : Go k d t l n pc b' T) : Go k d t l n pc b T := by
  intro s hs
  refine h s ⟨hs.pc, fun x v hx => hs.kn ?_⟩
  have : ∀ z ∈ b', b.lookup z.1 = some z.2 := by
    clear h hx
    induction b' with
    | nil => simp
    | cons z b' ih => exact List.forall_mem_cons.2 ⟨hb.1, ih hb.2⟩
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp hx
  exact this (x, v) (by simp)

theorem fetch (h : Setup k d) {s : State} (hs : At s pc b) (hp : used pc = true) (hc : line pc = (g, i)) : (env k d t).code[s.pc]? = some (g, i) := by
  have := h.code t hp
  rwa [hc, ← hs.pc] at this

theorem At.live (h : Setup k d) {s : State} (hs : At s pc b) (hp : used pc = true) : ¬Exited (env k d t) s := by
  unfold Exited; rw [fetch (g := (line pc).1) (i := (line pc).2) h hs hp rfl]; simp

theorem guard_eval {s : State} {r v : Nat} (hs : At s pc b) (hv : b.lookup r = some v) (y : Bool) :
    Guard.eval (env k d t) s (some (r, y)) = some ((v != 0) == y) := by simp [Guard.eval, TState.val, hs.kn hv]

/-- A line with a step does not fail. -/
theorem valid_next {s z : State} {r : Rec} (hv : Next (env k d t) s r z) (can : ∃ r z, Valid (env k d t) s r z) : Valid (env k d t) s r z :=
  hv.resolve_right fun hf => let ⟨_, _, hv⟩ := can; hf.noStep.2 _ _ hv

/-- A line whose step makes no record. -/
theorem Go.silent {pc' : Nat} (h : Setup k d) (hp : used pc = true) (hc : line pc = (g, i))
    (hg : ∀ s, At s pc b → g.eval (env k d t) s = some true)
    (can : ∀ s, At s pc b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc b → Took (env k d t) s i r z → r = ⟨[], []⟩ ∧ z.meets = s.meets ∧ z.clu = s.clu ∧ At z pc' b')
    (cont : Go k d t (l - 1) n pc' b' T) : Go k d t l (n + 1) pc b T := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  refine .mk (.inr ⟨hs.live h hp, fun r z hv _ => .inl ?_⟩)
  obtain ⟨rfl, hm, hf, hz⟩ := did s r z hs (took hl (hg s hs) (valid_next hv ((can s hs).valid hl (hg s hs))))
  exact ⟨⟨rfl, .inl rfl⟩, hm, hf, n, rfl, cont z hz⟩

theorem Go.skip (h : Setup k d) (hp : used pc = true) (hc : line pc = (g, i))
    (hg : ∀ s, At s pc b → g.eval (env k d t) s = some false) (cont : Go k d t (l - 1) n (pc + 1) b T) : Go k d t l (n + 1) pc b T := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  obtain ⟨can, after⟩ := Flow.skip hl (hg s hs)
  refine .mk (.inr ⟨hs.live h hp, fun r z hv _ => .inl ?_⟩)
  obtain ⟨rfl, rfl⟩ := after r z (valid_next hv ⟨_, _, can⟩)
  exact ⟨⟨rfl, .inl rfl⟩, rfl, rfl, n, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.kn⟩⟩

theorem Go.alu (h : Setup k d) {op : AluOp} {x : Nat} {as : List (Src Reg)} {ns : List Nat} (hp : used pc = true)
    (hc : line pc = (none, .alu op x as)) (hs : vals (win k t) b as = some ns) (hl : (as.length == op.arity) = true) (hu : (op.unspec ns).isNone = true)
    (cont : Go k d t (l - 1) n (pc + 1) ((x, op.apply ns) :: b) T) : Go k d t l (n + 1) pc b T := by
  rw [beq_iff_eq] at hl
  rw [Option.isNone_iff_eq_none] at hu
  refine .silent h hp hc (fun _ _ => rfl) (fun s ha => ⟨.all, .all (op.apply ns), ⟨[], []⟩, (s.set x (op.apply ns)).adv, by simp [Instr.step, ha.kn.opds h hs, hl, guard, AluOp.gives, hu]⟩) ?_ cont
  rintro s r z ha ⟨_, _, hc⟩
  simp [Instr.step, ha.kn.opds h hs, hl, Option.guard_eq_some', Option.bind_eq_some_iff, AluOp.gives, hu] at hc
  obtain ⟨hy, rfl, rfl⟩ := hc
  exact ⟨rfl, rfl, rfl, by simp [TState.adv, TState.set, ha.pc], hy ▸ ha.kn.add _ _⟩

/-- A converted half, or two, with any NaN made the canonical one. -/
theorem Go.nan1 (h : Setup k d) {x v : Nat} {a c : Src Reg} (hp : used pc = true) (hc : line pc = (none, .alu min1 x [a, c])) (ha : opd (win k t) b a = some v) (hi : opd (win k t) b c = some 31744)
    (cont : Go k d t (l - 1) n (pc + 1) ((x, TopK.nan1 v) :: b) T) : Go k d t l (n + 1) pc b T :=
  .alu h (ns := [v, 31744]) hp hc (by simp [vals, ha, hi]) rfl (min1_eq v).1 ((min1_eq v).2 ▸ cont)
theorem Go.nan2 (h : Setup k d) {x v : Nat} {a c : Src Reg} (hp : used pc = true) (hc : line pc = (none, .alu min2 x [a, c])) (ha : opd (win k t) b a = some v) (hi : opd (win k t) b c = some 2080406528)
    (cont : Go k d t (l - 1) n (pc + 1) ((x, TopK.nan2 v) :: b) T) : Go k d t l (n + 1) pc b T :=
  .alu h (ns := [v, 2080406528]) hp hc (by simp [vals, ha, hi]) rfl (min2_eq v).1 ((min2_eq v).2 ▸ cont)
theorem Go.pos1 (h : Setup k d) {x v : Nat} {a c : Src Reg} (hp : used pc = true) (hc : line pc = (none, .alu max1 x [a, c])) (ha : opd (win k t) b a = some v) (hi : opd (win k t) b c = some 0)
    (cont : Go k d t (l - 1) n (pc + 1) ((x, TopK.pos1 v) :: b) T) : Go k d t l (n + 1) pc b T :=
  .alu h (ns := [v, 0]) hp hc (by simp [vals, ha, hi]) rfl (max1_eq v).1 ((max1_eq v).2 ▸ cont)
theorem Go.pos2 (h : Setup k d) {x v : Nat} {a c : Src Reg} (hp : used pc = true) (hc : line pc = (none, .alu max2 x [a, c])) (ha : opd (win k t) b a = some v) (hi : opd (win k t) b c = some 0)
    (cont : Go k d t (l - 1) n (pc + 1) ((x, TopK.pos2 v) :: b) T) : Go k d t l (n + 1) pc b T :=
  .alu h (ns := [v, 0]) hp hc (by simp [vals, ha, hi]) rfl (max2_eq v).1 ((max2_eq v).2 ▸ cont)

theorem Go.mov (h : Setup k d) {x v : Nat} {a : Src Reg} (hp : used pc = true) (hc : line pc = (none, .alu .mov x [a])) (ha : opd (win k t) b a = some v)
    (cont : Go k d t (l - 1) n (pc + 1) ((x, v) :: b) T) : Go k d t l (n + 1) pc b T :=
  .alu h (ns := [v]) hp hc (by simp [vals, ha]) rfl rfl cont

/-- A computation that may leave its number open. -/
theorem Go.pick (h : Setup k d) {op : AluOp} {x : Nat} {as : List (Src Reg)} {ns : List Nat} {K : List Nat → Tree} (hp : used pc = true)
    (hc : line pc = (none, .alu op x as)) (hs : vals (win k t) b as = some ns) (hl : (as.length == op.arity) = true) (hstd : op.standard)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) : Go k d t l n pc b (.act (.pick op ns) K) := by
  rw [beq_iff_eq] at hl
  intro s ha
  have hl' := fetch h (t := t) ha hp hc
  refine .mk (.inr ⟨ha.live h hp, fun r z hv _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  have hv : Valid (env k d t) s r z := by
    refine hv.resolve_right fun hf => ?_
    have := (hf.of_set hl' (fun a hm => ha.kn.sets h hs a (by simpa [Guard.srcs, Instr.srcs] using hm)))
    obtain ⟨m, hm⟩ := AluOp.gives_total op hstd ns
    exact hf.noStep.2 _ _ ((show Can (env k d t) s _ from ⟨.all, .all m, ⟨[], []⟩, (s.set x m).adv, by simp [Instr.step, ha.kn.opds h hs, hl, guard, hm]⟩).valid hl' rfl).choose_spec.choose_spec
  obtain ⟨_, pick, hc⟩ := took hl' rfl hv
  simp [Instr.step, ha.kn.opds h hs, hl, Option.guard_eq_some', Option.bind_eq_some_iff] at hc
  obtain ⟨hg, rfl, rfl⟩ := hc
  exact ⟨[pick.num 0], .pick hg, rfl, rfl, cont [pick.num 0] _ ⟨by simp [TState.adv, TState.set, ha.pc], ha.kn.add _ _⟩⟩

/-- The two ways of a branch on the number `w`: where it is 0, and where not. -/
def br (w : Nat) (T0 T1 : Tree) : Tree := if w = 0 then T0 else T1

theorem Go.bra (h : Setup k d) {r w q : Nat} (hp : used pc = true) (hc : line pc = (some (r, true), .bra q)) (hr : b.lookup r = some w)
    {T0 T1 : Tree} (no : Go k d t (l - 1) n (pc + 1) b T0) (yes : Go k d t (l - 1) n q b T1) : Go k d t l (n + 1) pc b (br w T0 T1) := by
  unfold br
  by_cases hw : w = 0
  · rw [ite_eq_left hw]; exact .skip h hp hc (fun s ha => by rw [guard_eval ha hr, hw]; rfl) no
  · rw [ite_eq_right hw]
    refine .silent h hp hc (fun s ha => by rw [guard_eval ha hr]; simp [hw]) (fun s _ => ⟨.all, .all, _, _, rfl⟩) ?_ yes
    rintro s r z ha ⟨_, _, hc⟩
    cases hc
    exact ⟨rfl, rfl, rfl, rfl, ha.kn⟩

theorem Go.braNot (h : Setup k d) {r w q : Nat} (hp : used pc = true) (hc : line pc = (some (r, false), .bra q)) (hr : b.lookup r = some w)
    {T0 T1 : Tree} (yes : Go k d t (l - 1) n q b T0) (no : Go k d t (l - 1) n (pc + 1) b T1) : Go k d t l (n + 1) pc b (br w T0 T1) := by
  unfold br
  by_cases hw : w = 0
  · rw [ite_eq_left hw]
    refine .silent h hp hc (fun s ha => by rw [guard_eval ha hr]; simp [hw]) (fun s _ => ⟨.all, .all, _, _, rfl⟩) ?_ yes
    rintro s r z ha ⟨_, _, hc⟩
    cases hc
    exact ⟨rfl, rfl, rfl, rfl, ha.kn⟩
  · rw [ite_eq_right hw]; exact .skip h hp hc (fun s ha => by rw [guard_eval ha hr]; simp [hw]) no

theorem Go.jump (h : Setup k d) {q : Nat} (hp : used pc = true) (hc : line pc = (none, .bra q)) (cont : Go k d t (l - 1) n q b T) : Go k d t l (n + 1) pc b T := by
  refine .silent h hp hc (fun _ _ => rfl) (fun s _ => ⟨.all, .all, _, _, rfl⟩) ?_ cont
  rintro s r z ha ⟨_, _, hc⟩
  cases hc
  exact ⟨rfl, rfl, rfl, rfl, ha.kn⟩

/-- The parts of an unpacked number. -/
def parts (w v : Nat) : List Nat → Nat → Regs → Regs
  | [], _, b => b
  | x :: ds, i, b => parts w v ds (i + 1) ((x, bits v (i * w) w) :: b)

theorem Knows.parts {w v : Nat} : ∀ {ds : List Nat} {i : Nat} {s : State} {b : Regs}, Knows s b → Knows ((ds.zipIdx i).foldl (fun t (d, i) => t.set d (bits v (i * w) w)) s) (parts w v ds i b)
  | [], _, _, _, h => h
  | x :: ds, i, s, b, h => by
    rw [List.zipIdx_cons, List.foldl_cons]; exact Knows.parts (h.add _ _)

theorem fold_same {f : Nat × Nat → Nat} {l : List (Nat × Nat)} {s : State} : let z := l.foldl (fun t p => t.set p.1 (f p)) s; z.pc = s.pc ∧ z.meets = s.meets ∧ z.clu = s.clu := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x l ih => exact ih (s := s.set x.1 (f x))

theorem Go.unpack (h : Setup k d) {ds : List Nat} {w v : Nat} {a : Src Reg} (hp : used pc = true) (hc : line pc = (none, .unpack w ds a)) (ha : opd (win k t) b a = some v)
    (cont : Go k d t (l - 1) n (pc + 1) (parts w v ds 0 b) T) : Go k d t l (n + 1) pc b T := by
  refine .silent h hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, ⟨[], []⟩, _, by rw [Instr.step, hs.kn.opd h ha]; rfl⟩) ?_ cont
  rintro s r z hs ⟨_, _, hc⟩
  rw [Instr.step, hs.kn.opd h ha] at hc; cases hc
  obtain ⟨h1, h3, h4⟩ := fold_same (f := fun p => bits v (p.2 * w) w) (l := ds.zipIdx) (s := s)
  exact ⟨rfl, h3, h4, by simp only [TState.adv]; exact congrArg (· + 1) (h1.trans hs.pc), hs.kn.parts⟩

/-! ## Records -/

theorem ParamOk.value {ds : List Reg} {s : State} {r : Rec} {w j v addr : Nat} {a : Src Reg} {u : Val} (ho : Ok k d t s r)
    (hc : (env k d t).code[s.pc]? = some (none, .ld .weak (.sp .param) w ds a)) (hw : 0 < w)
    (ha : s.val (env k d t) a = some addr) (hr : Warp.ReadAt r j u) (hv : Loaded w u v) : v = Warp.paramVal d k w addr j := by
  obtain ⟨x, z, ha', rfl, hz⟩ := ho _ _ _ _ _ hc hw.ne' _ _ hr
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact Eq.trans hv hz

/-- One field of the parameter. -/
theorem Go.arg (h : Setup k d) (off : Nat) {w x : Nat} (hp : used pc = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x] (.imm (262144 + off))))
    (hs : (0 < w ∧ 8 % (w * 1) = 0 ∧ off % (w * 1) = 0 ∧ off + w * 1 ≤ 40))
    (cont : Go k d t (l - 1) n (pc + 1) ((x, par k off w) :: b) T) : Go k d t l (n + 1) pc b T := by
  obtain ⟨fps, he, hlen, ht, hv⟩ := h.field_elems t hs.1 Nat.one_pos hs.2.1 hs.2.2.1 hs.2.2.2
  obtain ⟨fp, rfl⟩ := List.length_eq_one_iff.mp hlen
  intro s hs'
  have hl := fetch h (t := t) hs' hp hc
  refine .mk (.inr ⟨hs'.live h hp, fun r z hn ho => .inl ?_⟩)
  have hval := valid_next hn (progress_ld hl rfl (by simp [he]))
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv hl hval
  rw [TState.num_of_val (w := 262144 + off) rfl, List.length_singleton, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u, v⟩, _ | _⟩ <;> simp at hcs
  have e0 := ParamOk.value ho hl hs.1 rfl (j := 0) ⟨_, _, rfl⟩ (hload (u, v) (.head _))
  rw [hv 0 Nat.one_pos] at e0
  simp only [Nat.zero_mul, Nat.add_zero] at e0
  refine ⟨⟨rfl, .inr ⟨_, rfl, ?_⟩⟩, rfl, rfl, n, rfl, cont _ ⟨by simp [TState.adv, TState.set, hs'.pc], ?_⟩⟩
  · intro x hx; obtain rfl := List.mem_singleton.1 hx; exact ht _ (.head _)
  · rw [← e0]; exact hs'.kn.add _ _

theorem fail_shape {s z : State} {r : Rec} (hl : (env k d t).code[s.pc]? = some (g, i)) (hv : Next (env k d t) s r z) (hset : ∀ a ∈ Guard.srcs g ++ i.srcs, (s.val (env k d t) a).isSome)
    (hh : i.holds = false) :
    Valid (env k d t) s r z ∨ ((∀ r z, ¬Valid (env k d t) s r z) ∧ r = failRec ∧ z.pc = s.pc + 1 ∧ z.meets = s.meets ∧ z.clu = s.clu ∧ ∀ x, if x ∈ i.dsts then (z.regs x).isSome else z.regs x = s.regs x) := by
  refine hv.imp id fun hf => ⟨hf.noStep.2, ?_⟩
  obtain ⟨h1, h2, h4⟩ := hf.of_set hl hset
  exact ⟨h1, by rw [h2, hh]; rfl, by rw [h2], by rw [h2], h4⟩

theorem elems_none_of {s : State} {sp : Win} {w : Nat} {ds : List Reg} {a : Src Reg} {addr : Nat} (hl : (env k d t).code[s.pc]? = some (none, .ld .weak sp w ds a)) (ha : s.val (env k d t) a = some addr)
    (hn : ∀ r z, ¬Valid (env k d t) s r z) : (env k d t).elems sp w ds.length addr = none := by
  by_contra hne
  obtain ⟨r, z, hv⟩ := progress_ld hl ha (Option.isSome_iff_ne_none.2 hne)
  exact hn r z hv

theorem foldl_same {ds : List Nat} {cs : List (Val × Nat)} {s : State} : let z := (ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s; z.pc = s.pc ∧ z.meets = s.meets ∧ z.clu = s.clu := by
  induction ds.zip cs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x l ih => exact ih (s := s.set x.1 x.2.2)

/-- A load. -/
theorem Go.ld (h : Setup k d) {K : List Nat → Tree} {sp : Win} {w addr : Nat} {ds : List Nat} {a : Src Reg} (hp : used pc = true)
    (hc : line pc = (none, .ld .weak sp w ds a)) (ha : opd (win k t) b a = some addr)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) (putAll ds 0 a b) (K a)) : Go k d t l n pc b (.act (.ld sp w ds.length addr) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, hav]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv hl hv
    rw [TState.num_of_val hav] at hfs
    obtain ⟨g1, g3, g4⟩ := foldl_same (ds := ds) (cs := cs) (s := s)
    exact ⟨_, .ld hfs hcs hload, g3, g4, cont _ _ ⟨by simp only [TState.adv]; exact congrArg (· + 1) (g1.trans hs.pc), fun x v hx => (hs.kn.put (pre := []) hcs) (by simpa using hx)⟩⟩
  · refine ⟨ds.map fun x => (z.regs x).getD 0, .ldNot (elems_none_of hl hav no) (by simp), h3, h4, cont _ _ ⟨h1.trans (congrArg (· + 1) hs.pc), ?_⟩⟩
    have hd : ∀ x, x ∈ (Instr.ld (R := Reg) .weak sp w ds a).dsts ↔ x ∈ ds := by simp [Instr.dsts]
    have := Knows.putNot (z := z) (ds := ds) (pre := []) (b := b) (fun x hx => by have := h5 x; rwa [ite_eq_left ((hd x).2 hx)] at this) fun x v hx => by
      by_cases hx' : x ∈ ds
      · exact .inl hx'
      · have := h5 x; rw [ite_eq_right (fun h => hx' ((hd x).1 h))] at this; exact .inr (this.trans (hs.kn hx))
    simpa using this

theorem Go.st (h : Setup k d) {K : List Nat → Tree} {sp : Win} {w addr : Nat} {a : Src Reg} {xs : List (Src Reg)} {vs : List Nat} (hp : used pc = true)
    (hc : line pc = (none, .st .weak sp w a xs)) (ha : opd (win k t) b a = some addr) (hx : vals (win k t) b xs = some vs)
    (cont : Go k d t (l - 1) Qb (pc + 1) b (K [])) : Go k d t l n pc b (.act (.st sp w addr vs) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  have hxv := hs.kn.opds h hx
  have hlen : xs.length = vs.length := (mapM_getElem? hxv).1.symm
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  rcases fail_shape hl hn (by simp only [Guard.srcs, Instr.srcs, List.nil_append]; intro a' ha'; rcases List.mem_cons.1 ha' with rfl | ha'; exacts [by rw [hav]; rfl, hs.kn.sets h hx _ ha']) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨ls, ns, hf, hns, rfl, rfl⟩ := valid_stv hl hv
    rw [TState.num_of_val hav, hlen] at hf
    obtain rfl : ns = vs := Option.some.inj (hns.symm.trans hxv)
    exact ⟨[], .st hf, rfl, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.kn⟩⟩
  · refine ⟨[], .stNot ?_, h3, h4, cont _ ⟨h1.trans (congrArg (· + 1) hs.pc), fun x v hx => ?_⟩⟩
    · by_contra hne
      obtain ⟨r, z, hv⟩ := progress_st hl hav (by rw [hlen]; exact Option.isSome_iff_ne_none.2 hne) hxv
      exact no r z hv
    · have := h5 x; rw [ite_eq_right (by simp [Instr.dsts])] at this; exact this.trans (hs.kn hx)

theorem Go.atom (h : Setup k d) {K : List Nat → Tree} {op : AtomOp} {x v addr : Nat} {a c : Src Reg} (hp : used pc = true) (hop : op.arity = 1)
    (hc : line pc = (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .shared) 4 op x a [c])) (ha : opd (win k t) b a = some addr) (hx : opd (win k t) b c = some v)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) : Go k d t l n pc b (.act (.atom op addr v) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  have hxv := hs.kn.opd h hx
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, hav, hxv]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨told, pick, hr⟩ := took hl rfl hv
    simp only [Instr.step, hav, hxv, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hr
    obtain ⟨fp, hfp, hr⟩ := hr
    simp [hxv, hop, Option.guard_eq_some', Option.bind_eq_some_iff] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨[_], .atom hfp (Val.loads _ _ _), rfl, rfl, cont _ _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.kn.add _ _⟩⟩
  · obtain ⟨y, hy⟩ : ∃ y, z.regs x = some y := by
      have := h5 x; rw [ite_eq_left (by simp [Instr.dsts])] at this; exact Option.isSome_iff_exists.1 this
    refine ⟨[y], .atomNot ?_, h3, h4, cont _ _ ⟨h1.trans (congrArg (· + 1) hs.pc), fun x' v' hx' => ?_⟩⟩
    · by_contra hne
      obtain ⟨fp, hfp⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨r, z, hv⟩ := (show Can (env k d t) s _ from ⟨.all, .all, _, _, by simp only [Instr.step, hav, hxv, hfp, hop, Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil, List.length_singleton, guard, ↓reduceIte, Option.pure_def]; rfl⟩).valid hl rfl
      exact no r z hv
    · rw [List.lookup_cons] at hx'
      by_cases he : x' = x
      · subst he; simp at hx'; rw [hy, hx']
      · rw [show (x' == x) = false by simpa] at hx'
        have := h5 x'; rw [ite_eq_right (by simpa [Instr.dsts] using he)] at this; exact this.trans (hs.kn hx')

theorem Go.mapa (h : Setup k d) {K : List Nat → Tree} {x v r : Nat} {a c : Src Reg} (hp : used pc = true) (hc : line pc = (none, .mapa x a c)) (ha : opd (win k t) b a = some v) (hr : opd (win k t) b c = some r)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) : Go k d t l n pc b (.act (.mapa v r) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  have hrv := hs.kn.opd h hr
  refine .mk (.inr ⟨hs.live h hp, fun r' z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, hav, hrv]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨_, _, hr⟩ := took hl rfl hv
    simp only [Instr.step, hav, hrv, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨u, hu, rfl, rfl⟩ := hr
    exact ⟨[u], .mapa hu, rfl, rfl, cont _ _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.kn.add _ _⟩⟩
  · obtain ⟨y, hy⟩ : ∃ y, z.regs x = some y := by
      have := h5 x; rw [ite_eq_left (by simp [Instr.dsts])] at this; exact Option.isSome_iff_exists.1 this
    refine ⟨[y], .mapaNot ?_, h3, h4, cont _ _ ⟨h1.trans (congrArg (· + 1) hs.pc), fun x' v' hx' => ?_⟩⟩
    · by_contra hne
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨r, z, hv⟩ := (show Can (env k d t) s _ from ⟨.all, .all, _, _, by simp only [Instr.step, hav, hrv, Option.bind_eq_bind, Option.bind_some, hu]; rfl⟩).valid hl rfl
      exact no r z hv
    · rw [List.lookup_cons] at hx'
      by_cases he : x' = x
      · subst he; simp at hx'; rw [hy, hx']
      · rw [show (x' == x) = false by simpa] at hx'
        have := h5 x'; rw [ite_eq_right (by simpa [Instr.dsts] using he)] at this; exact this.trans (hs.kn hx')

theorem Go.fence (h : Setup k d) {w} (hp : used pc = true) (hc : line pc = (none, .fence (.proxy w))) (cont : Go k d t (l - 1) n (pc + 1) b T) : Go k d t l (n + 1) pc b T := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inl ?_⟩)
  obtain ⟨_, _, hr⟩ := took hl rfl (valid_next hn ((show Can _ _ _ from ⟨.all, .all, _, _, rfl⟩).valid hl rfl))
  cases hr
  exact ⟨⟨rfl, .inr ⟨_, rfl, by simp [QuietEv]⟩⟩, rfl, rfl, n, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.kn⟩⟩

theorem Go.exit (h : Setup k d) (hp : used pc = true) (hc : line pc = (none, .exit)) : Go k d t l (n + 1) pc b .done := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inl ?_⟩)
  obtain ⟨_, _, hr⟩ := took hl rfl (valid_next hn ((show Can _ _ _ from ⟨.all, .all, _, _, rfl⟩).valid hl rfl))
  cases hr
  exact ⟨⟨rfl, .inr ⟨_, rfl, by simp [QuietEv]⟩⟩, rfl, rfl, n, rfl, .mk (.inl ⟨rfl, by simp [Exited]⟩)⟩

/-- Where no step is asked for. -/
theorem Go.zero : Go k d t 0 n pc b T := fun _ _ => trivial

theorem Go.tau (h : Go k d t l Qb pc b T) : Go k d t l n pc b (.tau T) := fun s hs => (h s hs).tau

/-! ## Meetings -/

/-- Past a meeting that failed: the thread is at the next line, one meeting on, with some number in each register that the line writes. -/
structure PastBad (e : Env Reg Loc) (i : Instr Reg) (s z : State) : Prop where
  pc : i.holds = false → z.pc = s.pc + 1
  mt : z.meets = s.meets + 1
  clu : z.clu = s.clu
  regs : ∀ x, if x ∈ i.dsts then (z.regs x).isSome else z.regs x = s.regs x
theorem PastBad.past {e : Env Reg Loc} {s : State} {pick : Pick} : PastBad e i s { s.past e i pick with meets := s.meets + 1 } :=
  ⟨fun h => by simp [TState.past, h], rfl, rfl, fun x => by simp only [TState.past]; split <;> simp⟩

theorem Go.coll_of (h : Setup k d) {K : List Nat → Tree} {x arg : Nat} {f : Offers → Option Nat} (hp : used pc = true) (hc : line pc = (none, i)) (hh : i.holds = false)
    (hd : x ∈ i.dsts) (hpd : ∀ y ∈ i.dsts, y ≠ x → b.lookup y = none)
    (can : ∀ s, At s pc b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc b → Took (env k d t) s i r z → (∃ mt : Meet, mt.1.all (·.site == pc) = true ∧ r = meetRec (env k d t) s.meets pc arg mt ∧
      (∃ v, f mt.1 = some v ∧ z.pc = pc + 1 ∧ z.meets = s.meets + 1 ∧ z.clu = s.clu ∧ z.regs x = some v ∧ ∀ y ∉ i.dsts, z.regs y = s.regs y)) ∨
      (∃ mt : Meet, mt.1.all (·.site == pc) = true ∧ f mt.1 = none ∧ r = (meetRec (env k d t) s.meets pc arg mt).fail ∧ PastBad (env k d t) i s z) ∨
      ∃ ins : Offers, ins.all (·.site == pc) = false ∧ r = StepOut.fail ⟨[[.meet ((env k d t).meet full s.meets) { site := pc, arg } ins]], []⟩ ∧ PastBad (env k d t) i s z)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) : Go k d t l n pc b (.act (.coll pc arg f) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have kn {z : State} {v : Nat} (h1 : z.regs x = some v) (h2 : ∀ y ∉ i.dsts, z.regs y = s.regs y) : Knows z ((x, v) :: b) := fun y u hy => by
    rw [List.lookup_cons] at hy
    by_cases he : y = x
    · subst he; simp at hy; rw [h1, hy]
    · rw [show (y == x) = false by simpa] at hy
      have : y ∉ i.dsts := fun hm => by rw [hpd y hm he] at hy; cases hy
      rw [h2 y this]; exact hs.kn hy
  have bad {z : State} (hz : PastBad (env k d t) i s z) : AfterBad (env k d t) (Sim (env k d t) (Ok k d t) (l - 1) Qb) K (.coll pc arg f) z := by
    obtain ⟨v, hv⟩ : ∃ v, z.regs x = some v := by have := hz.regs x; rw [ite_eq_left hd] at this; exact Option.isSome_iff_exists.1 this
    exact ⟨v, cont [v] _ ⟨(hz.pc hh).trans (congrArg (· + 1) hs.pc), kn hv fun y' hy' => by have := hz.regs y'; rwa [ite_eq_right hy'] at this⟩⟩
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, ?_⟩⟩)
  rcases did s r z hs (took hl rfl (valid_next hn ((can s hs).valid hl rfl))) with ⟨mt, h1, rfl, v, h2, h3, h5, h6, h7, h8⟩ | ⟨mt, h1, h2, rfl, hz⟩ | ⟨ins, h1, rfl, hz⟩
  · exact .inl ⟨[v], .coll h1 h2, h5, h6, cont [v] _ ⟨h3, kn h7 h8⟩⟩
  · exact .inr (.inr ⟨.lone h1 h2, hz.mt, hz.clu, bad hz⟩)
  · exact .inr (.inr ⟨.off h1 (.inl ⟨_, rfl⟩), hz.mt, hz.clu, bad hz⟩)

theorem meet_split {s : State} (hs : At s pc b) {told : Told} {pick : Pick} {x : Nat} {m : Src Reg} {s' : Option State} {r : Rec} {z : State} (hk : opd (win k t) b m = some 4294967295) (h : Setup k d) (hm : i.mask = some m)
    (hr : meetStep (env k d t) s i x false told pick [] s' = some (r, z)) :
    (told.ins.all (·.site == pc) = true ∧ ((∃ y, s' = some y ∧ r = meetRec (env k d t) s.meets pc x told.meet ∧ z = { y.adv with meets := s.meets + 1 }) ∨ s' = none ∧ r = (meetRec (env k d t) s.meets pc x told.meet).fail ∧ PastBad (env k d t) i s z)) ∨
      (told.ins.all (·.site == pc) = false ∧ r = StepOut.fail ⟨[[.meet ((env k d t).meet full s.meets) { site := pc, arg := x } told.ins]], []⟩ ∧ PastBad (env k d t) i s z) := by
  obtain rfl := hs.pc
  simp only [meetStep, hm, Option.bind_eq_bind, Option.bind_some, hs.kn.opd h hk, guard, show 4294967295 % 2 ^ 32 = full from rfl, full_names, ↓reduceIte, Bool.and_true, Option.pure_def, Option.some.injEq] at hr
  cases hn : MeetOk s told.ins with
  | true =>
    refine .inl ⟨hn, ?_⟩
    cases s' with
    | none =>
      simp only [hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact .inr ⟨rfl, by simp [meetRec, syncEvs, meetEv], .past⟩
    | some y =>
      simp only [hn, ↓reduceIte, Option.isSome_some, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact .inl ⟨y, rfl, by simp [meetRec, syncEvs, meetEv], rfl⟩
  | false =>
    simp only [hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .inr ⟨hn, by simp [meetEv], .past⟩

theorem meet_can (h : Setup k d) {s : State} (hs : At s pc b) {x : Nat} {m : Src Reg} {s' : Option State} (hk : opd (win k t) b m = some 4294967295) (hm : i.mask = some m) {told : Told} {pick : Pick} {rest} {ok : Bool} : ∃ r z, meetStep (env k d t) s i x false told pick rest s' ok = some (r, z) := by
  simp only [meetStep, hm, Option.bind_eq_bind, Option.bind_some, hs.kn.opd h hk, guard, show 4294967295 % 2 ^ 32 = full from rfl, full_names, ↓reduceIte, Option.pure_def]
  exact ⟨_, _, rfl⟩

/-- What a shuffle answers: the number of the lane it hears from. -/
def shflF (md : ShflMode) (lane bv cv : Nat) : Offers → Option Nat := fun ins => (ins ⟨(shflSrc md lane bv cv).1 % 32, Nat.mod_lt _ (by decide)⟩).map (·.arg)
def reduxF (op : AluOp) (e0 : Nat) : Offers → Option Nat := fun ins => some (reduxOf op e0 ins)
def voteF (md : VoteMode) : Offers → Option Nat := fun ins => some (voteOf md ins)
def voteArg (v : Nat) : Nat := if v ≠ 0 then 1 else 0

theorem Go.shfl (h : Setup k d) {K : List Nat → Tree} {md : ShflMode} {x p v bv cv : Nat} {a y z' mk : Src Reg} (hp : used pc = true)
    (hc : line pc = (none, .shfl md x p a y z' mk)) (hk : opd (win k t) b mk = some 4294967295) (ha : opd (win k t) b a = some v) (hb : opd (win k t) b y = some bv) (hz : opd (win k t) b z' = some cv)
    (hpb : b.lookup p = none) (hpx : x ≠ p)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) :
    Go k d t l n pc b (.act (.coll pc (v % 2 ^ 32) (shflF md (t.2.val % 32) bv cv)) K) := by
  have hl (s : State) : (env k d t).lane.val = t.2.val % 32 := rfl
  refine .coll_of h (x := x) hp hc rfl (by simp [Instr.dsts]) (fun y hy hne => by simp only [Instr.dsts, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl; exacts [(hne rfl).elim, hpb]) (fun s hs => ⟨.all, .all, ?_⟩) ?_ cont
  · simp only [Instr.step, hs.kn.opd h ha, hs.kn.opd h hb, hs.kn.opd h hz, Option.bind_eq_bind, Option.bind_some]
    exact meet_can h hs hk rfl
  rintro s r z hs ⟨told, pick, hr⟩
  simp only [Instr.step, hs.kn.opd h ha, hs.kn.opd h hb, hs.kn.opd h hz, Option.bind_eq_bind, Option.bind_some, hl s] at hr
  rcases meet_split hs hk h rfl hr with ⟨h1, ⟨y, h2, h3, rfl⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨u, ho, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact .inl ⟨told.meet, h1, h3, u.arg, by rw [shflF]; exact congrArg (Option.map _) ho, by simp [TState.adv, TState.set, hs.pc], rfl, rfl, by simp [TState.adv, TState.set, hpx], fun y hy => by simp [Instr.dsts] at hy; simp [TState.adv, TState.set, hy]⟩
  · exact .inr (.inl ⟨told.meet, h1, by rw [shflF]; exact congrArg (Option.map _) (Option.map_eq_none_iff.1 h2), h3, h4⟩)
  · exact .inr (.inr ⟨told.ins, h1, h2, h3⟩)

theorem Go.redux (h : Setup k d) {K : List Nat → Tree} {op : AluOp} {e0 x v : Nat} {a mk : Src Reg} (hp : used pc = true)
    (hc : line pc = (none, .redux op e0 x a mk)) (hk : opd (win k t) b mk = some 4294967295) (ha : opd (win k t) b a = some v)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) : Go k d t l n pc b (.act (.coll pc (v % 2 ^ 32) (reduxF op e0)) K) := by
  refine .coll_of h (x := x) hp hc rfl (by simp [Instr.dsts]) (by simp [Instr.dsts]) (fun s hs => ⟨.all, .all, ?_⟩) ?_ cont
  · simp only [Instr.step, hs.kn.opd h ha, Option.bind_eq_bind, Option.bind_some]
    exact meet_can h hs hk rfl
  rintro s r z hs ⟨told, pick, hr⟩
  simp only [Instr.step, hs.kn.opd h ha, Option.bind_eq_bind, Option.bind_some] at hr
  rcases meet_split hs hk h rfl hr with ⟨h1, ⟨y, h2, h3, rfl⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3⟩
  · cases h2
    exact .inl ⟨told.meet, h1, h3, _, rfl, by simp [TState.adv, TState.set, hs.pc], rfl, rfl, by simp [TState.adv, TState.set], fun y hy => by simp [Instr.dsts] at hy; simp [TState.adv, TState.set, hy]⟩
  · cases h2
  · exact .inr (.inr ⟨told.ins, h1, h2, h3⟩)

theorem Go.vote (h : Setup k d) {K : List Nat → Tree} {md : VoteMode} {x v : Nat} {a mk : Src Reg} (hp : used pc = true)
    (hc : line pc = (none, .vote md x a false mk)) (hk : opd (win k t) b mk = some 4294967295) (ha : opd (win k t) b a = some v)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) : Go k d t l n pc b (.act (.coll pc (voteArg v) (voteF md)) K) := by
  have hv : (if ((v != 0) != false) = true then 1 else 0) = if v ≠ 0 then 1 else 0 := by by_cases hv : v = 0 <;> simp [hv]
  refine .coll_of h (x := x) hp hc rfl (by simp [Instr.dsts]) (by simp [Instr.dsts]) (fun s hs => ⟨.all, .all, ?_⟩) ?_ cont
  · simp only [Instr.step, hs.kn.opd h ha, Option.bind_eq_bind, Option.bind_some]
    exact meet_can h hs hk rfl
  rintro s r z hs ⟨told, pick, hr⟩
  simp only [Instr.step, hs.kn.opd h ha, Option.bind_eq_bind, Option.bind_some, hv] at hr
  rcases meet_split hs hk h rfl hr with ⟨h1, ⟨y, h2, h3, rfl⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3⟩
  · cases h2
    exact .inl ⟨told.meet, h1, h3, _, rfl, by simp [TState.adv, TState.set, hs.pc], rfl, rfl, by simp [TState.adv, TState.set], fun y hy => by simp [Instr.dsts] at hy; simp [TState.adv, TState.set, hy]⟩
  · cases h2
  · exact .inr (.inr ⟨told.ins, h1, h2, h3⟩)

theorem Go.bar (h : Setup k d) {K : List Nat → Tree} (hp : used pc = true)
    (hc : line pc = (none, .bar (.imm 0) (.imm 0) .sync)) (cont : Go k d t (l - 1) Qb (pc + 1) b (K [])) : Go k d t l n pc b (.act (.bar pc) K) := by
  intro s hs
  obtain rfl := hs.pc
  have hl := fetch h (t := t) hs hp hc
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, ?_⟩⟩)
  have hv := valid_next hn ⟨_, _, bar_valid (ins := fun _ => none) hl hs.pc rfl (by rfl) (by rfl) (.num 0) (.num 0) (.num 0) (.num 0)⟩
  rcases barSync_step hl rfl hv with ⟨ins, u0, w0, u, w, h1, rfl, rfl⟩ | ⟨ins, hi, rfl, rfl⟩
  · exact .inl ⟨[], .bar (Bool.and_eq_true_iff.1 h1).1, rfl, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.kn⟩⟩
  · refine .inr (.inr ⟨?_, rfl, rfl, by simp [AfterBad, Exited]⟩)
    cases h1 : ins.all (·.site == s.pc)
    · exact .off h1 (.inr ⟨.inl rfl, rfl⟩)
    · exact .arg h1 (by simpa [h1] using hi)

/-- What a line that fails leaves, where it writes at most `x`. -/
theorem Knows.after {s z : State} {i : Instr Reg} (hs : Knows s b) (hi : i.dsts = []) (h : ∀ x, if x ∈ i.dsts then (z.regs x).isSome else z.regs x = s.regs x) : Knows z b := fun x v hx => by
  have := h x; rw [hi, ite_eq_right (by simp)] at this; exact this.trans (hs hx)

/-- The cluster's barrier: the arrival. -/
theorem Go.arr (h : Setup k d) {K : List Nat → Tree} (hp : used pc = true) (hc : line pc = (none, .cluArrive .release)) (cont : Go k d t (l - 1) Qb (pc + 1) b (K [])) : Go k d t l n pc b (.act (.arr pc) K) := by
  intro s hs
  obtain rfl := hs.pc
  have hl := fetch h (t := t) hs hp hc
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, ?_⟩⟩)
  by_cases hcl : s.clu % 2 = 0
  · obtain ⟨told, pick, hr⟩ := took hl rfl (valid_next hn ((show Can (env k d t) s _ from ⟨.all, .all, by
      simp only [Instr.step, hcl, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]; exact meet_can h hs rfl rfl⟩).valid hl rfl))
    simp only [Instr.step, hcl, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, meetStep, Instr.mask, TState.val, show full % 2 ^ 32 = full from rfl, full_names, Bool.and_true, Option.some.injEq] at hr
    cases h1 : MeetOk s told.ins with
    | true =>
      simp only [h1, ↓reduceIte, Option.isSome_some, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine .inl ⟨[], ?_, rfl, rfl, cont _ ⟨by simp [TState.adv], hs.kn⟩⟩
      have := Did.arr (e := env k d t) (m := s.meets) (c := s.clu) (site := s.pc) (mt := told.meet) (u := told.own 2) hcl h1
      simpa [arrRec, meetRec, syncEvs, meetEv] using this
    | false =>
      simp only [h1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine .inr (.inr ⟨?_, rfl, rfl, cont _ ⟨by simp [TState.past, Instr.holds], hs.kn.after (i := .cluArrive .release) rfl fun x => ?_⟩⟩)
      · have := Bad.off (e := env k d t) (m := s.meets) (a := .arr s.pc) (site := s.pc) (arg := 0) (ins := told.ins) h1 (.inr ⟨.inr (.inl rfl), rfl⟩)
        simpa [meetEv] using this
      · simp [TState.past, Instr.dsts]
  · rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, TState.val]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
    · obtain ⟨_, _, hr⟩ := took hl rfl hv
      simp [Instr.step, hcl, guard] at hr
    · exact .inr (.inl ⟨.inl ⟨⟨_, rfl⟩, by omega⟩, rfl, h3, h4, cont _ ⟨h1, hs.kn.after rfl h5⟩⟩)

/-- The cluster's barrier: the wait. -/
theorem Go.await (h : Setup k d) {K : List Nat → Tree} (hp : used pc = true) (hc : line pc = (none, .cluWait)) (cont : Go k d t (l - 1) Qb (pc + 1) b (K [])) : Go k d t l n pc b (.act (.await pc) K) := by
  intro s hs
  obtain rfl := hs.pc
  have hl := fetch h (t := t) hs hp hc
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, ?_⟩⟩)
  by_cases hcl : s.clu % 2 = 1
  · obtain ⟨told, pick, hr⟩ := took hl rfl (valid_next hn ((show Can (env k d t) s _ from ⟨.all, .all, by
      simp only [Instr.step, hcl, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]; exact meet_can h hs rfl rfl⟩).valid hl rfl))
    simp only [Instr.step, hcl, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, meetStep, Instr.mask, TState.val, show full % 2 ^ 32 = full from rfl, full_names, Bool.and_true, Option.some.injEq] at hr
    cases h1 : MeetOk s told.ins with
    | true =>
      simp only [h1, ↓reduceIte, Option.isSome_some, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine .inl ⟨[], ?_, rfl, rfl, cont _ ⟨by simp [TState.adv], hs.kn⟩⟩
      have := Did.await (e := env k d t) (m := s.meets) (c := s.clu) (site := s.pc) (mt := told.meet) (u := told.own 2) hcl h1
      simpa [awaitRec, meetRec, syncEvs, meetEv] using this
    | false =>
      simp only [h1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine .inr (.inr ⟨?_, rfl, rfl, cont _ ⟨by simp [TState.past, Instr.holds], hs.kn.after (i := .cluWait) rfl fun x => ?_⟩⟩)
      · have := Bad.off (e := env k d t) (m := s.meets) (a := .await s.pc) (site := s.pc) (arg := 0) (ins := told.ins) h1 (.inr ⟨.inr (.inr rfl), rfl⟩)
        simpa [meetEv] using this
      · simp [TState.past, Instr.dsts]
  · rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, TState.val]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
    · obtain ⟨_, _, hr⟩ := took hl rfl hv
      simp [Instr.step, hcl, guard] at hr
    · exact .inr (.inl ⟨.inr ⟨⟨_, rfl⟩, by omega⟩, rfl, h3, h4, cont _ ⟨h1, hs.kn.after rfl h5⟩⟩)

/-! ## The bulk copy and its mbarrier -/

theorem Go.mbInit (h : Setup k d) {K : List Nat → Tree} {a c : Src Reg} {addr v : Nat} (hp : used pc = true) (hc : line pc = (none, .mbInit a c)) (ha : opd (win k t) b a = some addr) (hv : opd (win k t) b c = some v)
    (cont : Go k d t (l - 1) Qb (pc + 1) b (K [])) : Go k d t l n pc b (.act (.mbInit addr v) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  have hvv := hs.kn.opd h hv
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, hav, hvv]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨_, _, hr⟩ := took hl rfl hv
    simp only [Instr.step, hav, hvv, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨l, hl', c', hc', rfl, rfl⟩ := hr
    exact ⟨[], .mbInit hl' hc', rfl, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.kn⟩⟩
  · refine ⟨[], .mbInitNot ?_, h3, h4, cont _ ⟨h1.trans (congrArg (· + 1) hs.pc), hs.kn.after rfl h5⟩⟩
    by_contra hne
    rw [not_or] at hne
    obtain ⟨l, hl'⟩ := Option.ne_none_iff_exists'.1 hne.1
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hne.2
    obtain ⟨r, z, hv⟩ := (show Can (env k d t) s _ from ⟨.all, .all, _, _, by simp only [Instr.step, hav, hvv, Option.bind_eq_bind, Option.bind_some, hl', hc']; rfl⟩).valid hl rfl
    exact no r z hv

theorem Go.expect (h : Setup k d) {K : List Nat → Tree} {x : Nat} {a c e : Src Reg} {addr v tx : Nat} (hp : used pc = true) (hc : line pc = (none, .arrive (.strong (.relaxed, .relaxed) .cta) (.sp .shared) x a c e)) (ha : opd (win k t) b a = some addr)
    (hv : opd (win k t) b c = some v) (he : opd (win k t) b e = some tx)
    (cont : ∀ a, Go k d t (l - 1) Qb (pc + 1) ((x, a.getD 0 0) :: b) (K a)) : Go k d t l n pc b (.act (.expect addr v tx) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  have hvv := hs.kn.opd h hv
  have hev := hs.kn.opd h he
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, hav, hvv, hev]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨_, _, hr⟩ := took hl rfl hv
    simp only [Instr.step, hav, hvv, hev, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨l, hl', c', hc', rfl, rfl⟩ := hr
    exact ⟨[_], .expect hl' hc', rfl, rfl, cont _ _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.kn.add _ _⟩⟩
  · obtain ⟨y, hy⟩ : ∃ y, z.regs x = some y := by
      have := h5 x; rw [ite_eq_left (by simp [Instr.dsts])] at this; exact Option.isSome_iff_exists.1 this
    refine ⟨[y], .expectNot ?_, h3, h4, cont _ _ ⟨h1.trans (congrArg (· + 1) hs.pc), fun x' v' hx' => ?_⟩⟩
    · by_contra hne
      rw [not_or] at hne
      obtain ⟨l, hl'⟩ := Option.ne_none_iff_exists'.1 hne.1
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hne.2
      obtain ⟨r, z, hv⟩ := (show Can (env k d t) s _ from ⟨.all, .all, _, _, by simp only [Instr.step, hav, hvv, hev, Option.bind_eq_bind, Option.bind_some, hl', hc']; rfl⟩).valid hl rfl
      exact no r z hv
    · rw [List.lookup_cons] at hx'
      by_cases he : x' = x
      · subst he; simp at hx'; rw [hy, hx']
      · rw [show (x' == x) = false by simpa] at hx'
        have := h5 x'; rw [ite_eq_right (by simpa [Instr.dsts] using he)] at this; exact this.trans (hs.kn hx')

/-- The loop that waits for an mbarrier's phase, as the front end reads it. -/
def waiting (x y p : Nat) : LoopBody Reg := [(.selp, y, [.imm 1, .imm 0, .reg x]), (.setp .eq 32 false, p, [.reg y, .imm 0])]

open private bodySrcs from Tools.Operands in
theorem Go.poll (h : Setup k d) {K : List Nat → Tree} {x y p : Nat} {a c : Src Reg} {addr v : Nat} (hp : used pc = true) (hc : line pc = (none, .waitLoop .acquire .cta x a .parity c (waiting x y p) p true none))
    (ha : opd (win k t) b a = some addr) (hv : opd (win k t) b c = some v) (hx : b.lookup x = none) (hy : b.lookup y = none) (hpb : b.lookup p = none) (hd : x ≠ y ∧ x ≠ p ∧ y ≠ p)
    (cont : Go k d t (l - 1) Qb (pc + 1) b (K [])) : Go k d t l n pc b (.act (.poll addr v) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  have hvv := hs.kn.opd h hv
  have i1 : iter (env k d t) s x (waiting x y p) 1 = some (((s.set x 1).set y 1).set p 0) := by
    simp [iter, waiting, runBody, TState.val, TState.set, AluOp.arity, AluOp.unspec, AluOp.lanes, AluOp.apply, Cmp.on, Cmp.test, guard]
  have i0 : iter (env k d t) s x (waiting x y p) 0 = some (((s.set x 0).set y 0).set p 1) := by
    simp [iter, waiting, runBody, TState.val, TState.set, AluOp.arity, AluOp.unspec, AluOp.lanes, AluOp.apply, Cmp.on, Cmp.test, guard]
  have ex : (Exits (env k d t) p true (((s.set x 1).set y 1).set p 0) && (some (((s.set x 0).set y 0).set p 1)).any (!Exits (env k d t) p true ·)) = true := by
    simp [Exits, Guard.eval, TState.val, TState.set]
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  have keep {z : State} (hz : ∀ w, w ≠ x → w ≠ y → w ≠ p → z.regs w = s.regs w) : Knows z b := fun w u hw => by
    rw [hz w (by rintro rfl; rw [hx] at hw; cases hw) (by rintro rfl; rw [hy] at hw; cases hw) (by rintro rfl; rw [hpb] at hw; cases hw)]; exact hs.kn hw
  rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, hav, hvv, waiting, bodySrcs, Src.reg?, TState.val]; exact ⟨by cases a <;> simpa [TState.val] using congrArg Option.isSome hav, by cases c <;> simpa [TState.val] using congrArg Option.isSome hvv⟩) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨_, _, hr⟩ := took hl rfl hv
    simp only [Instr.step, hav, hvv, i1, i0, ex, guard, ↓reduceIte, Option.mapM_none, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨l, hl', rfl, rfl⟩ := hr
    exact ⟨[], .poll hl', rfl, rfl, cont _ ⟨by simp [TState.adv, TState.set, hs.pc], keep fun w h1 h2 h3 => by simp [TState.adv, TState.set, h1, h2, h3]⟩⟩
  · refine ⟨[], .pollNot ?_, h3, h4, cont _ ⟨h1.trans (congrArg (· + 1) hs.pc), keep fun w g1 g2 g3 => ?_⟩⟩
    · by_contra hne
      obtain ⟨l, hl'⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨r, z, hv⟩ := (show Can (env k d t) s _ from ⟨.all, .all, _, _, by simp only [Instr.step, hav, hvv, i1, i0, ex, guard, ↓reduceIte, Option.mapM_none, Option.bind_eq_bind, Option.bind_some, hl']; rfl⟩).valid hl rfl
      exact no r z hv
    · have := h5 w; rwa [ite_eq_right (by simp [Instr.dsts, waiting, g1, g2, g3])] at this

theorem Go.copy (h : Setup k d) {K : List Nat → Tree} {a c e f : Src Reg} {dst src m mb : Nat} (hp : used pc = true) (hc : line pc = (none, .cpBulk (.sp .shared) (.sp .global) a c (.bytes e) (some f) none false)) (ha : opd (win k t) b a = some dst)
    (hv : opd (win k t) b c = some src) (he : opd (win k t) b e = some m) (hf : opd (win k t) b f = some mb)
    (cont : Go k d t (l - 1) Qb (pc + 1) b (K [])) : Go k d t l n pc b (.act (.copy dst src m mb) K) := by
  intro s hs
  have hl := fetch h (t := t) hs hp hc
  have hav := hs.kn.opd h ha
  have hcv := hs.kn.opd h hv
  have hev := hs.kn.opd h he
  have hfv := hs.kn.opd h hf
  refine .mk (.inr ⟨hs.live h hp, fun r z hn _ => .inr ⟨_, K, rfl, .inl ?_⟩⟩)
  rcases fail_shape hl hn (by simp [Guard.srcs, Instr.srcs, hav, hcv, hev, hfv]) rfl with hv | ⟨no, rfl, h1, h3, h4, h5⟩
  · obtain ⟨_, _, hr⟩ := took hl rfl hv
    obtain ⟨ls, ld, lm, v, w, g1, g2, g3, rfl, rfl⟩ := step_cpBulk hr
    rw [TState.num_of_val hev, TState.num_of_val hcv] at g1
    rw [TState.num_of_val hev, TState.num_of_val hav] at g2
    rw [TState.num_of_val hfv] at g3
    rw [TState.num_of_val hev]
    exact ⟨[], .copy g1 g2 g3, rfl, rfl, cont _ ⟨by simp [TState.adv, hs.pc], hs.kn⟩⟩
  · refine ⟨[], .copyNot fun ⟨g1, g2, g3, g4⟩ => ?_, h3, h4, cont _ ⟨h1.trans (congrArg (· + 1) hs.pc), hs.kn.after rfl h5⟩⟩
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 g2
    obtain ⟨ld, hld⟩ := Option.isSome_iff_exists.1 g3
    obtain ⟨lm, hlm⟩ := Option.isSome_iff_exists.1 g4
    rw [← TState.num_of_val hev] at g1 hls hld
    rw [← TState.num_of_val hcv] at hls
    rw [← TState.num_of_val hav] at hld
    rw [← TState.num_of_val hfv] at hlm
    obtain ⟨r, z, hv⟩ := (show Can (env k d t) s _ from ⟨.all, .all, _, _, step_cpBulk_some .all .all g1 (by simp) hls hld hlm (by simp [hav, hcv, hev, hfv])⟩).valid hl rfl
    exact no r z hv

/-! ## Segments -/

/-- The registers `b'` are among `b`. -/
inductive Sub (b : Regs) : Regs → Prop
  | nil : Sub b []
  | cons {x v b'} (h : b.lookup x = some v) (s : Sub b b') : Sub b ((x, v) :: b')

theorem Go.into (hb : Sub b b') (h : Go k d t l n pc b' T) : Go k d t l n pc b T := .sel (by clear h; induction hb with | nil => trivial | cons h _ ih => exact ⟨h, ih⟩) h

theorem Go.up {n' : Nat} (h : Go k d t l n pc b T) (hc : Nat.ble n n' = true) : Go k d t l n' pc b T := h.mono (Nat.le_of_ble_eq_true hc)

theorem Go.low {l' : Nat} (h : Go k d t l n pc b T) (hl : l' ≤ l) : Go k d t l' n pc b T := fun s hs => (h s hs).low hl

/-- The level of a loop's head with `n` rounds left. -/
def lv (l : Nat) : Nat → Nat | 0 => 0 | n + 1 => min l (lv l n + 1)
theorem lv_eq (l : Nat) : ∀ n, lv l n = min l n | 0 => by simp [lv] | n + 1 => by rw [lv, lv_eq]; omega
theorem lv_le (l n : Nat) : lv l n ≤ l := by rw [lv_eq]; omega
theorem lv_le' (l F n : Nat) (h : l ≤ F) : lv l n ≤ F := (lv_le l n).trans h
theorem lv_succ (l n : Nat) : lv l (n + 1) ≤ lv l n + 1 := by rw [lv_eq, lv_eq]; omega
theorem lv_all {l F : Nat} (h : l ≤ F) : l ≤ lv l F := by rw [lv_eq]; omega
end
#print axioms Go.copy
end Lachesis.TopK
