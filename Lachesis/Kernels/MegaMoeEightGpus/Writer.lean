import Kernels.MegaMoeEightGpus.OrderTouch
import Proofs.Kit.Field

/-!
# The writer's lines

A thread of a launch of `writer.ptx` reads its three parameters, and if its number `x` is below the third it copies the eight bytes at `x` from the second to the first. `WAt` says what its registers hold at each line; `Setup.next` that each line has a step, and what any step leaves. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- A writer of a call that the contract admits. -/
structure WSetup (k : Job) (C : Calls) (j r : Nat) : Prop where
  writer : k.κ.val = MegaMoeEightGpus.writer j r
  rank : r < 8
  mapped : 128 ∣ C.buffer r r
  host : Writes C j r k.g
  admits : k.ℓ.Admits k.g.d
  dec : DecodedW k.g.d

/-- The number of the words that all writers copy. -/
def wordsN : Nat := (At.sharedInner - At.token) / 8
theorem wordsN_eq : wordsN = 19992960 := by decide
attribute [irreducible] wordsN

section
variable {R L : Type} [DecidableEq R] {e : Env R L} {s s' : TState R} {q : StepOut L}

def told0 : Told := ⟨fun _ => .leftover, fun _ _ => .leftover, fun _ => none⟩
def pick0 (n : Nat) : Pick := ⟨fun _ => n, fun _ _ _ => none⟩

theorem has_alu {o : AluOp} {d : R} {srcs : List (Src R)} {vs : List Nat} (hc : e.code[s.pc]? = some (none, .alu o d srcs)) (hv : srcs.mapM (s.val e) = some vs) (ha : srcs.length = o.arity) (hu : o.unspec vs = none) :
    (∃ q s', Valid e s q s') ∧ ∀ q s', Valid e s q s' → q = ⟨[], []⟩ ∧ s' = (s.set d (o.apply vs)).adv := by
  constructor
  · refine ⟨⟨[], []⟩, (s.set d (o.apply vs)).adv, ?_⟩
    unfold Valid; rw [hc]
    exact ⟨told0, pick0 (o.apply vs), by simp [step, Guard.eval, Instr.step, hv, ha, AluOp.gives, hu, pick0]⟩
  · intro q s' h
    obtain ⟨told, pick, h⟩ := valid_line hc h
    simp [Instr.step, hv, ha, AluOp.gives, hu, Option.bind_eq_some_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h2.symm, by rw [← h3, h1]⟩

theorem has_ld {sp : Win} {n : Nat} {d : R} {a : Src R} {v : Nat} {l : List L} (hc : e.code[s.pc]? = some (none, .ld .weak sp n [d] a)) (hv : s.val e a = some v) (hb : e.bytes sp n n v = some l) :
    (∃ q s', Valid e s q s') ∧ ∀ q s', Valid e s q s' → ∃ u m, q = ⟨[[.acc ⟨l, .read .weak .ret u⟩]], []⟩ ∧ Loaded n u m ∧ s' = (s.set d m).adv := by
  constructor
  · refine ⟨⟨[[.acc ⟨l, .read .weak .ret .leftover⟩]], []⟩, (s.set d 0).adv, ?_⟩
    unfold Valid; rw [hc]
    exact ⟨told0, pick0 0, by simp [step, Guard.eval, Instr.step, loadStep, hv, Env.elems_one, hb, told0, pick0, Val.loaded]⟩
  · intro q s' h
    obtain ⟨l', u, m, h1, h2, h3, h4⟩ := valid_ld hc h
    rw [TState.num_of_val hv, hb] at h2
    cases h2
    exact ⟨u, m, h1, h3, h4⟩

theorem has_st {sp : Win} {n : Nat} {a x : Src R} {v w : Nat} {l : List L} (hc : e.code[s.pc]? = some (none, .st .weak sp n a [x])) (hv : s.val e a = some v) (hw : s.val e x = some w) (hb : e.bytes sp n n v = some l) :
    (∃ q s', Valid e s q s') ∧ ∀ q s', Valid e s q s' → q = ⟨[[.acc ⟨l, .write .weak (w % 2 ^ (8 * n))⟩]], []⟩ ∧ s' = s.adv := by
  constructor
  · refine ⟨⟨[[.acc ⟨l, .write .weak (w % 2 ^ (8 * n))⟩]], []⟩, s.adv, ?_⟩
    unfold Valid; rw [hc]
    exact ⟨told0, pick0 0, by simp [step, Guard.eval, Instr.step, hv, hw, Env.elems_one, hb]⟩
  · intro q s' h
    obtain ⟨l', h1, h2, h3⟩ := valid_st hc h
    rw [TState.num_of_val hv, hb] at h2
    cases h2
    rw [TState.num_of_val hw] at h1
    exact ⟨h1, h3⟩

theorem has_bra {g : Guard R} {b : Bool} {p : Nat} (hc : e.code[s.pc]? = some (g, .bra p)) (hg : g.eval e s = some b) :
    (∃ q s', Valid e s q s') ∧ ∀ q s', Valid e s q s' → q = ⟨[], []⟩ ∧ s' = if b then { s with pc := p } else s.adv := by
  have h (told pick) : step e s told pick g (.bra p) = some (⟨[], []⟩, if b then { s with pc := p } else s.adv) := by
    simp only [step, hg, Option.bind_eq_bind, Option.bind_some]
    cases b <;> rfl
  constructor
  · refine ⟨⟨[], []⟩, if b then { s with pc := p } else s.adv, ?_⟩
    unfold Valid; rw [hc]
    exact ⟨told0, pick0 0, h _ _⟩
  · intro q s' hv
    unfold Valid at hv; rw [hc] at hv
    obtain ⟨told, pick, hv⟩ := hv
    rw [h] at hv; cases hv; exact ⟨rfl, rfl⟩

theorem has_start (hc : e.code[s.pc]? = some (none, .asyncWait .start)) :
    (∃ q s', Valid e s q s') ∧ ∀ q s', Valid e s q s' → q = ⟨[[.asyncWait .start]], []⟩ ∧ s' = s.adv := by
  constructor
  · refine ⟨⟨[[.asyncWait .start]], []⟩, s.adv, ?_⟩
    unfold Valid; rw [hc]; exact ⟨told0, pick0 0, rfl⟩
  · intro q s' h
    obtain ⟨_, _, h⟩ := valid_line hc h
    cases h; exact ⟨rfl, rfl⟩

theorem has_exit (hc : e.code[s.pc]? = some (none, .exit)) :
    (∃ q s', Valid e s q s') ∧ ∀ q s', Valid e s q s' → q = ⟨[[.exit]], []⟩ ∧ s' = { s with pc := e.code.length } := by
  constructor
  · refine ⟨⟨[[.exit]], []⟩, { s with pc := e.code.length }, ?_⟩
    unfold Valid; rw [hc]; exact ⟨told0, pick0 0, rfl⟩
  · intro q s' h; exact valid_exit hc h
end

/-! ## A thread's surroundings -/

/-- A parameter's bytes. -/
def wpar (k : Job) (name : String) (n : Nat) : List Loc := (List.range n).map fun i => k.own (.byte name none i)

namespace WSetup
variable {k : Job} {C : Calls} {j r : Nat} (h : WSetup k C j r) (t : Thread k)
include h

theorem nctas : k.ℓ.nctas = 78098 := by simp [KLaunch.nctas, h.host.grid]
theorem nthreads : k.ℓ.nthreads = 256 := by simp [KLaunch.nthreads, h.host.block]
theorem cta : t.1.val < 78098 := by have := t.1.isLt; have := h.nctas; omega
theorem tid : t.2.val < 256 := by have := t.2.isLt; have := h.nthreads; omega

theorem code_line {p : Nat} (hp : p < 16) : (env k t).code[p]? = some (wline p) := by
  have : k.g.d.body[p]? = some (wline p) := by rw [h.dec.body, List.getElem?_map, List.getElem?_range hp]; rfl
  rw [env_code]
  split
  · exact this
  · rw [List.getElem?_append_left (by rw [h.dec.body]; simpa using hp)]; exact this
theorem body_length : k.g.d.body.length = 16 := by rw [h.dec.body]; simp
theorem prereqs (hj : j ≠ 0) : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = false := by
  rw [show k.g.prereqs = earlier j r from h.host.order.1, earlier, ite_eq_right hj]; rfl
theorem no_prereqs (hj : j = 0) : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = true := by
  rw [show k.g.prereqs = earlier j r from h.host.order.1, show k.g.inFlight = [] from h.host.order.2, earlier, ite_eq_left hj]; rfl
theorem wait_line (hj : j ≠ 0) : (env k t).code[16]? = some (none, .asyncWait .start) ∧ (env k t).code[17]? = some (none, .bra 0) := by
  rw [env_code, h.prereqs hj]
  have := h.body_length
  generalize k.g.d.body = b at this ⊢
  simp [List.getElem?_append_right, this]
theorem entry : (env k t).entry = if j = 0 then 0 else 16 := by
  rw [env_entry]
  by_cases hj : j = 0
  · rw [h.no_prereqs hj]; simp [hj]
  · rw [h.prereqs hj, ite_eq_right hj]; exact h.body_length

theorem initial : (env k t).initial = fun q => [t.1.val, 256, t.2.val][q]? := by
  rw [env_initial]
  funext q
  show (k.g.d.sregs[q]?).map _ = _
  rw [h.dec.sregs]
  have h1 := h.cta t
  have h2 := h.tid t
  rcases q with _ | _ | _ | q
  · show some (t.1.val % k.ℓ.grid.1) = some t.1.val
    rw [h.host.grid]; exact congrArg some (Nat.mod_eq_of_lt h1)
  · show some k.ℓ.block.1 = some 256
    rw [h.host.block]
  · show some (t.2.val % k.ℓ.block.1) = some t.2.val
    rw [h.host.block]; exact congrArg some (Nat.mod_eq_of_lt h2)
  · simp

/-! ## The parameters -/
theorem params : k.g.d.params = wpars := by
  show k.g.d.V.vars.filter _ = _; rw [h.dec.vars]; rfl
theorem nonshared : k.g.d.V.vars.filter (·.space != .shared) = wpars := by rw [h.dec.vars]; rfl
omit h in
theorem par_space : ∀ q ∈ wpars, q.space = .param := by intro q hq; simp [wpars] at hq; rcases hq with rfl | rfl | rfl <;> rfl

theorem par_loc {i o al : Nat} {v : Var} (hv : wpars[i]? = some v) (ho : o < v.size) (ha : o % al = 0) (hal : v.align % al = 0) :
    (env k t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (k.own (.byte v.name none o)) := by
  rw [env_locate]
  have : (small k t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (.byte v.name none o) := by
    show (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 (.sp .param) al _ = _
    simp only [Vars.locateIn]
    rw [KDecoded.vars_locate _ _ (by decide), Vars.locate, show k.g.d.V.vars.filter (·.space == .param) = _ from h.params]
    refine Front.findSome?_unique (a := v) ?_ (List.mem_of_getElem? hv) ?_
    · rcases i with _ | _ | _ | i <;> simp [wpars] at hv <;> subst hv <;> simp at ho hal ⊢ <;> simp [ha, hal] <;> omega
    · intro w hw hne
      rw [ite_eq_right]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      simp [wpars] at hw
      rcases i with _ | _ | _ | i <;> simp [wpars] at hv <;> subst hv <;> rcases hw with rfl | rfl | rfl <;> first | exact (hne rfl).elim | (simp at ho ⊢; omega)
  dsimp only
  rw [this]; rfl

theorem par_bytes {i w : Nat} {v : Var} (hv : wpars[i]? = some v) (hw : v.size = w) (h0 : 0 < w) (hal : v.align % w = 0) :
    (env k t).bytes (.sp .param) w w (2 ^ 18 * (i + 1)) = some (wpar k v.name w) := by
  have := h.par_loc t hv (o := 0) (al := w) (by omega) (Nat.zero_mod _) hal
  rw [Nat.add_zero] at this
  simp only [Env.bytes, this, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  exact h.par_loc t hv (by omega) (Nat.mod_one _) (Nat.mod_one _)

/-! ## Global memory -/
/-- Where the launch has its two memories. -/
theorem allocs : ∃ A B : Alloc, k.ℓ.allocs = [A, B] ∧ A.base = C.buffer r r ∧ A.size = At.size ∧ B.base = base k.g 1 ∧ B.size = At.sharedInner - At.token := by
  have hs := h.host.tensors
  have hb := h.host.buffer
  show ∃ A B : Alloc, k.g.ℓ.allocs = _ ∧ _
  unfold base at *
  generalize k.g.ℓ.allocs = l at *
  rcases l with _ | ⟨A, _ | ⟨B, _ | ⟨D, l⟩⟩⟩ <;> simp at hs
  exact ⟨A, B, rfl, by simpa using hb, hs.1, by simp, hs.2⟩

omit h in
theorem glob (h : WSetup k C j r) (al m : Nat) : (env k t).locate (.sp .global) al m = (k.ℓ.allocLoc al m).map k.own := by
  rw [env_locate]
  refine congrArg _ ?_
  show k.ℓ.locate k.g.d t.1 t.2 (.sp .global) al m = _
  have : (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 (.sp .global) al m = none := by
    simp only [Vars.locateIn, k.g.d.vars_locate _ (sp := .global) (by decide)]
    exact k.g.d.locate_none h.nonshared par_space (by decide) (by decide) _ _ _ _
  simp only [KLaunch.locate, this]

/-- Eight bytes of allocation `i` from its byte `8 x` on. -/
def _root_.Lachesis.MegaMoeEightGpus.word8 (k : Job) (i o : Nat) : List Loc := (List.range 8).map fun b => k.own (.heap i (o + b))

theorem glob_word {i o : Nat} {A : Alloc} (hA : k.ℓ.allocs[i]? = some A) (ho : o + 8 ≤ A.size) (ha : (A.base + o) % 8 = 0) : (env k t).bytes (.sp .global) 8 8 (A.base + o) = some (word8 k i o) := by
  obtain ⟨-, -, -, -, -, -, -, -, hdis, -⟩ := h.admits
  have dis (b : Nat) (B : Alloc) (hB : k.ℓ.allocs[b]? = some B) (hne : b ≠ i) := hdis b i B A hB hA hne
  have loc {al o'} (h1 : o' + al ≤ A.size) (h2 : (A.base + o') % al = 0) (h3 : 0 < al) : k.ℓ.allocLoc al (A.base + o') = some (.heap i o') := by
    rw [allocLoc_eq k.ℓ hA (by omega) (by omega) h2 h3 dis]; congr 2; omega
  simp only [Env.bytes, h.glob t, loc ho ha (by decide), Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun b hb => ?_
  rw [List.mem_range] at hb
  rw [Nat.add_assoc, loc (by omega) (Nat.mod_one _) Nat.one_pos]; rfl

/-! ## The lines -/

/-- A writer's thread's own number, the word that it copies. -/
def _root_.Lachesis.MegaMoeEightGpus.wnum {k : Job} (t : Thread k) : Nat := 256 * t.1.val + t.2.val
/-- Where the bytes go to and come from, by the launch's addresses. -/
def _root_.Lachesis.MegaMoeEightGpus.wdst (C : Calls) (r : Nat) : Nat := C.buffer r r + At.token
def _root_.Lachesis.MegaMoeEightGpus.wsrc (k : Job) : Nat := base k.g 1

omit h in
theorem _root_.Lachesis.MegaMoeEightGpus.addr_num {A B sA sB b a x : Nat} (h1 : 128 ∣ b) (h2 : 8 ∣ a) (bA : A + sA < 2 ^ 64) (bB : B + sB < 2 ^ 64) (a1 : A = b) (a2 : sA = At.size) (b1 : B = a) (b2 : sB = At.sharedInner - At.token) (hx : x < wordsN) :
    At.token + 8 * x + 8 ≤ sA ∧ (A + (At.token + 8 * x)) % 8 = 0 ∧ (8 * x + 8 ≤ sB ∧ (B + 8 * x) % 8 = 0) ∧ b + At.token + 8 * x < 2 ^ 64 ∧ a + 8 * x < 2 ^ 64 := by
  rw [wordsN_eq] at hx
  subst a1 b1 a2 b2
  unfold At.token At.size At.sharedInner at *
  omega

theorem num_lt : wnum t < 2 ^ 25 := by have := h.cta t; have := h.tid t; unfold wnum; omega
omit h in
theorem _root_.Lachesis.MegaMoeEightGpus.args3 {ℓ : KLaunch} {a b c : Nat} (e : ℓ.args = [a, b, c]) : ℓ.arg 0 = a ∧ ℓ.arg 1 = b ∧ ℓ.arg 2 = c := by
  unfold KLaunch.arg; rw [e]; exact ⟨rfl, rfl, rfl⟩
theorem args : k.ℓ.arg 0 = wdst C r ∧ k.ℓ.arg 1 = wsrc k ∧ k.ℓ.arg 2 = wordsN := by
  have : k.ℓ.args = [wdst C r, wsrc k, wordsN] := by
    have e : wordsN = (At.sharedInner - At.token) / 8 := by unfold wordsN; exact Eq.refl _
    have a := h.host.args
    rw [← e] at a
    unfold wdst wsrc; exact a
  exact args3 this

/-- The two addresses of a thread below the number of words. -/
theorem addrs (hx : wnum t < wordsN) : (wdst C r + 8 * wnum t < 2 ^ 64 ∧ (env k t).bytes (.sp .global) 8 8 (wdst C r + 8 * wnum t) = some (word8 k 0 (At.token + 8 * wnum t))) ∧
    wsrc k + 8 * wnum t < 2 ^ 64 ∧ (env k t).bytes (.sp .global) 8 8 (wsrc k + 8 * wnum t) = some (word8 k 1 (8 * wnum t)) := by
  obtain ⟨A, B, hl, a1, a2, b1, b2⟩ := h.allocs
  have hA : k.ℓ.allocs[0]? = some A := by rw [hl]; rfl
  have hB : k.ℓ.allocs[1]? = some B := by rw [hl]; rfl
  obtain ⟨n1, n2, n3, n4⟩ := addr_num h.mapped h.host.aligned (h.admits.below A (List.mem_of_getElem? hA)) (h.admits.below B (List.mem_of_getElem? hB)) a1 a2 b1 b2 hx
  have gA := h.glob_word t hA n1 n2
  have gB := h.glob_word t hB n3.1 n3.2
  rw [a1] at gA; rw [b1] at gB
  refine ⟨⟨n4.1, ?_⟩, n4.2, gB⟩
  rw [wdst, Nat.add_assoc]; exact gA

end WSetup

/-! ## The lines -/

/-- What a writer's thread depends on: its code and bytes, its block and place in it, its number, the three arguments, and the bytes of the parameters and of the two words. -/
structure WData where
  e : Env Reg Loc
  (c u x N D A : Nat)
  (pw pd ps from_ to_ : List Loc)

structure WData.Ok (d : WData) : Prop where
  code : ∀ p < 16, d.e.code[p]? = some (wline p)
  num : 256 * d.c + d.u = d.x ∧ d.x < 2 ^ 25 ∧ d.N < 2 ^ 32
  words : d.e.bytes (.sp .param) 4 4 786432 = some d.pw
  dst : d.e.bytes (.sp .param) 8 8 262144 = some d.pd
  src : d.e.bytes (.sp .param) 8 8 524288 = some d.ps
  to_ : d.x < d.N → d.D + 8 * d.x < 2 ^ 64 ∧ d.e.bytes (.sp .global) 8 8 (d.D + 8 * d.x) = some d.to_
  from_ : d.x < d.N → d.A + 8 * d.x < 2 ^ 64 ∧ d.e.bytes (.sp .global) 8 8 (d.A + 8 * d.x) = some d.from_

/-- What the registers hold at line `p`, those that are read later: `v` is the word that is copied. -/
def WData.live (d : WData) (v p : Nat) : List (Nat × Nat) :=
  [[(0, d.c), (1, 256), (2, d.u)], [(3, d.c), (1, 256), (2, d.u)], [(3, d.c), (4, 256), (2, d.u)], [(3, d.c), (4, 256), (5, d.u)],
    [(3, d.x)], [(3, d.x), (6, d.N)], [(3, d.x), (7, if d.N ≤ d.x then 1 else 0)], [(3, d.x)], [(3, d.x), (8, d.D)], [(3, d.x), (8, d.D), (9, d.A)],
    [(8, d.D), (9, d.A), (10, 8 * d.x)], [(8, d.D), (10, 8 * d.x), (11, d.A + 8 * d.x)], [(11, d.A + 8 * d.x), (12, d.D + 8 * d.x)], [(12, d.D + 8 * d.x), (13, v)]].getD p []

/-- The thread is at line `p`; past the seventh line its number is below the number of words. -/
structure WData.At (d : WData) (v p : Nat) (s : TState Reg) : Prop where
  pc : s.pc = p
  le : p ≤ 14
  live : ∀ a ∈ d.live v p, s.regs a.1 = some a.2
  below : 7 ≤ p → p < 14 → d.x < d.N

/-- A load's record and a store's. -/
def ldRec (l : List Loc) (u : Val) : StepOut Loc := ⟨[[.acc ⟨l, .read .weak .ret u⟩]], []⟩
def stRec (l : List Loc) (n : Nat) : StepOut Loc := ⟨[[.acc ⟨l, .write .weak n⟩]], []⟩

/-- **What line `p` does**: its record, and the state after it. -/
def WData.Next (d : WData) (v p : Nat) (q : StepOut Loc) (s : TState Reg) : Prop :=
  if p = 4 then ∃ u m, q = ldRec d.pw u ∧ Loaded 4 u m ∧ (m = d.N → d.At v 5 s)
  else if p = 6 then q = ⟨[], []⟩ ∧ d.At v (if d.N ≤ d.x then 14 else 7) s
  else if p = 7 then ∃ u m, q = ldRec d.pd u ∧ Loaded 8 u m ∧ (m = d.D → d.At v 8 s)
  else if p = 8 then ∃ u m, q = ldRec d.ps u ∧ Loaded 8 u m ∧ (m = d.A → d.At v 9 s)
  else if p = 12 then ∃ u m, q = ldRec d.from_ u ∧ Loaded 8 u m ∧ d.At m 13 s
  else if p = 13 then q = stRec d.to_ (v % 2 ^ 64) ∧ d.At v 14 s
  else if p = 14 then q = ⟨[[.exit]], []⟩ ∧ s.pc = d.e.code.length
  else q = ⟨[], []⟩ ∧ d.At v (p + 1) s

theorem ofInt_small {w n : Nat} (h : n < 2 ^ w) : ofInt w (n : Int) = n := by
  unfold ofInt
  rw [show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt h]

theorem mad_num {c u x : Nat} (h : 256 * c + u = x) (hx : x < 2 ^ 25) : AluOp.apply (.madLo 32) [c, 256, u] = x := by
  show (c * 256 + u) % 2 ^ 32 = x; omega
theorem ge_num {x N : Nat} (hx : x < 2 ^ 25) (hN : N < 2 ^ 32) : AluOp.apply (.setp .ge 32 false) [x, N] = if N ≤ x then 1 else 0 := by
  have h : Cmp.ge.on 32 false x N = decide (N ≤ x) := by
    simp only [Cmp.on, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega), Nat.mod_eq_of_lt hN]
    simp [Cmp.test]
  show (if Cmp.ge.on 32 false x N then 1 else 0) = _
  rw [h]; simp
theorem wide_num {x : Nat} (hx : x < 2 ^ 25) : AluOp.apply (.mulWide 32 false) [x, 8] = 8 * x := by
  show ofInt (2 * 32) (product 32 false x 8) = 8 * x
  have : product 32 false x 8 = ((8 * x : Nat) : Int) := by
    simp only [product, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
    rw [show 8 % 2 ^ 32 = 8 from rfl, Nat.mul_comm]
  rw [this]; exact ofInt_small (by omega)
theorem add_num {a b : Nat} (h : a + b < 2 ^ 64) : AluOp.apply (.add 64) [a, b] = a + b := Nat.mod_eq_of_lt h
theorem disp_num {e : Env Reg Loc} {s : TState Reg} {q n : Nat} (h : s.regs q = some n) (hn : n < 2 ^ 64) : s.val e (.disp q 64 0) = some n := by
  simp only [TState.val, h, Option.map_some, Int.add_zero]
  exact congrArg some (ofInt_small hn)

namespace WData
variable {d : WData}

/-- A state one line on, one register set. -/
def Set1 (s : TState Reg) (p q n : Nat) (s' : TState Reg) : Prop := s'.pc = p + 1 ∧ ∀ y, s'.regs y = if y = q then some n else s.regs y

theorem alu {o : AluOp} {q : Nat} {srcs : List (Src Reg)} {vs : List Nat} {s : TState Reg} {p : Nat} {P : StepOut Loc → TState Reg → Prop} (pc : s.pc = p) (hc : d.e.code[s.pc]? = some (none, .alu o q srcs)) (hv : srcs.mapM (s.val d.e) = some vs) (ha : srcs.length = o.arity) (hu : o.unspec vs = none)
    (k : ∀ s', Set1 s p q (o.apply vs) s' → P ⟨[], []⟩ s') : (∃ q s', Valid d.e s q s') ∧ ∀ q s', Valid d.e s q s' → P q s' := by
  obtain ⟨a, b⟩ := has_alu hc hv ha hu
  refine ⟨a, fun q s' v => ?_⟩
  obtain ⟨rfl, rfl⟩ := b q s' v
  exact k _ ⟨congrArg (· + 1) pc, fun _ => rfl⟩

theorem ld {sp : Win} {n q : Nat} {a : Src Reg} {v : Nat} {l : List Loc} {s : TState Reg} {p : Nat} {P : StepOut Loc → TState Reg → Prop} (pc : s.pc = p) (hc : d.e.code[s.pc]? = some (none, .ld .weak sp n [q] a)) (hv : s.val d.e a = some v) (hb : d.e.bytes sp n n v = some l)
    (k : ∀ u m s', Loaded n u m → Set1 s p q m s' → P (ldRec l u) s') : (∃ q s', Valid d.e s q s') ∧ ∀ q s', Valid d.e s q s' → P q s' := by
  obtain ⟨a, b⟩ := has_ld hc hv hb
  refine ⟨a, fun q s' v => ?_⟩
  obtain ⟨u, m, rfl, h1, rfl⟩ := b q s' v
  exact k u m _ h1 ⟨congrArg (· + 1) pc, fun _ => rfl⟩

variable (h : d.Ok)
include h

/-- **Each line has a step, and every step does this**, whatever it is told. -/
theorem next {v p : Nat} {s : TState Reg} (w : d.At v p s) : (∃ q s', Valid d.e s q s') ∧ ∀ q s', Valid d.e s q s' → d.Next v p q s' := by
  have hc : d.e.code[s.pc]? = some (wline p) := by rw [w.pc]; exact h.code p (by have := w.le; omega)
  obtain ⟨n1, n2, n3⟩ := h.num
  have hl := w.live
  have hle := w.le
  have below := w.below
  have pc := w.pc
  clear w
  interval_cases p
  all_goals simp only [live, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at hl
  · obtain ⟨h0, h1, h2⟩ := hl
    exact alu pc hc (vs := [d.c]) (by simp [TState.val, h0]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp [live, h'.2, h1, h2, AluOp.apply], by omega⟩⟩
  · obtain ⟨h0, h1, h2⟩ := hl
    exact alu pc hc (vs := [256]) (by simp [TState.val, h1]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp [live, h'.2, h0, h2, AluOp.apply], by omega⟩⟩
  · obtain ⟨h0, h1, h2⟩ := hl
    exact alu pc hc (vs := [d.u]) (by simp [TState.val, h2]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp [live, h'.2, h0, h1, AluOp.apply], by omega⟩⟩
  · obtain ⟨h0, h1, h2⟩ := hl
    exact alu pc hc (vs := [d.c, 256, d.u]) (by simp [TState.val, h0, h1, h2]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp only [live, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton, forall_eq, h'.2, ite_true, mad_num n1 n2], by omega⟩⟩
  · refine ld pc hc rfl h.words fun u m s' lo h' => ⟨u, m, rfl, lo, fun e => ⟨h'.1, by decide, by simp [live, h'.2, hl, e], by omega⟩⟩
  · obtain ⟨h0, h1⟩ := hl
    exact alu pc hc (vs := [d.x, d.N]) (by simp [TState.val, h0, h1]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp only [live, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h'.2, ge_num n2 n3]; simp [h0], by omega⟩⟩
  · obtain ⟨h0, h1⟩ := hl
    obtain ⟨a, b⟩ := has_bra (b := decide (d.N ≤ d.x)) hc (by
      show (s.regs 7).map _ = _
      rw [h1]; by_cases k : d.N ≤ d.x <;> simp [k])
    refine ⟨a, fun q s' hv => ?_⟩
    obtain ⟨rfl, rfl⟩ := b q s' hv
    refine ⟨rfl, ?_⟩
    by_cases k : d.N ≤ d.x
    · simp only [k, decide_true, ite_true]
      exact ⟨rfl, by decide, by simp [live], by omega⟩
    · simp only [k, decide_false, ite_false, Bool.false_eq_true]
      exact ⟨by simp [TState.adv, pc], by decide, by simp [live, TState.adv, h0], by omega⟩
  · refine ld pc hc rfl h.dst fun u m s' lo h' => ⟨u, m, rfl, lo, fun e => ⟨h'.1, by decide, by simp [live, h'.2, hl, e], fun _ _ => below (by decide) (by decide)⟩⟩
  · obtain ⟨h0, h1⟩ := hl
    refine ld pc hc rfl h.src fun u m s' lo h' => ⟨u, m, rfl, lo, fun e => ⟨h'.1, by decide, by simp [live, h'.2, h0, h1, e], fun _ _ => below (by decide) (by decide)⟩⟩
  · obtain ⟨h0, h1, h2⟩ := hl
    exact alu pc hc (vs := [d.x, 8]) (by simp [TState.val, h0]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp only [live, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h'.2, wide_num n2]; simp [h1, h2], fun _ _ => below (by decide) (by decide)⟩⟩
  · obtain ⟨h0, h1, h2⟩ := hl
    have k := (h.from_ (below (by decide) (by decide))).1
    exact alu pc hc (vs := [d.A, 8 * d.x]) (by simp [TState.val, h1, h2]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp only [live, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h'.2, add_num k]; simp [h0, h2], fun _ _ => below (by decide) (by decide)⟩⟩
  · obtain ⟨h0, h1, h2⟩ := hl
    have k := (h.to_ (below (by decide) (by decide))).1
    exact alu pc hc (vs := [d.D, 8 * d.x]) (by simp [TState.val, h0, h1]) rfl rfl fun s' h' => ⟨rfl, ⟨h'.1, by decide, by simp only [live, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h'.2, add_num k]; simp [h2], fun _ _ => below (by decide) (by decide)⟩⟩
  · obtain ⟨h0, h1⟩ := hl
    have k := h.from_ (below (by decide) (by decide))
    refine ld pc hc (disp_num h0 k.1) k.2 fun u m s' lo h' => ⟨u, m, rfl, lo, ⟨h'.1, by decide, by simp [live, h'.2, h1], fun _ _ => below (by decide) (by decide)⟩⟩
  · obtain ⟨h0, h1⟩ := hl
    have k := h.to_ (below (by decide) (by decide))
    obtain ⟨a, b⟩ := has_st hc (disp_num h0 k.1) (show s.val d.e (.reg 13) = some v from h1) k.2
    refine ⟨a, fun q s' hv => ?_⟩
    obtain ⟨rfl, rfl⟩ := b q s' hv
    exact ⟨rfl, by simp [TState.adv, pc], by decide, by simp [live], by omega⟩
  · obtain ⟨a, b⟩ := has_exit hc
    refine ⟨a, fun q s' hv => ?_⟩
    obtain ⟨rfl, rfl⟩ := b q s' hv
    exact ⟨rfl, rfl⟩
end WData
end Lachesis.MegaMoeEightGpus
