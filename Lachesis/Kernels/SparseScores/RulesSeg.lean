import Kernels.SparseScores.Rules
import Proofs.Kit.AluTotal
import Proofs.Kit.ApproxTotal
import Proofs.Kit.Flow.Arith
import Proofs.Kit.Input

/-! # The lines that make no record

A stretch of arithmetic goes by in one step (`Go.seg`): `segOk` sees that every register read has been written, and `eqs` hands back what the lines `tr` compute, as equations between registers.
-/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m : Nat} {b : Regs} {F : List Entry}

/-- All of `xs` are among the registers `S`, a bit each. -/
def setIn (S : Nat) (xs : List (Src Nat)) : Bool := xs.all fun | .reg r | .disp r _ _ => S.testBit r | _ => true

/-- An operation that gives a number on whatever its registers hold; the formats are those of the text. -/
def gives (o : AluOp) : Bool := match o with
  | .flt _ f .. | .fcvt _ f .. => decide (f = Float.f32) || decide (f = Float.bf16)
  | .rs .. | .fns => false
  | .neg w => w != 16
  | _ => true
/-- An operation whose number the model never leaves open. -/
def sure (o : AluOp) : Bool := match o with
  | .flt .. | .fcvt .. | .rs .. | .fns | .any .. | .div .. | .rem .. | .bfe .. | .bfi .. => false
  | .neg w => w != 16
  | _ => true

/-- An arithmetic line without a guard, on registers of `S`, that writes none of them: `S` with what it writes. -/
def lineOk (S : Nat) : Flow.Line → Option Nat
  | (none, .alu o x as) => if as.length == o.arity && gives o && setIn S as && !S.testBit x then some (S ||| 2 ^ x) else none
  | (none, .approx g _ x as) => if as.length == g.arity && setIn S as && !S.testBit x then some (S ||| 2 ^ x) else none
  | (none, .unpack _ [x, y] a) => if setIn S [a] && !S.testBit x && !S.testBit y && x != y then some (S ||| 2 ^ x ||| 2 ^ y) else none
  | _ => none

/-- From line `pc` on, `len` lines are arithmetic without a guard, on registers of `S` or written before in the stretch, and write no register twice nor one of `S`. -/
def segOk (line : Nat → Flow.Line) : Nat → Nat → Nat → Option Nat
  | 0, _, S => some S
  | len + 1, pc, S => match lineOk S (line pc) with
    | some S' => segOk line len (pc + 1) S'
    | none => none

def bitsOf (ks : List Nat) : Nat := ks.foldr (fun r S => 2 ^ r ||| S) 0

/-- An operand's number: known before the stretch, or what the stretch wrote there. -/
def look (b : Regs) (f : Nat → Nat) : Src Nat → Nat
  | .reg r => (b.lookup r).getD (f r)
  | .imm n => n
  | .shared n => n
  | .disp r w j => ofInt w ((b.lookup r).getD (f r) + j)

/-- What the line `p` leaves in its register. -/
def eqAt (b : Regs) (f : Nat → Nat) (p : Nat) : Prop := match (line p).2 with
  | .alu o x as => match sure o with
    | true => f x = o.apply (as.map (look b f))
    | false => o.unspec (as.map (look b f)) = none → f x = o.apply (as.map (look b f))
  | .unpack w [x, y] a => f x = bits (look b f a) 0 w ∧ f y = bits (look b f a) w w
  | _ => True
def eqs (b : Regs) (f : Nat → Nat) : List Nat → Prop
  | [] => True
  | p :: ps => eqAt b f p ∧ eqs b f ps

theorem gives_some {o : AluOp} (h : gives o = true) (ns : List Nat) : ∃ v, o.gives ns v = true := by
  refine o.exists_result ?_ ns
  have h1 : AluOp.bounded Float.f32 = true := by decide +kernel
  have h2 : AluOp.bounded Float.bf16 = true := by decide +kernel
  cases o <;> simp only [gives, Bool.or_eq_true, decide_eq_true_eq] at h <;> simp only [AluOp.supports] <;>
    first | exact h | rfl | (rcases h with rfl | rfl; exacts [h1, h2]) | cases h

theorem sure_none {o : AluOp} (h : sure o = true) (ns : List Nat) : o.unspec ns = none := by
  cases o <;> simp only [sure] at h <;> first | cases h | skip
  all_goals first | rfl | (unfold AluOp.unspec; split <;> simp_all [AluOp.lanes])

section
variable {S S1 : Nat} {s z : State} {e : Env Nat Loc}

/-- The registers `S` hold numbers. -/
def Held (S : Nat) (s : State) : Prop := ∀ r, S.testBit r = true → (s.regs r).isSome = true
/-- And the same in both states. -/
def Same (S : Nat) (s z : State) : Prop := ∀ r, S.testBit r = true → z.regs r = s.regs r

/-- What a line has left. -/
def Left (e : Env Nat Loc) (z : State) : Instr Nat → Prop
  | .alu o x as => ∃ ns v, as.mapM (z.val e) = some ns ∧ z.regs x = some v ∧ o.gives ns v = true
  | .unpack w [x, y] a => ∃ v, z.val e a = some v ∧ z.regs x = some (bits v 0 w) ∧ z.regs y = some (bits v w w)
  | _ => True

theorem setIn_cons {a : Src Nat} {as : List (Src Nat)} (h : setIn S (a :: as) = true) : setIn S [a] = true ∧ setIn S as = true := by
  simpa [setIn] using h
theorem Same.val (h : Same S s z) {a : Src Nat} (ha : setIn S [a] = true) : z.val e a = s.val e a := by
  cases a <;> simp only [setIn, List.all_cons, List.all_nil, Bool.and_true] at ha <;> simp only [TState.val] <;> rw [h _ ha]
theorem Same.vals (h : Same S s z) : ∀ {as : List (Src Nat)}, setIn S as = true → as.mapM (z.val e) = as.mapM (s.val e)
  | [], _ => rfl
  | a :: as, ha => by rw [List.mapM_cons, List.mapM_cons, h.val (setIn_cons ha).1, h.vals (setIn_cons ha).2]
theorem Held.val (h : Held S s) {a : Src Nat} (ha : setIn S [a] = true) : ∃ v, s.val e a = some v := by
  cases a <;> simp only [setIn, List.all_cons, List.all_nil, Bool.and_true] at ha <;> simp only [TState.val]
  case reg => exact Option.isSome_iff_exists.1 (h _ ha)
  case disp => obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h _ ha); exact ⟨_, by rw [hv]; rfl⟩
  all_goals exact ⟨_, rfl⟩
theorem Held.vals (h : Held S s) : ∀ {as : List (Src Nat)}, setIn S as = true → ∃ ns, as.mapM (s.val e) = some ns
  | [], _ => ⟨[], rfl⟩
  | a :: as, ha => by
    obtain ⟨v, hv⟩ := h.val (e := e) (setIn_cons ha).1
    obtain ⟨ns, hn⟩ := h.vals (setIn_cons ha).2
    exact ⟨v :: ns, by rw [List.mapM_cons, hv, hn]; rfl⟩

theorem bit_or {S x r : Nat} : (S ||| 2 ^ x).testBit r = true ↔ S.testBit r = true ∨ r = x := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := x)]

theorem Held.set (h : Held S s) (x v : Nat) : Held (S ||| 2 ^ x) (s.set x v) := fun r hr => by
  by_cases e : r = x
  · simp [TState.set, e]
  · simp only [TState.set, e, ↓reduceIte]; exact h r ((bit_or.1 hr).resolve_right e)
theorem Same.set {x v : Nat} (hx : S.testBit x = false) : Same S s (s.set x v) := fun r hr => by
  have : r ≠ x := by rintro rfl; rw [hr] at hx; cases hx
  simp only [TState.set, this, ↓reduceIte]
theorem Same.trans {y : State} (h : Same S s z) (h' : Same S z y) : Same S s y := fun r hr => (h' r hr).trans (h r hr)
theorem Same.sub (h : Same S1 s z) (hS : ∀ r, S.testBit r = true → S1.testBit r = true) : Same S s z := fun r hr => h r (hS r hr)

/-- One line of a stretch. -/
theorem line_ok {i : Instr Nat} {g : Guard Nat} (hc : lineOk S (g, i) = some S1) (hs : Held S s) :
    g = none ∧ Can e s i ∧ (∀ r, S.testBit r = true → S1.testBit r = true) ∧
      ∀ r z, Took e s i r z → r = ⟨[], []⟩ ∧ z.pc = s.pc + 1 ∧ z.meets = s.meets ∧ ({ z with pc := 0, regs := fun _ => none } : State) = { s with pc := 0, regs := fun _ => none } ∧
        Held S1 z ∧ Same S s z ∧ ∀ y, Same S1 z y → Left e y i := by
  unfold lineOk at hc
  split at hc
  · rename_i o x as heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨⟨hl, hg⟩, ha⟩, hx⟩ := hk
      obtain ⟨ns, hn⟩ := hs.vals (e := e) ha
      obtain ⟨v, hv⟩ := gives_some hg ns
      refine ⟨rfl, ⟨.all, .all v, ⟨[], []⟩, (s.set x v).adv, by simp [Instr.step, hn, hl, guard, hv]⟩, fun r hr => bit_or.2 (.inl hr), ?_⟩
      rintro r z ⟨_, c, hc⟩
      simp only [Instr.step, hn, hl, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨_, hg, rfl, rfl⟩ := hc
      have h1 : Same S s (s.set x (c.num 0)).adv := Same.set hx
      refine ⟨rfl, rfl, rfl, rfl, hs.set _ _, h1, fun y hy => ⟨ns, c.num 0, ?_, ?_, hg⟩⟩
      · rw [(h1.trans (hy.sub fun r hr => bit_or.2 (.inl hr))).vals ha, hn]
      · rw [hy x (bit_or.2 (.inr rfl))]; simp [TState.set, TState.adv]
    · cases hc
  · rename_i g ftz x as heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨hl, ha⟩, hx⟩ := hk
      obtain ⟨ns, hn⟩ := hs.vals (e := e) ha
      refine ⟨rfl, ⟨.all, { num := fun _ => 0, approx := fun g ftz xs => some ⟨_, (Float.holds_total g ftz xs).choose_spec⟩ }, ⟨[], []⟩, _, by simp [Instr.step, hn, hl, guard]; rfl⟩,
        fun r hr => bit_or.2 (.inl hr), ?_⟩
      rintro r z ⟨_, c, hc⟩
      simp [Instr.step, hn, hl, guard, Option.bind_eq_some_iff] at hc
      obtain ⟨m, _, rfl, rfl⟩ := hc
      exact ⟨rfl, rfl, rfl, rfl, hs.set _ _, Same.set hx, fun _ _ => trivial⟩
    · cases hc
  · rename_i w x y a heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hk
      obtain ⟨⟨⟨ha, hx⟩, hy⟩, hxy⟩ := hk
      obtain ⟨v, hv⟩ := hs.val (e := e) ha
      have key : ∀ told pick, Instr.step e s told pick (.unpack w [x, y] a) = some (⟨[], []⟩, ((s.set x (bits v 0 w)).set y (bits v w w)).adv) := fun _ _ => by
        simp [Instr.step, hv]
      refine ⟨rfl, ⟨.all, .all, _, _, key _ _⟩, fun r hr => bit_or.2 (.inl (bit_or.2 (.inl hr))), ?_⟩
      rintro r z ⟨_, _, hc⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key _ _).symm.trans hc))
      have h1 : Same S s ((s.set x (bits v 0 w)).set y (bits v w w)).adv := (Same.set hx).trans (Same.set hy)
      refine ⟨rfl, rfl, rfl, rfl, (hs.set _ _).set _ _, h1, fun u hu => ⟨v, ?_, ?_, ?_⟩⟩
      · rw [(h1.trans (hu.sub fun r hr => bit_or.2 (.inl (bit_or.2 (.inl hr))))).val ha, hv]
      · rw [hu x (bit_or.2 (.inl (bit_or.2 (.inr rfl))))]; simp [TState.set, TState.adv, hxy]
      · rw [hu y (bit_or.2 (.inr rfl))]; simp [TState.set, TState.adv]
    · cases hc
  · cases hc
end

/-- The stretch, state by state. -/
theorem seg_run (h : Setup k d) : ∀ {len pc S S' : Nat} {s : State}, segOk line len pc S = some S' → pc + len ≤ 1848 → At s pc m [] → Held S s →
    (∀ z, At z (pc + len) m [] → Held S' z → Same S s z → (∀ p, pc ≤ p → p < pc + len → Left (env k d t) z (line p).2) → Sim k d t n z F) → Sim k d t (n + len) s F
  | 0, pc, S, S', s, hc, _, ha, hs, cont => by
    cases hc
    exact cont s ha hs (fun _ _ => rfl) fun p h1 h2 => by omega
  | len + 1, pc, S, S', s, hc, hp, ha, hs, cont => by
    unfold segOk at hc
    split at hc
    · rename_i S1 h1
      have hl := ha.fetch (h.text t) (Nat.ble_eq_true_of_le (by omega)) rfl
      obtain ⟨hg, can, hS, did⟩ := line_ok (e := env k d t) (g := (line pc).1) (i := (line pc).2) h1 hs
      have hg' : (line pc).1.eval (env k d t) s = some true := by rw [hg]; rfl
      refine .inr (.inr ⟨can.valid hl hg', fun r z hv _ => .inl ?_⟩)
      obtain ⟨rfl, e1, e2, e3, hz, h2, hL⟩ := did r z (took hl hg' hv)
      refine ⟨none, some F, by rw [e2]; exact (script k d t).idles _ _, ?_⟩
      refine seg_run h hc (by omega) ⟨by rw [e1, ha.pc], by rw [e2, ha.mt], fun _ _ hx => (by cases hx), by rw [e3]; exact ha.rest⟩ hz fun y hy hy1 hy2 hy3 => ?_
      refine cont y (by rwa [show pc + (len + 1) = pc + 1 + len by omega]) hy1 (h2.trans (hy2.sub hS)) fun p h1 h2 => ?_
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hL y hy2
      · exact hy3 p h1 (by omega)
    · cases hc

theorem bitsOf_mem : ∀ {ks : List Nat} {r : Nat}, (bitsOf ks).testBit r = true ↔ r ∈ ks
  | [], r => by simp [bitsOf]
  | x :: ks, r => by
    rw [show bitsOf (x :: ks) = 2 ^ x ||| bitsOf ks from rfl, Nat.or_comm, bit_or, bitsOf_mem, List.mem_cons, or_comm]

theorem lookup_mem {r : Nat} : ∀ {b : Regs}, (∃ v, b.lookup r = some v) ↔ r ∈ b.map Prod.fst
  | [] => by simp
  | (x, v) :: b => by
    rw [List.lookup_cons, List.map_cons, List.mem_cons, ← lookup_mem (b := b)]
    by_cases e : r = x
    · simp [e]
    · simp [e, show (r == x) = false by simpa using e]

section
variable {z : State} {f : Nat → Nat}
theorem look_val (h : Setup k d) (hk : Knows z b) (hf : ∀ r v, z.regs r = some v → f r = v) {a : Src Nat} {v : Nat} (ha : z.val (env k d t) a = some v) : look b f a = v := by
  have reg : ∀ {r v}, z.regs r = some v → (b.lookup r).getD (f r) = v := fun {r v} hr => by
    cases hb : b.lookup r with
    | none => exact hf r v hr
    | some u => exact Option.some.inj ((hk hb).symm.trans hr)
  cases a with
  | reg r => exact reg ha
  | imm => exact Option.some.inj ha
  | shared j => rw [TState.val, h.window] at ha; simpa [look] using ha
  | disp r w j =>
    cases hu : z.regs r with
    | none => simp [TState.val, hu] at ha
    | some u => rw [look, reg hu]; simpa [TState.val, hu] using ha
theorem look_vals (h : Setup k d) (hk : Knows z b) (hf : ∀ r v, z.regs r = some v → f r = v) : ∀ {as : List (Src Nat)} {ns : List Nat}, as.mapM (z.val (env k d t)) = some ns → as.map (look b f) = ns
  | [], _, ha => by cases ha; rfl
  | a :: as, ns, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
    obtain ⟨v, hv, vs, hvs, rfl⟩ := ha
    rw [List.map_cons, look_val h hk hf hv, look_vals h hk hf hvs]

theorem left_eq (h : Setup k d) (hk : Knows z b) (hf : ∀ r v, z.regs r = some v → f r = v) {p : Nat} (hl : Left (env k d t) z (line p).2) : eqAt b f p := by
  unfold eqAt
  unfold Left at hl
  split
  · rename_i o x as e
    rw [e] at hl
    obtain ⟨ns, v, h1, h2, h3⟩ := hl
    rw [look_vals h hk hf h1, hf x v h2]
    split
    · rename_i hs; exact (gives_apply (sure_none hs ns)).1 h3
    · exact fun hu => (gives_apply hu).1 h3
  · rename_i w x y a e
    rw [e] at hl
    obtain ⟨v, h1, h2, h3⟩ := hl
    rw [look_val h hk hf h1, hf x _ h2, hf y _ h3]
    exact ⟨rfl, rfl⟩
  · trivial
end

theorem eqs_all {f : Nat → Nat} : ∀ {tr : List Nat}, (∀ p ∈ tr, eqAt b f p) → eqs b f tr
  | [], _ => trivial
  | p :: _, h => ⟨h p (.head _), eqs_all fun x hx => h x (.tail _ hx)⟩

/-- **A stretch of arithmetic**: `len` lines from `pc`, of which the lines `tr` are looked at, and the registers `want` that it writes kept, each with the number `f` gives it. `ks` are the registers known before. -/
theorem Go.seg (h : Setup k d) (len : Nat) (ks tr want : List Nat) (hk : b.map Prod.fst = ks)
    (hc : (Nat.ble (pc + len) 1848 && tr.all (fun p => Nat.ble pc p && Nat.blt p (pc + len)) && (segOk line len pc (bitsOf ks)).any fun S => want.all fun r => S.testBit r && !(bitsOf ks).testBit r) = true)
    (cont : ∀ f : Nat → Nat, eqs b f tr → Go k d t n (pc + len) m (want.map (fun r => (r, f r)) ++ b) F) : Go k d t (n + len) pc m b F := fun s hs => by
  subst hk
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq, Option.any_eq_true] at hc
  obtain ⟨⟨hp, htr⟩, S, hS, hw⟩ := hc
  refine seg_run h hS hp ⟨hs.pc, hs.mt, fun _ _ hx => (by cases hx), hs.rest⟩ (fun r hr => ?_) fun z hz h1 h2 h3 => ?_
  · obtain ⟨v, hv⟩ := lookup_mem.2 (bitsOf_mem.1 hr)
    rw [hs.kn hv]; rfl
  have kn : Knows z b := fun r v hr => (h2 r (bitsOf_mem.2 (lookup_mem.1 ⟨v, hr⟩))).trans (hs.kn hr)
  have hf : ∀ r v, z.regs r = some v → (fun r => (z.regs r).getD 0) r = v := fun r v hr => by change (z.regs r).getD 0 = v; rw [hr]; rfl
  refine cont (fun r => (z.regs r).getD 0) (eqs_all fun p hp => left_eq h kn hf (h3 p (htr p hp).1 (htr p hp).2)) z ⟨hz.pc, hz.mt, ?_, hz.rest⟩
  intro r v hr
  clear hS htr hp cont
  induction want with
  | nil => exact kn hr
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, List.lookup_cons] at hr
    split at hr
    · rename_i e
      cases hr; cases beq_iff_eq.1 e
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h1 r (hw r (.head _)).1)
      rw [hu]; rfl
    · exact ih (fun y hy => hw y (.tail _ hy)) hr

/-! ## Parameters -/

/-- A load of the host's bytes. -/
theorem Go.fixed (h : Setup k d) {w x v a' : Nat} {sp : Win} {a : Src Reg} {fp : Fp} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .ld .weak sp w [x] a)) (ha : opd 0 b a = some v)
    (he : (env k d t).bytes sp w w v = some fp) (hf : fp ≠ [] ∧ ∀ l ∈ fp, Fixed k l) (hl : fp.length = w) (hi : ∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a' / 256 ^ j % 256)) (hv : a' < 256 ^ w)
    (cont : Go k d t n (pc + 1) m ((x, a') :: b) F) : Go k d t (n + 1) pc m b F := by
  have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.ld .weak sp w [x] a) = some (⟨[[.acc ⟨fp, .read .weak .ret (told.own 0)⟩]], []⟩, (s.set x ((told.own 0).loaded w (pick.num 0))).adv) := fun s hs told pick => by
    simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_singleton, Env.elems_one, he, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
  refine .step (h.text t) hp hc (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ _ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
  have hq : Quiet k ⟨[[.acc ⟨fp, .read .weak .ret (told.own 0)⟩]], []⟩ := ⟨rfl, .inr ⟨_, rfl, hf⟩⟩
  by_cases ho : Heard k d ⟨[[.acc ⟨fp, .read .weak .ret (told.own 0)⟩]], []⟩
  · obtain ⟨y', hy', hy⟩ := ho _ (.head _) fp _ (.head _) hf.2 a' hi
    have e : (told.own 0).loaded w (pick.num 0) = a' := by
      rw [hy', Val.loaded, show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; norm_num, ← hl, hy, hl, Nat.mod_eq_of_lt (by assumption)]
    have := (hs.set x ((told.own 0).loaded w (pick.num 0))).next
    rw [e] at this ⊢
    exact .inl ⟨none, some F, _, _, Rest, ⟨hq, ho, hs.mt, rfl⟩, ⟨this.pc, rfl, this.kn, this.rest⟩, by rw [show ((s.set x a').adv).meets = m from hs.mt]; exact cont⟩
  · exact .inr ⟨none, hq, ho⟩

/-- A parameter. -/
theorem Go.param (h : Setup k d) {i w x v : Nat} {a : Src Reg} (q : Var) (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x] a)) (ha : opd 0 b a = some v) (hv : v = 2 ^ 18 * (i + 1) + 0)
    (hq : pars[i]? = some q) (hw : q.size = w) (h0 : 0 < w) (hal : q.align % w = 0) (hw' : w ∣ 2 ^ 18) (cont : Go k d t n (pc + 1) m ((x, k.arg i) :: b) F) : Go k d t (n + 1) pc m b F := by
  subst hv
  have hn : q.name = parName i := by
    have hi : i < 12 := (List.getElem?_eq_some_iff.1 hq).1
    exact (h.dec.shape i hi q hq).2.1
  have hpq : d.params[i]? = some q := by rw [h.params]; exact hq
  have hb := h.parBytes t q hq (o := 0) (n := w) (al := w) (by omega) h0 (Nat.zero_mod _) hal (Nat.mod_eq_zero_of_dvd (hw'.mul_right _))
  refine .fixed h hp hc ha hb ⟨?_, ?_⟩ (by simp) ?_ ?_ cont
  · intro e; have := congrArg List.length e; simp at this; omega
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    exact .inl ⟨q, List.mem_of_getElem? hq, 0 + j, by have := List.mem_range.1 hj; omega, by rw [hn]⟩
  · intro j l hl
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range] at hl
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hl
    rw [← hn, Nat.zero_add]
    exact KLaunch.init_arg h.admits (h.dec.names.sublist (List.filter_sublist.map _)) hpq j
  · have := KLaunch.field_arg h.admits hpq
    rw [Nat.field, pow_zero, Nat.div_one, hw] at this
    rw [← this]; exact Nat.mod_lt _ (by positivity)

/-- The first or the last key of a row. -/
theorem Go.span_ (h : Setup k d) {r x v : Nat} {a : Src Reg} (z : Arr) (hz : z = .first ∨ z = .last) (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .ld .weak (.sp .global) 4 [x] a)) (ha : opd 0 b a = some v) (hv : v = z.addr k + 4 * r) (hr : r < rows k)
    (hlt : k.word (z.addr k + 4 * r) < 2 ^ 32) (cont : Go k d t n (pc + 1) m ((x, k.word (z.addr k + 4 * r)) :: b) F) : Go k d t (n + 1) pc m b F := by
  subst hv
  have hs : z.size k = 4 * rows k := by rcases hz with rfl | rfl <;> rfl
  have hw : k.Written (z.addr k) (z.size k) := h.host.written z (by rcases hz with rfl | rfl <;> simp)
  have h4 : 4 ∣ z.addr k := by rcases hz with rfl | rfl; exacts [h.host.aligned.2.1, h.host.aligned.2.2.1]
  have hb := h.glBytes t (KLaunch.Written.buffer hw) (a := z.addr k + 4 * r) (w := 4) (by omega) (by omega) (by decide) (by omega)
  obtain ⟨-, hlen, hj⟩ := h.gl_get (KLaunch.Written.buffer hw) (a := z.addr k + 4 * r) (w := 4) (by omega) (by omega)
  refine .fixed h hp hc ha hb ⟨fun e => (by rw [e] at hlen; cases hlen), fun l hl => ?_⟩ hlen (fun j l hl => ?_) (by omega) cont
  · obtain ⟨j, hj, hl⟩ := mem_gl hl
    exact .inr ⟨z, hz, 4 * r + j, by omega, by rw [← Nat.add_assoc]; exact hl⟩
  · exact KLaunch.Holds.init h.admits (h.wordHolds hw (by omega) (by omega)) ((hj j l).1 hl).1 ((hj j l).1 hl).2

/-! ## Other lines that make no record -/

/-- A line that makes no record, by its step. -/
theorem Go.quiet (h : Setup k d) {i : Instr Reg} {b' : Regs} {f : State → State} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, i))
    (key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick i = some (⟨[], []⟩, f s)) (hf : ∀ s, At s pc m b → At (f s) (pc + 1) m b')
    (cont : Go k d t n (pc + 1) m b' F) : Go k d t (n + 1) pc m b F :=
  .silent (h.text t) hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hr⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨rfl, b', hf s hs, cont⟩

theorem Go.policy (h : Setup k d) {a : Src Reg} {v : Nat} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .policy a)) (ha : opd 0 b a = some v) (hv : v % 2 ^ 64 ∈ cachePolicies) (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b F :=
  .quiet h (f := TState.adv) hp hc (fun s hs _ _ => by
    have hv' : (env k d t).policy (v % 2 ^ 64) = true := by change (cachePolicies.contains _ || _) = true; rw [List.contains_iff_mem.2 hv]; rfl
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hv', ↓reduceIte]; rfl) (fun _ hs => hs.next) cont
/-- The five maps, as the contract places them. -/
abbrev maps_ (k : KLaunch) : List (Nat × Tmap) := five k (Arr.query.addr k) (Arr.queryScale.addr k) (Arr.key.addr k) (Arr.keyScale.addr k) (Arr.weight.addr k)
theorem Go.prefetch (h : Setup k d) {a : Src Reg} {v : Nat} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .prefetchMap a)) (ha : opd 0 b a = some v) (hv : ((maps_ k).lookup v).isSome = true) (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b F := by
  have hm : ((env k d t).tmap v).isSome = true := by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hv
    rw [h.tmap t hu]; rfl
  exact .quiet h (f := TState.adv) hp hc (fun s hs _ _ => by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hm, true_or, ↓reduceIte]; rfl) (fun _ hs => hs.next) cont
/-- The end. -/
theorem Go.exit (h : Setup k d) (hc : line pc = (none, .exit)) (hp : Nat.blt pc 1848 = true) : Go k d t (n + 2) pc m b [] := by
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hr⟩ _ => ?_
  cases hr
  refine .inl ⟨none, some [], _, [], (fun _ => True), ⟨⟨rfl, .inr ⟨_, rfl, trivial⟩⟩, fun _ h => ?_, hs.mt, rfl⟩, ⟨rfl, rfl, nofun, trivial⟩, fun s' hs' => .inl ⟨⟨rfl, ?_⟩, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 h
    intro _ _ h; cases List.mem_singleton.1 h
  · simp [Exited, hs'.pc]
  · exact Exited.stuck (by simp [Exited, hs'.pc])
end Lachesis.SparseScores.Pf.Trip
