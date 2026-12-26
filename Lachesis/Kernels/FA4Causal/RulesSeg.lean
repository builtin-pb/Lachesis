import Kernels.FA4Causal.Rules
import Proofs.Kit.AluTotal
import Proofs.Kit.ApproxTotal
import Proofs.Kit.Flow.Arith

/-! # The lines that make no record

A stretch of arithmetic goes by in one step (`Go.seg`): `segOk` sees that every register read has been written, and `eqs` hands back what the lines `tr` compute, as equations between registers.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m tt j s : Nat} {b : Regs} {F : List Entry}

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
theorem seg_run (h : Setup k d q) : ∀ {len pc S S' : Nat} {s : State}, segOk line len pc S = some S' → pc + len ≤ 5840 → At s pc m [] → Held S s →
    (∀ z, At z (pc + len) m [] → Held S' z → Same S s z → (∀ p, pc ≤ p → p < pc + len → Left (env k d t) z (line p).2) → Sim k d q t n z F) → Sim k d q t (n + len) s F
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
      refine ⟨none, F, by rw [e2]; exact (script k d q t).idles _ F, ?_⟩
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
theorem look_val (h : Setup k d q) (hk : Knows z b) (hf : ∀ r v, z.regs r = some v → f r = v) {a : Src Nat} {v : Nat} (ha : z.val (env k d t) a = some v) : look b f a = v := by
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
theorem look_vals (h : Setup k d q) (hk : Knows z b) (hf : ∀ r v, z.regs r = some v → f r = v) : ∀ {as : List (Src Nat)} {ns : List Nat}, as.mapM (z.val (env k d t)) = some ns → as.map (look b f) = ns
  | [], _, ha => by cases ha; rfl
  | a :: as, ns, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
    obtain ⟨v, hv, vs, hvs, rfl⟩ := ha
    rw [List.map_cons, look_val h hk hf hv, look_vals h hk hf hvs]

theorem left_eq (h : Setup k d q) (hk : Knows z b) (hf : ∀ r v, z.regs r = some v → f r = v) {p : Nat} (hl : Left (env k d t) z (line p).2) : eqAt b f p := by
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
theorem Go.seg (h : Setup k d q) (len : Nat) (ks tr want : List Nat) (hk : b.map Prod.fst = ks)
    (hc : (Nat.ble (pc + len) 5840 && tr.all (fun p => Nat.ble pc p && Nat.blt p (pc + len)) && (segOk line len pc (bitsOf ks)).any fun S => want.all fun r => S.testBit r && !(bitsOf ks).testBit r) = true)
    (cont : ∀ f : Nat → Nat, eqs b f tr → Go k d q t n (pc + len) m (want.map (fun r => (r, f r)) ++ b) F) : Go k d q t (n + len) pc m b F := fun s hs => by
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

/-- `w` bytes of parameter `i` from `o` on. -/
def parFp (i o w : Nat) : Fp := (List.range w).map fun j => .byte (parName i) none (o + j)

theorem parName_of {i : Nat} {v : Var} (hv : pars[i]? = some v) : v.name = parName i :=
  (par_shape i (by have : pars.length = 30 := rfl
                   have := (List.getElem?_eq_some_iff.1 hv).1; omega) v hv).2.1

theorem parFp_fixed {i o w : Nat} {v : Var} (hv : pars[i]? = some v) (ho : o + w ≤ v.size) : ∀ l ∈ parFp i o w, Fixed l := fun l hl => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  exact ⟨v, List.mem_of_getElem? hv, o + j, by have := List.mem_range.1 hj; omega, by rw [parName_of hv]⟩

/-- What was heard of a parameter's bytes is its number. -/
theorem heard_par (h : Setup k d q) {i o w j : Nat} {v : Var} {r : Rec} {st : List (Ev Loc)} {u : Val} (hv : pars[i]? = some v) (ho : o + w ≤ v.size) (hr : Heard k d r) (hs : st ∈ r.own)
    (hm : Ev.acc ⟨parFp i o w, .read .weak .ret u⟩ ∈ st) : u.loaded w j = (k.arg i).field o w := by
  have hn : (d.params.map (·.name)).Nodup := h.dec.names.sublist (List.filter_sublist.map _)
  have hq : d.params[i]? = some v := by rw [h.params]; exact hv
  obtain ⟨y, rfl, hy⟩ := hr st hs _ _ hm (parFp_fixed hv ho) (k.arg i / 256 ^ o) fun j l hl => by
    simp only [parFp, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range] at hl
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hl
    rw [← parName_of hv, KLaunch.init_arg h.admits hn hq, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show (parFp i o w).length = w by simp [parFp]] at hy
  rw [Val.loaded, Nat.field, ← hy, show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; rfl]

/-- A field of a parameter. -/
theorem Go.par (h : Setup k d q) {w x a i o : Nat} {v : Var} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x] (.imm a))) (ea : a = 2 ^ 18 * (i + 1) + o) (hv : pars[i]? = some v)
    (ho : o + w ≤ v.size ∧ 0 < w ∧ o % w = 0 ∧ v.align % w = 0 ∧ 2 ^ 18 * (i + 1) % w = 0) (hw : w = 1 ∨ w = 4 ∨ w = 8) (cont : Go k d q t n (pc + 1) m ((x, (k.arg i).field o w) :: b) F) : Go k d q t (n + 1) pc m b F := by
  subst ea
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  have he : (env k d t).bytes (.sp .param) w w (2 ^ 18 * (i + 1) + o) = some (parFp i o w) := h.parBytes t v hv h1 h2 h3 h4 h5
  have key : ∀ s told pick, Instr.step (env k d t) s told pick (.ld .weak (.sp .param) w [x] (.imm (2 ^ 18 * (i + 1) + o))) =
      some (⟨[[.acc ⟨parFp i o w, .read .weak .ret (told.own 0)⟩]], []⟩, (s.set x ((told.own 0).loaded w (pick.num 0))).adv) := fun s told pick => by
    simp only [Instr.step, loadStep, show s.val (env k d t) (.imm (2 ^ 18 * (i + 1) + o)) = some (2 ^ 18 * (i + 1) + o) from rfl, List.length_singleton, Env.elems_one, he, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, key s _ _⟩) fun s r z hs ⟨told, pick, hr⟩ _ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s told pick).symm.trans hr))
  have quiet : Quiet ⟨[[.acc ⟨parFp i o w, .read .weak .ret (told.own 0)⟩]], []⟩ := ⟨rfl, .inr ⟨_, rfl, fun y hy => by
    cases List.mem_singleton.1 hy
    exact ⟨by simp [parFp]; omega, parFp_fixed hv h1⟩⟩⟩
  by_cases hh : Heard k d ⟨[[.acc ⟨parFp i o w, .read .weak .ret (told.own 0)⟩]], []⟩
  · refine .inl ⟨none, F, pc + 1, _, Rest, ⟨quiet, hh, hs.mt, rfl⟩, ?_, by change Go k d q t n (pc + 1) s.meets _ F; rw [hs.mt]; exact cont⟩
    · have := (hs.set x ((told.own 0).loaded w (pick.num 0))).next
      rw [heard_par h hv h1 hh (.head _) (.head _)] at this ⊢
      exact ⟨this.pc, rfl, this.kn, this.rest⟩
  · exact .inr ⟨none, quiet, hh⟩

/-- Two bytes of a parameter. -/
theorem Go.par2 (h : Setup k d q) {x y a i o : Nat} {v : Var} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .param) 1 [x, y] (.imm a))) (ea : a = 2 ^ 18 * (i + 1) + o) (hv : pars[i]? = some v)
    (ho : o + 2 ≤ v.size ∧ o % 2 = 0) (hxy : x ≠ y) (cont : Go k d q t n (pc + 1) m ((y, (k.arg i).field (o + 1) 1) :: (x, (k.arg i).field o 1) :: b) F) : Go k d q t (n + 1) pc m b F := by
  subst ea
  obtain ⟨h1, h2⟩ := ho
  have al : v.align % 2 = 0 := (by decide : ∀ v ∈ pars, v.align % 2 = 0) v (List.mem_of_getElem? hv)
  have he : (env k d t).elems (.sp .param) 1 2 (2 ^ 18 * (i + 1) + o) = some [parFp i o 1, parFp i (o + 1) 1] := by
    have e0 := h.par t v hv (show o < v.size by omega) (al := 2) h2 al (by omega)
    have e1 := h.par t v hv (show o < v.size by omega) (al := 1) (Nat.mod_one _) (Nat.mod_one _) (Nat.mod_one _)
    have e2 := h.par t v hv (show o + 1 < v.size by omega) (al := 1) (Nat.mod_one _) (Nat.mod_one _) (Nat.mod_one _)
    rw [← Nat.add_assoc] at e2
    generalize 2 ^ 18 * (i + 1) + o = A at e0 e1 e2 ⊢
    simp [Env.elems, e0, e1, e2, List.range_succ, parFp, guard]
  have key : ∀ s told pick, Instr.step (env k d t) s told pick (.ld .weak (.sp .param) 1 [x, y] (.imm (2 ^ 18 * (i + 1) + o))) =
      some (⟨[[.acc ⟨parFp i o 1, .read .weak .ret (told.own 0)⟩, .acc ⟨parFp i (o + 1) 1, .read .weak .ret (told.own 1)⟩]], []⟩, ((s.set x ((told.own 0).loaded 1 (pick.num 0))).set y ((told.own 1).loaded 1 (pick.num 1))).adv) := fun s told pick => by
    simp only [Instr.step, loadStep, show s.val (env k d t) (.imm (2 ^ 18 * (i + 1) + o)) = some (2 ^ 18 * (i + 1) + o) from rfl, List.length_cons, List.length_nil, Nat.zero_add, he, Option.bind_eq_bind, Option.bind_some]; rfl
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, key s _ _⟩) fun s r z hs ⟨told, pick, hr⟩ _ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s told pick).symm.trans hr))
  have quiet : Quiet ⟨[[.acc ⟨parFp i o 1, .read .weak .ret (told.own 0)⟩, .acc ⟨parFp i (o + 1) 1, .read .weak .ret (told.own 1)⟩]], []⟩ := ⟨rfl, .inr ⟨_, rfl, fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨by simp [parFp], parFp_fixed hv (by omega)⟩
    · exact ⟨by simp [parFp], parFp_fixed hv (by omega)⟩⟩⟩
  by_cases hh : Heard k d ⟨[[.acc ⟨parFp i o 1, .read .weak .ret (told.own 0)⟩, .acc ⟨parFp i (o + 1) 1, .read .weak .ret (told.own 1)⟩]], []⟩
  · refine .inl ⟨none, F, pc + 1, _, Rest, ⟨quiet, hh, hs.mt, rfl⟩, ?_, by change Go k d q t n (pc + 1) s.meets _ F; rw [hs.mt]; exact cont⟩
    · have := ((hs.set x ((told.own 0).loaded 1 (pick.num 0))).set y ((told.own 1).loaded 1 (pick.num 1))).next
      rw [heard_par h hv (by omega) hh (.head _) (.head _), heard_par h hv (by omega) hh (.head _) (.tail _ (.head _))] at this ⊢
      exact ⟨this.pc, rfl, this.kn, this.rest⟩
  · exact .inr ⟨none, quiet, hh⟩

/-! ## Other lines that make no record -/

/-- A line that makes no record, by its step. -/
theorem Go.quiet (h : Setup k d q) {i : Instr Reg} {b' : Regs} {f : State → State} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i))
    (key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick i = some (⟨[], []⟩, f s)) (hf : ∀ s, At s pc m b → At (f s) (pc + 1) m b')
    (cont : Go k d q t n (pc + 1) m b' F) : Go k d q t (n + 1) pc m b F :=
  .silent (h.text t) hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hr⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨rfl, b', hf s hs, cont⟩

/-- `mapa` to the only block of the cluster. -/
theorem Go.mapa (h : Setup k d q) {x v : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .mapa x a (.imm 0))) (ha : opd 0 b a = some v) (hv : v < 2 ^ 24)
    (cont : Go k d q t n (pc + 1) m ((x, v) :: b) F) : Go k d q t (n + 1) pc m b F :=
  .quiet h (f := fun s => (s.set x v).adv) hp hc (fun s hs _ _ => by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, show s.val (env k d t) (.imm 0) = some 0 from rfl, Option.bind_eq_bind, Option.bind_some, h.mapa t hv]; rfl) (fun _ hs => (hs.set _ _).next) cont
theorem Go.policy (h : Setup k d q) {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .policy a)) (ha : opd 0 b a = some 0) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b F :=
  .quiet h (f := TState.adv) hp hc (fun s hs _ _ => by
    have hv : (env k d t).policy (0 % 2 ^ 64) = true := rfl
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hv, ↓reduceIte]; rfl) (fun _ hs => hs.next) cont
/-- The generic address of the map of an input, and of the output (`3`). -/
def mapAt (i : Nat) : Nat := paramGeneric + 2 ^ 18 * (i + 6)
theorem Go.prefetch (h : Setup k d q) {a : Src Reg} {i : Nat} (hi : i < 4) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .prefetchMap a)) (ha : opd 0 b a = some (mapAt i)) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b F := by
  have hm : ((env k d t).tmap (mapAt i)).isSome = true := by
    have : (q.placed.lookup (mapAt i)).isSome = true := by interval_cases i <;> rfl
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this
    rw [h.tmap t hu]; rfl
  exact .quiet h (f := TState.adv) hp hc (fun s hs _ _ => by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hm, true_or, ↓reduceIte]; rfl) (fun _ hs => hs.next) cont
/-- Was a block cancelled? -/
theorem Go.query (h : Setup k d q) {x v : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .clcQuery x a 64 none)) (ha : opd 0 b a = some v)
    (cont : Go k d q t n (pc + 1) m ((x, (v.testBit 64).toNat) :: b) F) : Go k d q t (n + 1) pc m b F :=
  .quiet h (f := fun s => (s.set x (v.testBit 64).toNat).adv) hp hc (fun s hs _ _ => by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some]; rfl) (fun _ hs => (hs.set _ _).next) cont
/-- And which. The register keeps the 0 that it had if none was. -/
theorem Go.which (h : Setup k d q) {x v g w pos len : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (g, true), .clcQuery x a 64 (some (pos, len)))) (ha : opd 0 b a = some v)
    (hg : b.lookup g = some w) (hw : w ≠ 0 → v.testBit 64 = true) (hx : b.lookup x = some 0)
    (cont : Go k d q t n (pc + 1) m ((x, if w = 0 then 0 else bits v pos len) :: b) F) : Go k d q t (n + 1) pc m b F := by
  by_cases h0 : w = 0
  · rw [ite_eq_left h0] at cont
    refine .skip (h.text t) hp hc (fun s hs => by rw [hs.guard hg, h0]; rfl) fun s hs => cont s ⟨hs.pc, hs.mt, fun r u hr => ?_, hs.rest⟩
    rw [List.lookup_cons] at hr
    split at hr
    · rename_i e; cases hr; cases beq_iff_eq.1 e; exact hs.kn hx
    · exact hs.kn hr
  · rw [ite_eq_right h0] at cont
    have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.clcQuery x a 64 (some (pos, len))) = some (⟨[], []⟩, (s.set x (bits v pos len)).adv) := fun s hs _ _ => by
      simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hw h0, ↓reduceIte]; rfl
    refine .silent (pc' := pc + 1) (h.text t) hp hc (fun s hs => by rw [hs.guard hg]; simp [h0]) (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hr⟩ => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨rfl, _, (hs.set _ _).next, cont⟩
/-- The end. -/
theorem Go.exit (h : Setup k d q) (hc : line pc = (none, .exit)) (hp : Nat.blt pc 5840 = true) : Go k d q t (n + 2) pc m b [] := by
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hr⟩ _ => ?_
  cases hr
  refine .inl ⟨none, [], _, [], (fun _ => True), ⟨⟨rfl, .inr ⟨_, rfl, fun x hx => (by cases List.mem_singleton.1 hx; trivial)⟩⟩, fun _ h => ?_, hs.mt, rfl⟩, ⟨rfl, rfl, nofun, trivial⟩, fun s' hs' => .inl ⟨⟨rfl, ?_⟩, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 h
    intro _ _ h; cases List.mem_singleton.1 h
  · simp [Exited, hs'.pc]
  · exact Exited.stuck (by simp [Exited, hs'.pc])
end Lachesis.FA4Causal
