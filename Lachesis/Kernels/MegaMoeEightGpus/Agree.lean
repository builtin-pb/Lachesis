import Kernels.MegaMoeEightGpus.UnOk
import Kernels.MegaMoeEightGpus.Crew
import Kernels.MegaMoeEightGpus.Steps

/-! # The lanes of a warp meet at the same lines

Two lanes of a warp that have made as many meetings, each of which went well, are at one line and share its numbers; the reads that `infoLoad` names are a premise. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-! ## Two lanes -/

variable {ρ ρ' : Valuation} {b : Bk} {s s' z z' : State} {r r' : Rec} {p : Nat}

/-- The two valuations agree on what lanes share. -/
def Same (ρ ρ' : Valuation) : Prop := ∀ v, sharedVar v = true → ρ v = ρ' v

theorem Same.tm (h : Same ρ ρ') : ∀ {t : Term}, un.tm t = true → t.eval ρ = t.eval ρ'
  | .lit _, _ => rfl
  | .var v, hv => h v hv
  | .unary _ x, hv => by simp only [Term.eval]; rw [h.tm (t := x) hv]
  | .part x _ _, hv => by simp only [Term.eval]; rw [h.tm (t := x) hv]
  | .disp x _ _, hv => by simp only [Term.eval]; rw [h.tm (t := x) hv]
  | .binary _ x y, hv => by
    simp only [Un.tm, Bool.and_eq_true] at hv
    simp only [Term.eval]; rw [h.tm hv.1, h.tm hv.2]
  | .ternary _ x y w, hv => by
    simp only [Un.tm, Bool.and_eq_true] at hv
    simp only [Term.eval]; rw [h.tm hv.1.1, h.tm hv.1.2, h.tm hv.2]

/-- Two lanes of one warp find the same: the code, the window, the words of their meetings. -/
structure Mates (e e' : Env Nat Loc) : Prop where
  code : Text e
  code' : Text e'
  len : e.code.length = e'.code.length
  win : e.window = e'.window
  lt : e.window < 2 ^ 32
  meet : e.meet = e'.meet
  own : ∀ v, sharedVar v = true → first e v = first e' v
  base : e.start.meets = e'.start.meets
  entry : e.entry = e'.entry
  elects : e.elected = e'.elected

variable {e e' : Env Nat Loc}

/-- What the premises say of a number that a line gives: read alike by both lanes. -/
def Alike (p : Nat) (s' z' : State) : Prop := ∀ (k d : Nat), (Instr.dsts (line p).2)[k]? = some d → sharedVar (ans p k) = true → s'.regs d = z'.regs d

theorem Same.bump (h : Same ρ ρ') (ha : Alike p s' z') : Same (MegaMoeEightGpus.bump p s' ρ) (MegaMoeEightGpus.bump p z' ρ') := by
  intro v hv
  simp only [MegaMoeEightGpus.bump]
  split
  · rename_i hr
    cases hd : (Instr.dsts (line p).2)[v - ans p 0]? with
    | none => rfl
    | some d =>
      have := ha (v - ans p 0) d hd (by rw [show ans p (v - ans p 0) = v by unfold ans at *; omega]; exact hv)
      simp only [Option.bind_some, this]
  · exact h v hv

theorem Same.alone (h : Same ρ ρ') (hp : p < len) (hn : un.cv p = false) : Same (MegaMoeEightGpus.bump p s' ρ) ρ' := by
  intro v hv
  simp only [MegaMoeEightGpus.bump]
  split
  · rename_i hr
    exfalso
    have hk : v - ans p 0 < 8 := by unfold ans at *; omega
    have hv' : sharedVar (ans p (v - ans p 0)) = true := by rw [show ans p (v - ans p 0) = v by unfold ans at *; omega]; exact hv
    have h1 := List.all_eq_true.1 (extra hp) _ (List.mem_range.2 hk)
    rw [hv', Bool.not_true, Bool.false_or, blt_dec, decide_eq_true_eq] at h1
    have h2 := line_unif hp
    unfold Un.lineU at h2
    generalize hl : line p = l at h1 h2; obtain ⟨g, i⟩ := l
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h2
    have h3 := h2.1 _ h1
    rw [hn] at h3
    rcases h3 with h3 | h3
    · exact Bool.false_ne_true (h3.symm.trans hv')
    · exact Bool.false_ne_true h3.1
  · exact h v hv

/-- Entering a line whose own numbers no lanes share. -/
theorem Same.enter0 (h : Same ρ ρ') {q : Nat} (hq : un.noPhi q = true) : Same (enter q s ρ) ρ' := by
  intro v hv
  rw [enter_other (fun B hB => ?_)]
  · exact h v hv
  · unfold Un.noPhi at hq; rw [hB] at hq
    by_contra ho
    simp only [owns, Bool.not_eq_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ho
    have := List.all_eq_true.1 hq (v - B.lo) (List.mem_range.2 (by omega))
    rw [show B.lo + (v - B.lo) = v by omega] at this
    rw [show un.uv v = true from hv] at this; cases this
theorem Same.symm (h : Same ρ ρ') : Same ρ' ρ := fun v hv => (h v hv).symm

theorem regOf_mem {v x : Nat} : ∀ {b : Bk}, regOf v b = some x → (x, Term.var v) ∈ b
  | [], h => by cases h
  | (y, t) :: b, h => by
    cases t with
    | var w =>
      simp only [regOf, beq_dec] at h
      by_cases hv : v = w
      · subst hv; simp at h; subst h; exact .head _
      · simp [hv] at h; exact .tail _ (regOf_mem h)
    | _ => exact .tail _ (regOf_mem h)

/-- Entering a line together. -/
theorem Same.enter (h : Same ρ ρ') {q : Nat} {m : May} (hq : un.phiOk b m q = true) (h1 : Has ρ b s) (h2 : Has ρ' b s') (g1 : HasM ρ b m s) (g2 : HasM ρ' b m s') : Same (enter q s ρ) (MegaMoeEightGpus.enter q s' ρ') := by
  intro v hv
  simp only [MegaMoeEightGpus.enter]
  split
  · rename_i B hB
    cases ho : owns B v with
    | false => exact h v hv
    | true =>
      simp only [Bool.cond_true]
      cases hr : regOf v B.all with
      | none => rfl
      | some x =>
        unfold Un.phiOk at hq; rw [hB] at hq
        have := List.all_eq_true.1 hq _ (regOf_mem hr)
        simp only [ho, show un.uv v = true from hv, Bool.and_self, Bool.not_true, Bool.false_or] at this
        split at this
        · rename_i u hu
          simp only [Option.bind_some, h1 hu, h2 hu, Option.getD_some]
          exact h.tm this
        · rename_i hu
          split at this
          · rename_i u l hl
            simp only [Option.bind_some, (g1 x u l (find_mem hl) hu).1, (g2 x u l (find_mem hl) hu).1]
            exact h.tm this
          · cases this
  · exact h v hv

/-- The lines whose numbers the lanes share by a premise. -/
def Spec (p : Nat) : Prop := infoLoad p = true ∨ p = 3092 ∨ ∃ g sem k ds a, line p = (g, .ld sem (.sp .param) k ds a)

theorem Same.src (h : Same ρ ρ') {a : Src Nat} (hs : un.src b a = true) : ∃ t, rd b a = some t ∧ t.eval ρ = t.eval ρ' := by
  unfold Un.src at hs
  split at hs
  · rename_i t ht; exact ⟨t, ht, h.tm hs⟩
  · cases hs

theorem Same.srcs (h : Same ρ ρ') : ∀ {as : List (Src Nat)} {ts : List Term}, as.all (un.src b) = true → as.mapM (rd b) = some ts → ts.map (Term.eval ρ) = ts.map (Term.eval ρ')
  | [], ts, _, ht => by cases ht; rfl
  | a :: as, ts, hs, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    obtain ⟨t, h1, us, h2, rfl⟩ := ht
    rw [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨t', h3, h4⟩ := h.src hs.1
    obtain rfl := Option.some.inj (h1.symm.trans h3)
    simp only [List.map_cons, h4, h.srcs hs.2 h2]

/-- What each lane heard at a meeting both came to. -/
def Heard (r r' : Rec) : Prop := ∀ {l o o' y y'}, MeetR r l o y → MeetR r' l o' y' → (∃ q x, y q = some x) ∧ y = y'

theorem meets_tog {p : Nat} (hp : p < len) (hm : (line p).2.mask.isSome) : together p = true := by
  have hu := line_unif hp
  by_contra hn
  unfold Un.lineU at hu
  generalize line p = l at hu hm; obtain ⟨g, i⟩ := l
  simp only [show un.cv p = false from Bool.not_eq_true _ ▸ hn, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none] at hu
  rw [hu.2.1] at hm; cases hm

/-- **A meeting's line** has no guard, and its mask names all lanes. -/
theorem Nx.masks (N : Nx e ρ s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hm : i.mask.isSome) : g = none ∧ ∃ m v, i.mask = some m ∧ s.val e m = some v ∧ v % 2 ^ 32 = full := by
  have hc := meets_tog N.lt (by rw [hl]; exact hm)
  have hu := line_unif N.lt
  unfold Un.lineU at hu
  rw [hl] at hu
  simp only [show un.cv s.pc = true from hc, ↓reduceIte] at hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hu
  obtain ⟨⟨hg, -⟩, hw⟩ := hu.2.1.resolve_left (by intro h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hm; cases hm)
  refine ⟨Option.isNone_iff_eq_none.1 hg, ?_⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hm
  unfold Un.whole at hw
  rw [ha] at hw
  simp only at hw
  split at hw
  · rename_i n hn
    exact ⟨a, n, ha, rd_ok N.win N.lt32 N.on.2 hn, by simpa [beq_dec] using hw⟩
  · rename_i n hn
    exact ⟨a, _, ha, rd_ok N.win N.lt32 N.on.2 hn, by simpa [beq_dec, Term.eval, AluOp.apply] using hw⟩
  · cases hw
theorem Nx.whole (N : Nx e ρ s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hm : i.mask.isSome) : i.maskAt e s = full := by
  obtain ⟨-, m, v, h1, h2, h3⟩ := N.masks hl hm
  simp only [Instr.maskAt, h1, Option.bind_some, h2, Option.getD_some, h3]

theorem meet_gives {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hf : r.fails = false) : ∃ u, so = some u ∧ s'.regs = u.regs ∧ MeetR r (e.meet (i.maskAt e s) s.meets) ⟨s.pc, x⟩ told.ins := by
  obtain ⟨-, h1, h2⟩ := meetStep_read h
  cases hk : (MeetOk s told.ins && ok) with
  | false =>
    exfalso
    simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h1
    rw [← h1] at hf; simp [StepOut.fail, StepOut.fails] at hf
  | true =>
    simp only [hk, ↓reduceIte] at h1 h2
    cases so with
    | none => exfalso; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1; rw [← h1] at hf; simp [StepOut.fail, StepOut.fails] at hf
    | some u =>
      simp only [Option.isSome_some, ↓reduceIte] at h1
      exact ⟨u, rfl, by rw [← h2]; rfl, by rw [← h1]; exact ⟨0, 0, rfl⟩⟩

/-- **At a line where the lanes are together** what it gives that they share is given alike. -/
theorem alike_step (N : Nx e ρ s r s') (N' : Nx e' ρ' z r' z') (hm : e.meet = e'.meet) (he : e.elected = e'.elected) (hp : s.pc = z.pc) (hmt : s.meets = z.meets) (h : Same ρ ρ')
    (hg : (line s.pc).2.mask.isSome → r.fails = false ∧ r'.fails = false ∧ Heard r r') (hS : Spec s.pc → Alike s.pc s' z') : Alike s.pc s' z' := by
  by_cases hsp : Spec s.pc
  · exact hS hsp
  intro k d hd hv
  have hu := line_unif N.lt
  unfold Un.lineU at hu
  generalize hl : line s.pc = l at hu hd hg; obtain ⟨g, i⟩ := l
  have hl' : line z.pc = (g, i) := by rw [← hp]; exact hl
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hu
  have hk := (List.getElem?_eq_some_iff.1 hd).1
  have h1 := (hu.1 k hk).resolve_left (by rw [show un.uv (ans s.pc k) = true from hv]; simp)
  have h1 := h1.2
  unfold Un.gives at h1
  rw [hl] at h1
  split at h1
  · -- shfl
    rename_i heq; cases heq
    rename_i d' q' _ x mk
    simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    obtain ⟨⟨rfl, hne⟩, hx⟩ := h1
    obtain rfl : d' = d := by simpa [Instr.dsts] using hd
    obtain ⟨hf, hf', hh⟩ := hg rfl
    obtain ⟨told, pick, hst⟩ := N.took hl hf
    obtain ⟨told', pick', hst'⟩ := N'.took hl' hf'
    obtain ⟨t, ht, hte⟩ := h.src hx
    simp only [Instr.step, rd_ok N.win N.lt32 N.on.2 ht, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hst
    simp only [Instr.step, rd_ok N'.win N'.lt32 N'.on.2 (hp ▸ ht), Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hst'
    obtain ⟨_, -, _, hb, hst⟩ := hst
    obtain ⟨_, -, _, hb', hst'⟩ := hst'
    cases hb; cases hb'
    obtain ⟨u, h1, h2, h3⟩ := meet_gives hst hf
    obtain ⟨u', h1', h2', h3'⟩ := meet_gives hst' hf'
    obtain ⟨-, he⟩ := hh h3 (by rw [N.whole hl rfl, hm, hmt, ← N'.whole hl' rfl]; exact h3')
    simp only [Option.map_eq_some_iff] at h1 h1'
    obtain ⟨o, h4, rfl⟩ := h1
    obtain ⟨o', h4', rfl⟩ := h1'
    rw [h2, h2']
    simp only [set_regs, hne, ite_false, ite_true]
    have hj : ∀ l l' b, (shflSrc .idx l b 31).1 = (shflSrc .idx l' b 31).1 := fun l l' b => by
      have : ∀ l, (shflSrc .idx l b 31) = (b % 32, true) := fun l => by
        have h31 : ∀ x, x &&& 31 = x % 32 := fun x => Nat.and_two_pow_sub_one_eq_mod x 5
        simp only [shflSrc, Nat.zero_div, Nat.zero_mod, Nat.and_zero, Nat.zero_or, show (31 / 256) % 32 = 0 from rfl, Nat.sub_zero, h31, Nat.mod_mod, show 31 % 32 = 31 from rfl, show b % 32 ≤ 31 by omega, decide_true, ite_true]
      rw [this, this]
    have : told.ins ⟨(shflSrc .idx e.lane (t.eval ρ) 31).1 % 32, Nat.mod_lt _ (by decide)⟩ = told'.ins ⟨(shflSrc .idx e'.lane (t.eval ρ') 31).1 % 32, Nat.mod_lt _ (by decide)⟩ := by
      rw [he]; congr 2; rw [hte, hj e.lane e'.lane]
    rw [h4, h4'] at this
    cases this; rfl
  · -- redux
    rename_i heq; cases heq
    simp only [beq_dec, decide_eq_true_eq] at h1; subst h1
    obtain ⟨hf, hf', hh⟩ := hg rfl
    obtain ⟨told, pick, hst⟩ := N.took hl hf
    obtain ⟨told', pick', hst'⟩ := N'.took hl' hf'
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst hst'
    obtain ⟨_, -, hst⟩ := hst
    obtain ⟨_, -, hst'⟩ := hst'
    obtain ⟨u, h1, h2, h3⟩ := meet_gives hst hf
    obtain ⟨u', h1', h2', h3'⟩ := meet_gives hst' hf'
    obtain ⟨-, he⟩ := hh h3 (by rw [N.whole hl rfl, hm, hmt, ← N'.whole hl' rfl]; exact h3')
    cases h1; cases h1'
    simp only [Instr.dsts, List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd
    rw [h2, h2', he]; simp
  · -- vote
    rename_i heq; cases heq
    simp only [beq_dec, decide_eq_true_eq] at h1; subst h1
    obtain ⟨hf, hf', hh⟩ := hg rfl
    obtain ⟨told, pick, hst⟩ := N.took hl hf
    obtain ⟨told', pick', hst'⟩ := N'.took hl' hf'
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst hst'
    obtain ⟨_, -, hst⟩ := hst
    obtain ⟨_, -, hst'⟩ := hst'
    obtain ⟨u, h1, h2, h3⟩ := meet_gives hst hf
    obtain ⟨u', h1', h2', h3'⟩ := meet_gives hst' hf'
    obtain ⟨-, he⟩ := hh h3 (by rw [N.whole hl rfl, hm, hmt, ← N'.whole hl' rfl]; exact h3')
    cases h1; cases h1'
    simp only [Instr.dsts, List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd
    rw [h2, h2', he]; simp
  · -- elect
    rename_i d' q m heq; cases heq
    simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    obtain ⟨⟨rfl, hne⟩, hx⟩ := h1
    obtain ⟨hf, hf', hh⟩ := hg rfl
    obtain ⟨told, pick, hst⟩ := N.took hl hf
    obtain ⟨told', pick', hst'⟩ := N'.took hl' hf'
    obtain ⟨t, ht, hte⟩ := h.src hx
    simp only [Instr.step, rd_ok N.win N.lt32 N.on.2 ht, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hst
    simp only [Instr.step, rd_ok N'.win N'.lt32 N'.on.2 (hp ▸ ht), Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hst'
    obtain ⟨l, h4, hst⟩ := hst
    obtain ⟨l', h4', hst'⟩ := hst'
    rw [← hte, ← he, h4] at h4'
    obtain rfl := Option.some.inj h4'
    obtain ⟨u, h1, h2, h3⟩ := meet_gives hst hf
    obtain ⟨u', h1', h2', h3'⟩ := meet_gives hst' hf'
    cases h1; cases h1'
    simp only [Instr.dsts, List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd
    rw [h2, h2']
    simp only [set_regs, hne, ite_false, ite_true]
  · rename_i heq; cases heq; exact absurd (.inr (.inr ⟨_, _, _, _, _, hl⟩)) hsp
  · rename_i heq; cases heq; exact absurd (.inr (.inr ⟨_, _, _, _, _, hl⟩)) hsp
  · exact absurd (.inl h1) hsp
  · simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h1; exact absurd (.inr (.inl h1.1)) hsp
  · -- arithmetic
    rename_i heq; cases heq
    simp only [Bool.and_eq_true] at h1
    obtain ⟨ts, h2, h3⟩ := N.alu hl h1.1
    obtain ⟨ts', h2', h3'⟩ := N'.alu hl' h1.1
    rw [← hp] at h2'
    obtain rfl := Option.some.inj (h2.symm.trans h2')
    obtain rfl : _ = d := by
      cases k with
      | zero => simpa [Instr.dsts] using hd
      | succ k => simp [Instr.dsts] at hd
    rw [h3, h3', h.srcs h1.2 h2]
  · cases h1

/-- Where a lane may be while the others wait at `j`; `n` is the end. -/
def Hd (n j q : Nat) : Prop := (q = j ∧ together j = true) ∨ (together q = false ∧ joinAt q = j) ∨ n ≤ q

theorem into_hd {n j q : Nat} (hn : n ≤ len) (h : un.into j q = true) : Hd n j q := by
  simp only [Un.into, Bool.or_eq_true, Bool.and_eq_true, beq_dec, decide_eq_true_eq, ble_dec, Bool.not_eq_true'] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
  · exact .inl ⟨h1, h2⟩
  · exact .inr (.inl ⟨h1, h2⟩)
  · exact .inr (.inr (hn.trans h))

/-- Two lanes that are together, or of which one waits where the other will come; `n` is the end of their code. -/
structure Tog (n : Nat) (st st' : Nat → State) (ρ ρ' : Nat → Valuation) (i i' : Nat) : Prop where
  meets : (st i).meets = (st' i').meets
  same : Same (ρ i) (ρ' i')
  cnt : ∀ K, together K = true → cnt st K i = cnt st' K i'
  hd : ∃ j, Hd n j (st i).pc ∧ Hd n j (st' i').pc

section
variable {rs rs' : List Rec} {z z' : State} {st st' : Nat → State} {ρ ρ' : Nat → Valuation}

theorem Tape.nxt (T : Tape e rs z st ρ) (hcode : Text e) (hs : e.window < 2 ^ 32) {i : Nat} (hi : i < rs.length) : ∃ r, rs[i]? = some r ∧ Nx e (ρ i) (st i) r (st (i + 1)) :=
  ⟨rs[i], List.getElem?_eq_getElem hi, T.nx hcode hs (List.getElem?_eq_getElem hi)⟩

/-- One lane goes on where the lanes are apart. -/
theorem Tog.apart {n : Nat} (T : Tape e rs z st ρ) (hcode : Text e) (hen : e.code.length = n) (hs : e.window < 2 ^ 32) {i i' : Nat} (hi : i < rs.length) (h : Tog n st st' ρ ρ' i i') (hn : together (st i).pc = false) : Tog n st st' ρ ρ' (i + 1) i' := by
  obtain ⟨r, hr, N⟩ := T.nxt hcode hs hi
  have hu := line_unif N.lt
  unfold Un.lineU at hu
  have h0 := N.meets0
  have hto := N.to
  generalize line (st i).pc = l at hu h0 hto; obtain ⟨g, i0⟩ := l
  simp only [show un.cv (st i).pc = false from hn, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hu
  have hc : ∀ K, together K = true → MegaMoeEightGpus.cnt st K (i + 1) = MegaMoeEightGpus.cnt st' K i' := fun K hK => by
    rw [← h.cnt K hK]; simp only [MegaMoeEightGpus.cnt]
    rw [ite_eq_right (by rintro rfl; rw [hn] at hK; cases hK), Nat.add_zero]
  obtain ⟨j, h1, h2⟩ := h.hd
  have hj : joinAt (st i).pc = j := by
    rcases h1 with ⟨h3, h4⟩ | ⟨-, h3⟩ | h3
    · rw [h3, h4] at hn; cases hn
    · exact h3
    · have := N.in_code; omega
  have hmv := T.move hi
  refine ⟨(h0 hu.2.1).trans h.meets, ?_, hc, ?_⟩
  · rw [hmv]
    have h5 := h.same.alone (s' := st (i + 1)) N.lt hn
    rcases hto with h6 | h6
    · exact h5.enter0 (hu.2.2 _ h6).2
    · rw [h6, enter_end hcode]; exact h5
  · refine ⟨j, ?_, h2⟩
    rcases hto with h6 | h6
    · rw [← hj]; exact into_hd (hen ▸ hcode.le) (hu.2.2 _ h6).1
    · exact .inr (.inr (by omega))

theorem line_tog {p : Nat} (hp : p < len) (hc : together p = true) {g : Guard Nat} {i : Instr Nat} (hl : line p = (g, i)) : (i.mask = none ∨ g = none) ∧
    ((∀ q ∈ Warp.succs p g i, un.into (joinAt p) q = true ∧ un.noPhi q = true) ∨
      (∀ c b, isJump i = true → g = some (c, b) → un.src (bankAt p) (.reg c) = true) ∧ ∀ q ∈ Warp.succs p g i, un.phiOk (evolve p (bankAt p)) (mayAt p) q = true) := by
  have hu := line_unif hp
  unfold Un.lineU at hu
  rw [hl] at hu
  simp only [show un.cv p = true from hc, ↓reduceIte] at hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hu
  obtain ⟨-, h1, h2⟩ := hu
  refine ⟨h1.imp Option.isNone_iff_eq_none.1 fun h => Option.isNone_iff_eq_none.1 h.1.1, ?_⟩
  cases g with
  | none =>
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h2
    exact .inr ⟨fun _ _ _ h => (by cases h), List.all_eq_true.1 h2⟩
  | some c =>
    obtain ⟨c, b⟩ := c
    simp only at h2
    split at h2
    · exact .inl fun q hq => by have := List.all_eq_true.1 h2 q hq; rwa [Bool.and_eq_true] at this
    · rename_i hj
      refine .inr ⟨fun c' b' h3 h4 => ?_, List.all_eq_true.1 h2⟩
      cases h4
      simpa [h3] using hj

/-- Both lanes go on where they are together. -/
theorem Tog.both (T : Tape e rs z st ρ) (T' : Tape e' rs' z' st' ρ') (M : Mates e e') {i i' : Nat} {r r' : Rec} (hr : rs[i]? = some r) (hr' : rs'[i']? = some r') (h : Tog e.code.length st st' ρ ρ' i i') (hp : (st i).pc = (st' i').pc) (hc : together (st i).pc = true)
    (hg : (line (st i).pc).2.mask.isSome → r.fails = false ∧ r'.fails = false ∧ Heard r r') (hS : Spec (st i).pc → Alike (st i).pc (st (i + 1)) (st' (i' + 1))) : Tog e.code.length st st' ρ ρ' (i + 1) (i' + 1) := by
  have N := T.nx M.code M.lt hr
  have N' := T'.nx M.code' (M.win ▸ M.lt) hr'
  have ha := alike_step N N' M.meet M.elects hp h.meets h.same hg hS
  have hb := h.same.bump ha
  have hu := fun g i => line_tog N.lt hc (g := g) (i := i)
  have h0 := N.meets0
  have h0' := N'.meets0
  have hto := N.to
  have hto' := N'.to
  have hsh := shape N.lt
  rw [← hp] at h0' hto'
  have hm : (st (i + 1)).meets = (st' (i' + 1)).meets := by
    cases hk : (line (st i).pc).2.mask with
    | none => rw [h0 hk, h0' hk, h.meets]
    | some m =>
      generalize hl : line (st i).pc = l at hu hk hg; obtain ⟨g, i0⟩ := l
      simp only at hk
      have h1 := (hu g i0 rfl).1.resolve_left (by rw [hk]; simp); subst h1
      have h2 := hg (by simp [hk])
      rw [N.meets1 hl (by simp [hk]) h2.1, N'.meets1 (hp ▸ hl) (by simp [hk]) h2.2.1, h.meets]
  have hcn : ∀ K, together K = true → MegaMoeEightGpus.cnt st K (i + 1) = MegaMoeEightGpus.cnt st' K (i' + 1) := fun K hK => by
    simp only [MegaMoeEightGpus.cnt, h.cnt K hK, hp]
  have hmv := T.move (List.getElem?_eq_some_iff.1 hr).1
  have hmv' := T'.move (List.getElem?_eq_some_iff.1 hr').1
  have hout := N.out
  have hout' := N'.out
  have hma := N.out_may
  have hma' := N'.out_may
  rw [← hp] at hmv' hout' hma'
  rw [← M.len] at hto'
  -- the same line next
  have key : (st (i + 1)).pc = (st' (i' + 1)).pc → (∀ q ∈ Warp.succs (st i).pc (line (st i).pc).1 (line (st i).pc).2, un.phiOk (evolve (st i).pc (bankAt (st i).pc)) (mayAt (st i).pc) q = true) → Tog e.code.length st st' ρ ρ' (i + 1) (i' + 1) := by
    intro hq hph
    rcases hto with h6 | h6
    · have hs' : Same (ρ (i + 1)) (ρ' (i' + 1)) := by
        rw [hmv, hmv', ← hq]; exact hb.enter (hph _ h6) hout hout' hma hma'
      refine ⟨hm, hs', hcn, ?_⟩
      cases ht : together (st (i + 1)).pc with
      | true => exact ⟨_, .inl ⟨rfl, ht⟩, .inl ⟨hq.symm, ht⟩⟩
      | false => exact ⟨_, .inr (.inl ⟨ht, rfl⟩), .inr (.inl ⟨hq ▸ ht, by rw [hq]⟩)⟩
    · refine ⟨hm, ?_, hcn, 0, .inr (.inr h6.ge), .inr (.inr (hq ▸ h6).ge)⟩
      rw [hmv, hmv', ← hq, h6, enter_end M.code, enter_end M.code]; exact hb
  generalize hl : line (st i).pc = l at hu hg hto hto' hsh key; obtain ⟨g, i0⟩ := l
  have hl' : line (st' i').pc = (g, i0) := by rw [← hp]; exact hl
  obtain ⟨hmk, hu | ⟨hj, hu⟩⟩ := hu g i0 rfl
  · -- the lanes part
    have side : ∀ {q : Nat}, q ∈ Warp.succs (st i).pc g i0 ∨ q = e.code.length → Hd e.code.length (joinAt (st i).pc) q := fun h6 => by
      rcases h6 with h6 | rfl
      · exact into_hd M.code.le (hu _ h6).1
      · exact .inr (.inr (le_refl _))
    have np : ∀ {q : Nat} {s : State} {ρ : Valuation}, q ∈ Warp.succs (st i).pc g i0 ∨ q = e.code.length → ∀ v, sharedVar v = true → enter q s ρ v = ρ v := fun h6 v hv => by
      rcases h6 with h6 | rfl
      · exact Same.enter0 (fun v _ => rfl) (hu _ h6).2 v hv
      · rw [enter_end M.code]
    refine ⟨hm, ?_, hcn, _, side hto, side hto'⟩
    intro v hv
    rw [hmv, hmv', np hto v hv, np hto' v hv]; exact hb v hv
  · refine key ?_ hu
    unfold shapeOk at hsh
    split at hsh
    · rename_i q heq; cases heq
      rw [(N.goes hl).1, (N'.goes hl').1]
    · rename_i c q heq; cases heq
      obtain ⟨v, h1, h2, -⟩ := N.branch hl
      obtain ⟨v', h1', h2', -⟩ := N'.branch hl'
      obtain ⟨t, h3, h4⟩ := h.same.src (hj _ _ rfl rfl)
      have h5 := N.on.2 h3
      have h5' := N'.on.2 (hp ▸ h3)
      have : v = v' := Option.some.inj (h1.symm.trans (h5.trans (h4 ▸ h5'.symm.trans h1')))
      rw [h2, h2', this, hp]
    · rename_i heq; cases heq; rw [N.ended (.inl hl), N'.ended (.inl hl'), M.len]
    · rename_i heq; cases heq; rw [N.ended (.inr hl), N'.ended (.inr hl'), M.len]
    · rename_i heq; cases heq
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsh
      have hf : i0.holds = false ∨ r.fails = false := hsh.2.elim (fun h => .inr (hg h).1) .inl
      have hf' : i0.holds = false ∨ r'.fails = false := hsh.2.elim (fun h => .inr (hg h).2.1) .inl
      rw [N.straight hl hsh.1 hf, N'.straight hl' hsh.1 hf', hp]

theorem Nx.mono {ρ : Valuation} (N : Nx e ρ s r s') : s.meets ≤ s'.meets := by
  rcases N.next with h | h
  · obtain ⟨g', i', hc, F⟩ := stepFacts h
    rw [F.meets]; omega
  · rw [(N.fails rfl h).2.1]

theorem Tape.mono (T : Tape e rs z st ρ) (hcode : Text e) (hs : e.window < 2 ^ 32) {i : Nat} : ∀ {j : Nat}, i ≤ j → j ≤ rs.length → (st i).meets ≤ (st j).meets
  | 0, h, _ => by rw [show i = 0 by omega]
  | j + 1, h, hj => by
    by_cases hij : i = j + 1
    · rw [hij]
    · obtain ⟨r, -, N⟩ := T.nxt hcode hs (i := j) (by omega)
      exact (T.mono hcode hs (by omega) (by omega)).trans N.mono

/-- A meeting that goes well counts. -/
theorem Nx.counts {ρ : Valuation} (N : Nx e ρ s r s') (hm : (line s.pc).2.mask.isSome) (hf : r.fails = false) : s'.meets = s.meets + 1 := by
  generalize hl : line s.pc = l at hm; obtain ⟨g, i⟩ := l
  have h1 := (line_tog N.lt (meets_tog N.lt (by rw [hl]; exact hm)) hl).1.resolve_left (by intro h; rw [h] at hm; cases hm)
  subst h1; exact N.meets1 hl hm hf

/-- **Two lanes of a warp that come to their `n`-th meeting** come to it at one line and with the same shared numbers, and were together all the way, if the meetings before went well and the reads of `Spec` were alike. -/
theorem agree (T : Tape e rs z st ρ) (T' : Tape e' rs' z' st' ρ') (M : Mates e e') {I I' : Nat} (hI : I < rs.length) (hI' : I' < rs'.length)
    (hm : (line (st I).pc).2.mask.isSome) (hm' : (line (st' I').pc).2.mask.isSome) (hmt : (st I).meets = (st' I').meets)
    (ok : ∀ {i r}, i < I → rs[i]? = some r → (line (st i).pc).2.mask.isSome → r.fails = false)
    (ok' : ∀ {i r}, i < I' → rs'[i]? = some r → (line (st' i).pc).2.mask.isSome → r.fails = false)
    (heard : ∀ {i i' r r'}, i < I → i' < I' → rs[i]? = some r → rs'[i']? = some r' → (st i).meets = (st' i').meets → Heard r r')
    (spec : ∀ {i i'}, i < I → i' < I' → Tog e.code.length st st' ρ ρ' i i' → (st i).pc = (st' i').pc → Spec (st i).pc → Alike (st i).pc (st (i + 1)) (st' (i' + 1))) :
    (Tog e.code.length st st' ρ ρ' I I' ∧ (st I).pc = (st' I').pc) ∧ ∀ i ≤ I, ∃ i' ≤ I', Tog e.code.length st st' ρ ρ' i i' := by
  have lt' : e'.window < 2 ^ 32 := M.win ▸ M.lt
  have hs := M.lt
  have hlen := M.len
  obtain ⟨_, _, N⟩ := T.nxt M.code hs hI
  obtain ⟨_, _, N'⟩ := T'.nxt M.code' lt' hI'
  have hc := meets_tog N.lt hm
  have hc' := meets_tog N'.lt hm'
  have walk : ∀ n i i', i ≤ I → i' ≤ I' → (I - i) + (I' - i') = n → Tog e.code.length st st' ρ ρ' i i' → (Tog e.code.length st st' ρ ρ' I I' ∧ (st I).pc = (st' I').pc) ∧ ∀ j, i ≤ j → j ≤ I → ∃ i' ≤ I', Tog e.code.length st st' ρ ρ' j i' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i i' hi hi' hn h
    have ext : ∀ {a a'}, (a = i ∨ a = i + 1) → a ≤ I → ((Tog e.code.length st st' ρ ρ' I I' ∧ (st I).pc = (st' I').pc) ∧ ∀ j, a ≤ j → j ≤ I → ∃ i' ≤ I', Tog e.code.length st st' ρ ρ' j i') → a' = a → (Tog e.code.length st st' ρ ρ' I I' ∧ (st I).pc = (st' I').pc) ∧ ∀ j, i ≤ j → j ≤ I → ∃ i' ≤ I', Tog e.code.length st st' ρ ρ' j i' := fun {a _} ha _ h2 _ =>
      ⟨h2.1, fun j h3 h4 => by
        by_cases h5 : a ≤ j
        · exact h2.2 j h5 h4
        · obtain rfl : j = i := by omega
          exact ⟨i', hi', h⟩⟩
    by_cases h1 : i < I ∧ together (st i).pc = false
    · exact ext (.inr rfl) h1.1 (ih _ (by omega) (i + 1) i' h1.1 hi' rfl (h.apart T M.code rfl hs (by omega) h1.2)) rfl
    by_cases h2 : i' < I' ∧ together (st' i').pc = false
    · refine ih _ (by omega) i (i' + 1) hi h2.1 rfl ?_
      have h3 : Tog e.code.length st' st ρ' ρ i' i := ⟨h.meets.symm, h.same.symm, fun K hK => (h.cnt K hK).symm, let ⟨j, a, b⟩ := h.hd; ⟨j, b, a⟩⟩
      have h4 := h3.apart T' M.code' M.len.symm lt' (by omega) h2.2
      exact ⟨h4.meets.symm, h4.same.symm, fun K hK => (h4.cnt K hK).symm, let ⟨j, a, b⟩ := h4.hd; ⟨j, b, a⟩⟩
    have t1 : together (st i).pc = true := by
      by_cases h3 : i < I
      · simpa [h3] using h1
      · rw [show i = I by omega]; exact hc
    have t2 : together (st' i').pc = true := by
      by_cases h3 : i' < I'
      · simpa [h3] using h2
      · rw [show i' = I' by omega]; exact hc'
    have l1 : (st i).pc < e.code.length := by obtain ⟨_, _, N⟩ := T.nxt M.code hs (i := i) (by omega); exact N.in_code
    have l2 : (st' i').pc < e.code.length := by obtain ⟨_, _, N⟩ := T'.nxt M.code' lt' (i := i') (by omega); rw [hlen]; exact N.in_code
    have hq : (st i).pc = (st' i').pc := by
      obtain ⟨j, a, b⟩ := h.hd
      rcases a with ⟨a, -⟩ | ⟨a, -⟩ | a
      · rcases b with ⟨b, -⟩ | ⟨b, -⟩ | b
        · rw [a, b]
        · rw [b] at t2; cases t2
        · omega
      · rw [a] at t1; cases t1
      · omega
    by_cases h3 : i < I
    · by_cases h4 : i' < I'
      · have hr := List.getElem?_eq_getElem (l := rs) (i := i) (by omega)
        have hr' := List.getElem?_eq_getElem (l := rs') (i := i') (by omega)
        exact ext (.inr rfl) h3 (ih _ (by omega) (i + 1) (i' + 1) h3 h4 rfl (h.both T T' M hr hr' hq t1 (fun hk => ⟨ok h3 hr hk, ok' h4 hr' (hq ▸ hk), heard h3 h4 hr hr' h.meets⟩) (spec h3 h4 h hq))) rfl
      · obtain rfl : i' = I' := by omega
        exfalso
        obtain ⟨r, hr, N1⟩ := T.nxt M.code hs (i := i) (by omega)
        have h5 := N1.counts (hq ▸ hm') (ok h3 hr (hq ▸ hm'))
        have h6 := T.mono M.code hs (i := i + 1) (j := I) h3 hI.le
        have := h.meets; omega
    · obtain rfl : i = I := by omega
      by_cases h4 : i' < I'
      · exfalso
        obtain ⟨r, hr, N1⟩ := T'.nxt M.code' lt' (i := i') (by omega)
        have h5 := N1.counts (hq ▸ hm) (ok' h4 hr (hq ▸ hm))
        have h6 := T'.mono M.code' lt' (i := i' + 1) (j := I') h4 hI'.le
        have := h.meets; omega
      · obtain rfl : i' = I' := by omega
        exact ⟨⟨h, hq⟩, fun j h5 h6 => ⟨i', le_refl _, by rwa [show j = i by omega]⟩⟩
  have hz : Tog e.code.length st st' ρ ρ' 0 0 := by
    refine ⟨by rw [T.start.1, T'.start.1]; exact M.base, by rw [T.start.2, T'.start.2]; exact M.own, fun _ _ => rfl, ?_⟩
    have h1 : (st 0).pc = e.entry := by rw [T.start.1]; rfl
    have h2 : (st' 0).pc = e.entry := by rw [T'.start.1, M.entry]; rfl
    have : together e.entry = true := by rcases M.code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide +kernel
    exact ⟨_, .inl ⟨h1, this⟩, .inl ⟨h2, this⟩⟩
  exact ⟨(walk _ 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl hz).1, fun i hi => (walk _ 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl hz).2 i (Nat.zero_le _) hi⟩
end

end Lachesis.MegaMoeEightGpus
