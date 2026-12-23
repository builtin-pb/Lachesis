import Proofs.Kit.Warp.LaneStep

/-!
# Two lanes' registers through one step

Agreement of two lanes' registers outside their certified bits (`Agree`, `RAgree`), what two lanes of one warp share
(`Mates`), and **the transfer functions' soundness** (`transfer`): two lanes stepping one instruction from agreeing
states, their meetings reading one nonempty instance and their `.param` reads one number, write every register within
the bits `Cert.outM` certifies. Operands the check finds uniform read one value (`val_eq`), a checked meeting's operand
included (`argOf_eq`). The proof goes arm by arm (`transfer_alu` … `transfer_param`); the operators' bits are
`opM_agree`, one lemma per operator kind, the carries of additions and multiplications `up_agree`.
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {L : Type} [DecidableEq L]

/-! ## Agreement -/

/-- Two lanes' values of a register agree outside the bits `m` (`none`: no constraint): both absent, or both present
and equal in every bit outside `m`. -/
def Agree : Option Nat → Option Nat → Option Nat → Prop
  | none, _, _ => True
  | some _, none, none => True
  | some m, some x, some y => ∀ i, m.testBit i = false → x.testBit i = y.testBit i
  | some _, _, _ => False

theorem agree_zero {a b : Option Nat} : Agree (some 0) a b ↔ a = b := by
  cases a <;> cases b <;> simp only [Agree, Nat.zero_testBit, forall_const, reduceCtorEq, Option.some.injEq]
  exact ⟨Nat.eq_of_testBit_eq, fun h _ => h ▸ rfl⟩

/-- A narrower bound gives agreement under a wider one (`maskLE`). -/
theorem Agree.mono {m m' : Option Nat} (h : maskLE m m' = true) {a b : Option Nat} (ha : Agree m a b) :
    Agree m' a b := by
  cases m' with
  | none => cases a <;> cases b <;> trivial
  | some b' =>
    cases m with
    | none => simp [maskLE] at h
    | some a' =>
      have hab : a' &&& b' = a' := by simpa [maskLE] using h
      cases a <;> cases b <;> simp only [Agree] at ha ⊢
      intro i hi
      apply ha i
      have := congrArg (Nat.testBit · i) hab
      simp only [Nat.testBit_and, hi, Bool.and_false] at this
      exact this.symm

/-- Every register agrees outside its certified bits (`Cert.M`). -/
def RAgree (C : Cert) (s s' : TState Reg) : Prop := ∀ r, Agree (C.M r) (s.regs r) (s'.regs r)

/-- **Two lanes of one warp**, as `meet_sites` meets them: one code, one shared window, and one meeting word per
count, different counts different words. -/
structure Mates (env env' : Env Reg L) : Prop where
  code : env'.code = env.code
  window : env'.window = env.window
  meet : env'.meet = env.meet
  inj : Function.Injective env.meet

/-! ## Bits -/

/-- Two values agree outside the bits `m` (`Agree`'s case of two values, `agree_some`). -/
def AgreeOut (m x y : Nat) : Prop := ∀ i, m.testBit i = false → x.testBit i = y.testBit i

theorem agree_some {m x y : Nat} : Agree (some m) (some x) (some y) ↔ AgreeOut m x y := Iff.rfl

/-- Two numbers agreeing below bit `k` agree modulo `2^k`. -/
theorem mod_eq_of_agree {k x y : Nat} (h : ∀ i < k, x.testBit i = y.testBit i) : x % 2 ^ k = y % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi, h i hi]
  · simp [hi]

/-! ## Carries (`up`) -/

/-- `m` has no set bit below `log2 (m ^^^ (m - 1))`, its lowest set bit, where `up`'s carries start. -/
theorem mod_low (m : Nat) : m % 2 ^ Nat.log2 (m ^^^ (m - 1)) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k, _, ⟨q, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have h1 := Nat.one_le_two_pow (n := k)
  have e1 : 2 ^ k * (2 * q + 1) = 2 ^ (k + 1) * q + 2 ^ k := by rw [Nat.pow_succ]; ring
  have e2 : 2 ^ k * (2 * q + 1) - 1 = 2 ^ (k + 1) * q + (2 ^ k - 1) := by rw [e1]; omega
  have hp : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hlt : (2 ^ k * (2 * q + 1)) ^^^ (2 ^ k * (2 * q + 1) - 1) < 2 ^ (k + 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    rw [Nat.testBit_xor, e2, e1, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_two_pow_mul_add _ (by omega)]
    simp [Nat.not_lt.2 hj]
  have hle : Nat.log2 ((2 ^ k * (2 * q + 1)) ^^^ (2 ^ k * (2 * q + 1) - 1)) ≤ k := by
    by_cases h0 : (2 ^ k * (2 * q + 1)) ^^^ (2 ^ k * (2 * q + 1) - 1) = 0
    · rw [h0]; simp
    · exact Nat.lt_succ_iff.1 ((Nat.log2_lt h0).2 hlt)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) (Nat.dvd_mul_right _ _))

/-- **Carries stay at or above the lowest varying bit** (`up`): two `w`-bit results congruent modulo every `2^t ≤ 2^w`
dividing `m` agree outside `up w m`. -/
theorem up_agree {w m a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ t ≤ w, m % 2 ^ t = 0 → a % 2 ^ t = b % 2 ^ t) : AgreeOut (up w m) a b := by
  intro i hi
  unfold up at hi
  split at hi
  · next h0 => rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, h w (Nat.le_refl _) h0]
  · next h0 =>
    have hm := mod_low m
    have htw : Nat.log2 (m ^^^ (m - 1)) < w := by
      refine Nat.lt_of_not_le fun hc => h0 ?_
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hc) (Nat.dvd_of_mod_eq_zero hm))
    have e : 2 ^ w - 2 ^ Nat.log2 (m ^^^ (m - 1)) =
        2 ^ Nat.log2 (m ^^^ (m - 1)) * (2 ^ (w - Nat.log2 (m ^^^ (m - 1))) - 1) := by
      rw [Nat.mul_sub_one, ← Nat.pow_add, Nat.add_sub_cancel' htw.le]
    rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one] at hi
    by_cases hit : i < Nat.log2 (m ^^^ (m - 1))
    · have := congrArg (Nat.testBit · i) (h _ htw.le hm)
      simpa [Nat.testBit_mod_two_pow, hit] using this
    · have hiw : w ≤ i := by simp at hi; omega
      have hp := Nat.pow_le_pow_right (n := 2) (by decide) hiw
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- Values agreeing outside `m` are congruent modulo a power of two dividing `m`. -/
theorem mod_of_agree {m t x y : Nat} (h : AgreeOut m x y) (ht : m % 2 ^ t = 0) : x % 2 ^ t = y % 2 ^ t :=
  mod_eq_of_agree fun i hi => h i (by simpa [Nat.testBit_mod_two_pow, hi] using congrArg (Nat.testBit · i) ht)

theorem ofInt_lt (w : Nat) (x : Int) : ofInt w x < 2 ^ w := by
  have h0 := Int.emod_nonneg x (by positivity : (2 : Int) ^ w ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by positivity : (0 : Int) < 2 ^ w)
  apply Int.ofNat_lt.1
  simp only [ofInt, Int.toNat_of_nonneg h0]
  exact_mod_cast h1

theorem ofInt_mod {w t : Nat} (ht : t ≤ w) (x : Int) : ofInt w x % 2 ^ t = ofInt t x := by
  have h1 : (0 : Int) ≤ x % 2 ^ w := Int.emod_nonneg _ (by positivity)
  have h2 : (0 : Int) ≤ x % 2 ^ t := Int.emod_nonneg _ (by positivity)
  apply Int.ofNat_inj.1
  simp only [ofInt]
  push_cast [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  exact Int.emod_emod_of_dvd _ (pow_dvd_pow 2 ht)

theorem ofInt_congr {t : Nat} {x y : Int} (h : x % 2 ^ t = y % 2 ^ t) : ofInt t x = ofInt t y := by
  unfold ofInt; rw [h]

theorem natCast_congr {t x y : Nat} (h : x % 2 ^ t = y % 2 ^ t) : (x : Int) % 2 ^ t = (y : Int) % 2 ^ t := by
  exact_mod_cast congrArg (fun n : Nat => (n : Int)) h

/-! ## Agreement through a step -/

/-- **Each operand agrees outside its varying bits** (`Cert.srcM`). -/
theorem src_agree {C : Cert} {env env' : Env Reg L} {s s' : TState Reg} (hw : env'.window = env.window)
    (h : RAgree C s s') (a : Src Reg) : Agree (C.srcM a) (s.val env a) (s'.val env' a) := by
  cases a with
  | reg r => exact h r
  | imm n => exact agree_zero.2 rfl
  | shared n => exact agree_zero.2 (by simp [TState.val, hw])
  | disp r w k =>
    have hr := h r
    simp only [Cert.srcM, TState.val]
    cases hm : C.M r with
    | none => trivial
    | some m =>
      rw [hm] at hr
      cases hx : s.regs r <;> cases hy : s'.regs r <;>
        simp only [hx, hy, Agree, Option.map_some, Option.map_none, Option.bind_eq_bind, Option.bind_some,
          Option.bind_none, Option.pure_def] at hr ⊢
      refine up_agree (ofInt_lt _ _) (ofInt_lt _ _) fun t ht hmt => ?_
      rw [ofInt_mod ht, ofInt_mod ht]
      exact ofInt_congr (by rw [Int.add_emod, natCast_congr (mod_of_agree hr hmt), ← Int.add_emod])

theorem val_eq {C : Cert} {env env' : Env Reg L} {s s' : TState Reg} (hw : env'.window = env.window)
    (h : RAgree C s s') {a : Src Reg} (ha : C.srcU a = true) : s.val env a = s'.val env' a := by
  have := src_agree hw h a
  rw [show C.srcM a = some 0 by simpa [Cert.srcU] using ha] at this
  exact agree_zero.1 this

theorem guard_eq {C : Cert} {env env' : Env Reg L} {s s' : TState Reg} (h : RAgree C s s') {g : Guard Reg}
    (hg : C.guardU g = true) : g.eval env s = g.eval env' s' := by
  cases g with
  | none => rfl
  | some pb =>
    obtain ⟨p, b⟩ := pb
    have hp : C.M p = some 0 := by simpa [Cert.guardU, Cert.U] using hg
    have := agree_zero.1 (by have := h p; rwa [hp] at this)
    simp [Guard.eval, TState.val, this]

/-- A checked meeting's operand agrees across the lanes where the check finds it uniform (`argU`). -/
theorem argOf_eq {C : Cert} {env env' : Env Reg L} {s s' : TState Reg} (hw : env'.window = env.window)
    (h : RAgree C s s') {i : Instr Reg} (hi : C.argU i = true)
    {x y : Nat} (hx : argOf env s i = some x) (hy : argOf env' s' i = some y)
    (hd : ∀ t n, i = .dealloc t n → (Nat.unpair x).2 = (Nat.unpair y).2) : x = y := by
  cases i
  case dealloc t n =>
    simp only [argOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx hy
    obtain ⟨a, -, b, hb, rfl⟩ := hx
    obtain ⟨a', -, b', hb', rfl⟩ := hy
    rw [val_eq hw h (show C.srcU n = true from hi), hb'] at hb
    cases hb
    exact congrArg (Nat.pair _) (by simpa using hd t n rfl)
  case cpFenceProxy d a | alloc d a =>
    simp only [Cert.argU, Bool.and_eq_true] at hi
    apply Option.some.inj
    rw [← hx, ← hy]
    simp only [argOf, val_eq hw h hi.1, val_eq hw h hi.2]
  all_goals
    apply Option.some.inj
    rw [← hx, ← hy]
    simp only [argOf, Cert.argU, TState.barId] at hi ⊢
  all_goals rw [val_eq hw h hi]


/-! ## Lists, folds and meetings -/

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
    ys.length = l.length
  | [], ys, h => by simp at h; subst h; rfl
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_length hbs]

theorem mapM_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (by simp), mapM_congr' (l := l) fun b hb => h b (by simp [hb])]

/-- A fold of register writes leaves a register it does not write unchanged. -/
theorem fold_regs_out {α : Type} {f : TState Reg → α → TState Reg} {g : α → Reg}
    (hf : ∀ t a y, y ≠ g a → (f t a).regs y = t.regs y) {x : Reg} :
    ∀ (l : List α) (t : TState Reg), x ∉ l.map g → (l.foldl f t).regs x = t.regs x
  | [], _, _ => rfl
  | a :: l, t, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [List.foldl_cons, fold_regs_out hf l _ hx.2, hf _ _ _ hx.1]

/-- **Two folds of the same writes** (register `g a` gets `v a`, whatever the state) leave one value in each register
they write: the last write's. -/
theorem fold_regs_eq {α : Type} {f : TState Reg → α → TState Reg} {g : α → Reg} {v : α → Nat}
    (hf : ∀ t a, (f t a).regs = fun y => if y = g a then some (v a) else t.regs y) {x : Reg} :
    ∀ (l l' : List α) (t t' : TState Reg), l.map (fun a => (g a, v a)) = l'.map (fun a => (g a, v a)) →
      x ∈ l.map g → (l.foldl f t).regs x = (l'.foldl f t').regs x
  | [], _, _, _, _, hx => by simp at hx
  | _ :: _, [], _, _, he, _ => by simp at he
  | a :: l, a' :: l', t, t', he, hx => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    have hout : ∀ t a y, y ≠ g a → (f t a).regs y = t.regs y := fun t a y hy => by rw [hf]; simp [hy]
    have hm : l.map g = l'.map g := by
      have := congrArg (List.map Prod.fst) he.2; simpa [List.map_map, Function.comp_def] using this
    by_cases hl : x ∈ l.map g
    · exact fold_regs_eq hf l l' _ _ he.2 hl
    · have hxa : x = g a := by simpa [hl] using hx
      rw [List.foldl_cons, List.foldl_cons, fold_regs_out hout l _ hl, fold_regs_out hout l' _ (hm ▸ hl), hf, hf]
      simp [hxa, ← he.1.1, ← he.1.2]

/-- **A rendezvous step that does not fault**: it holds the lane's meeting at instance `mt.1`, and leaves its
instruction's own state `s0`, one meeting on. -/
theorem meetStep_unfaulted {env : Env Reg L} {s s1 : TState Reg} {i : Instr Reg} {x : Nat} {ord ok : Bool} {mt : Meet}
    {rest : List (List (Ev L))} {so : Option (TState Reg)} {r : StepOut L}
    (h : meetStep env s i x ord mt rest so ok = some (r, s1)) (hf : s1.fault = false) :
    MeetR r (env.meet s.meets) ⟨s.pc, x⟩ mt.1 ∧ ∃ s0, so = some s0 ∧ s1.regs = s0.regs := by
  simp only [meetStep, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨-, -, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Option.some.injEq] at h
  split at h
  · cases so with
    | none => simp only [Option.map_none, Option.getD_none, Prod.mk.injEq] at h; rw [← h.2] at hf; simp at hf
    | some s0 =>
      simp only [Option.map_some, Option.getD_some, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨0, 0, by simp [syncEvs, meetEv]⟩, s0, rfl, rfl⟩
  · simp only [Prod.mk.injEq] at h; rw [← h.2] at hf; simp at hf

/-- `shfl.sync.idx` from lane 31 of segment 0 (`c = 31`, no segment mask): every lane reads lane `b % 32`, in range. -/
theorem shflSrc_idx_last {lane b n : Nat} (h1 : n % 32 = 31) (h2 : n / 256 % 32 = 0) :
    shflSrc .idx lane b n = (b % 32, true) := by
  have e : b % 32 &&& 31 = b % 32 := by
    rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [shflSrc, h1, h2, Nat.sub_zero, Nat.and_zero, Nat.zero_or, e]
  simp [show b % 32 ≤ 31 by omega]

theorem elems_length {env : Env Reg L} {sp : Win} {k m n : Nat} {ls : List (List L)}
    (h : env.elems sp k m n = some ls) : ls.length = m := by
  unfold Env.elems at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  simpa using mapM_length h

/-! ## The operators (`opM`) -/

/-- `and` with an immediate: the result varies only in `m &&& c % 2^w`. -/
theorem and_imm_agree {m x y c w : Nat} (h : AgreeOut m x y) :
    AgreeOut (m &&& c % 2 ^ w) ((x &&& c) % 2 ^ w) ((y &&& c) % 2 ^ w) := by
  intro i hi
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_and] at hi ⊢
  by_cases hw : i < w
  · by_cases hc : c.testBit i
    · simp only [hw, hc, decide_true, Bool.true_and, Bool.and_true] at hi ⊢; rw [h i hi]
    · simp [hc]
  · simp [hw]

/-- `shl` by an immediate: the varying bits move up with the value. -/
theorem shl_imm_agree {m x y s w : Nat} (h : AgreeOut m x y) :
    AgreeOut ((m <<< s) % 2 ^ w) ((x <<< s) % 2 ^ w) ((y <<< s) % 2 ^ w) := by
  intro i hi
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft] at hi ⊢
  by_cases hw : i < w
  · by_cases hs : s ≤ i
    · simp only [hw, hs, decide_true, Bool.true_and] at hi ⊢; rw [h _ hi]
    · simp [hs]
  · simp [hw]

theorem mod_zero_iff {x t : Nat} : x % 2 ^ t = 0 ↔ ∀ i < t, x.testBit i = false := by
  constructor
  · intro h i hi; simpa [Nat.testBit_mod_two_pow, hi] using congrArg (Nat.testBit · i) h
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit]; by_cases hi : i < t <;> simp [hi, h]

theorem or_mod {a b t : Nat} (h : (a ||| b) % 2 ^ t = 0) : a % 2 ^ t = 0 ∧ b % 2 ^ t = 0 := by
  simp only [mod_zero_iff, Nat.testBit_or, Bool.or_eq_false_iff] at h ⊢
  exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩

/-- A bitwise operator (`and`, `or`, `xor`): the result varies only where an operand does, below `w`. -/
theorem bitwise_agree {ma mb x y x' y' w : Nat} {op : Nat → Nat → Nat} {g : Bool → Bool → Bool}
    (hop : ∀ a b i, (op a b).testBit i = g (a.testBit i) (b.testBit i))
    (ha : AgreeOut ma x x') (hb : AgreeOut mb y y') :
    AgreeOut ((ma ||| mb) % 2 ^ w) (op x y % 2 ^ w) (op x' y' % 2 ^ w) := by
  intro i hi
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, hop] at hi ⊢
  by_cases hw : i < w
  · simp only [hw, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hi ⊢
    rw [ha i hi.1, hb i hi.2]
  · simp [hw]

/-- `not`: the result varies where the operand does, below `w`. -/
theorem not_agree {m x y w : Nat} (h : AgreeOut m x y) :
    AgreeOut (m % 2 ^ w) (2 ^ w - 1 - x % 2 ^ w) (2 ^ w - 1 - y % 2 ^ w) := by
  have e : ∀ z, 2 ^ w - 1 - z % 2 ^ w = (~~~(BitVec.ofNat w z)).toNat := fun z => by simp [BitVec.toNat_not]
  intro i hi
  simp only [Nat.testBit_mod_two_pow] at hi
  rw [e, e, BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  by_cases hw : i < w
  · simp only [hw, decide_true, Bool.true_and] at hi ⊢; rw [h i hi]
  · simp [hw]

/-- `shr` (unsigned) by an immediate: the varying bits move down with the value. -/
theorem shr_imm_agree {m x y w k : Nat} (h : AgreeOut m x y) :
    AgreeOut ((m % 2 ^ w) >>> k) ((x % 2 ^ w) >>> k) ((y % 2 ^ w) >>> k) := by
  intro i hi
  simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow] at hi ⊢
  by_cases hw : k + i < w
  · simp only [hw, decide_true, Bool.true_and] at hi ⊢; rw [h _ hi]
  · simp [hw]

/-- The arithmetic operators' congruence below every power of two up to `w`, for `up_agree`. -/
theorem mod_mod_le {a t w : Nat} (ht : t ≤ w) : a % 2 ^ w % 2 ^ t = a % 2 ^ t :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 ht)

theorem mapM_one {f : Src Reg → Option Nat} {a : Src Reg} {xs : List Nat} (h : [a].mapM f = some xs) :
    ∃ x, f a = some x ∧ xs = [x] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.bind_some] at h
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx, rfl⟩

theorem mapM_two {f : Src Reg → Option Nat} {a b : Src Reg} {xs : List Nat} (h : [a, b].mapM f = some xs) :
    ∃ x y, f a = some x ∧ f b = some y ∧ xs = [x, y] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.bind_some] at h
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := h; exact ⟨x, y, hx, hy, rfl⟩

theorem mapM_three {f : Src Reg → Option Nat} {a b c : Src Reg} {xs : List Nat} (h : [a, b, c].mapM f = some xs) :
    ∃ x y z, f a = some x ∧ f b = some y ∧ f c = some z ∧ xs = [x, y, z] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.bind_some] at h
  obtain ⟨x, hx, _, ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ := h; exact ⟨x, y, z, hx, hy, hz, rfl⟩

section Arms

variable {C : Cert} {env env' : Env Reg L} {s s' s1 s1' : TState Reg} {r r' : StepOut L}

theorem agree_one (hw : env'.window = env.window) (hA : RAgree C s s') {a : Src Reg} {xs ys : List Nat}
    (hx : [a].mapM (s.val env) = some xs) (hy : [a].mapM (s'.val env') = some ys) :
    ∃ x y, xs = [x] ∧ ys = [y] ∧ Agree (C.srcM a) (some x) (some y) := by
  obtain ⟨x, h1, rfl⟩ := mapM_one hx
  obtain ⟨y, g1, rfl⟩ := mapM_one hy
  have e1 := src_agree hw hA a
  rw [h1, g1] at e1
  exact ⟨x, y, rfl, rfl, e1⟩

theorem agree_two (hw : env'.window = env.window) (hA : RAgree C s s') {a b : Src Reg} {xs ys : List Nat}
    (hx : [a, b].mapM (s.val env) = some xs) (hy : [a, b].mapM (s'.val env') = some ys) :
    ∃ x1 x2 y1 y2, xs = [x1, x2] ∧ ys = [y1, y2] ∧ Agree (C.srcM a) (some x1) (some y1) ∧
      Agree (C.srcM b) (some x2) (some y2) ∧ s.val env a = some x1 ∧ s.val env b = some x2 ∧
      s'.val env' a = some y1 ∧ s'.val env' b = some y2 := by
  obtain ⟨x1, x2, h1, h2, rfl⟩ := mapM_two hx
  obtain ⟨y1, y2, g1, g2, rfl⟩ := mapM_two hy
  have e1 := src_agree hw hA a
  have e2 := src_agree hw hA b
  rw [h1, g1] at e1
  rw [h2, g2] at e2
  exact ⟨x1, x2, y1, y2, rfl, rfl, e1, e2, h1, h2, g1, g2⟩

theorem agree_three (hw : env'.window = env.window) (hA : RAgree C s s') {a b c : Src Reg} {xs ys : List Nat}
    (hx : [a, b, c].mapM (s.val env) = some xs) (hy : [a, b, c].mapM (s'.val env') = some ys) :
    ∃ x1 x2 x3 y1 y2 y3, xs = [x1, x2, x3] ∧ ys = [y1, y2, y3] ∧ Agree (C.srcM a) (some x1) (some y1) ∧
      Agree (C.srcM b) (some x2) (some y2) ∧ Agree (C.srcM c) (some x3) (some y3) := by
  obtain ⟨x1, x2, x3, h1, h2, h3, rfl⟩ := mapM_three hx
  obtain ⟨y1, y2, y3, g1, g2, g3, rfl⟩ := mapM_three hy
  have e1 := src_agree hw hA a
  have e2 := src_agree hw hA b
  have e3 := src_agree hw hA c
  rw [h1, g1] at e1
  rw [h2, g2] at e2
  rw [h3, g3] at e3
  exact ⟨x1, x2, x3, y1, y2, y3, rfl, rfl, e1, e2, e3⟩

/-- Uniform operands read one list of values. -/
theorem vals_eq (hw : env'.window = env.window) (hA : RAgree C s s') {srcs : List (Src Reg)} {xs ys : List Nat}
    (hu : srcs.all C.srcU = true) (hx : srcs.mapM (s.val env) = some xs) (hy : srcs.mapM (s'.val env') = some ys) :
    xs = ys := by
  rw [mapM_congr' (fun a ha => val_eq hw hA (List.all_eq_true.1 hu a ha)), hy] at hx
  exact (Option.some.inj hx).symm

theorem opDefault_some {srcs : List (Src Reg)} {m : Nat} (h : C.opDefault srcs = some m) :
    m = 0 ∧ srcs.all C.srcU = true := by
  unfold Cert.opDefault at h; split at h <;> simp_all

/-- `setp` `<` or `≥` against a constant above the varying bits (`lowOnly`): one answer. -/
theorem setp_low {c : Cmp} {w : Nat} {sg : Bool} {mo : Option Nat} {x y k : Nat}
    (hc : (c == .lt || c == .ge) = true) (hl : Cert.lowOnly mo w k = true) (h : Agree mo (some x) (some y)) :
    c.on w sg x k = c.on w sg y k := by
  cases mo with
  | none => simp [Cert.lowOnly] at hl
  | some m =>
  rw [agree_some] at h
  simp only [Cert.lowOnly, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with rfl | ⟨hb, hk⟩
  · rw [Nat.eq_of_testBit_eq fun i => h i (Nat.zero_testBit i)]
  -- the values agree from bit `b` up, where every constant compared is a multiple of `2^b`
  have hm : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  have hd : x % 2 ^ w / 2 ^ (Nat.log2 m + 1) = y % 2 ^ w / 2 ^ (Nat.log2 m + 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, h _ (Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))))]
  have key : ∀ K, K % 2 ^ (Nat.log2 m + 1) = 0 → (x % 2 ^ w < K ↔ y % 2 ^ w < K) := by
    intro K hK
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hK
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hd]
  have k1 := key _ hk
  have k2 := key (2 ^ (w - 1)) (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega)))
  have bx := Nat.mod_lt x (Nat.two_pow_pos w)
  have by' := Nat.mod_lt y (Nat.two_pow_pos w)
  have bk := Nat.mod_lt k (Nat.two_pow_pos w)
  have hw2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  simp only [Cmp.on, toInt, hP]
  generalize x % 2 ^ w = X at *
  generalize y % 2 ^ w = Y at *
  generalize k % 2 ^ w = K at *
  generalize 2 ^ (w - 1) = Q at *
  generalize 2 ^ w = P at *
  rcases hc with rfl | rfl <;> cases sg <;> simp only [Cmp.test, Bool.false_eq_true, ↓reduceIte] <;>
    (try split_ifs) <;> simp only [decide_eq_decide] <;> omega

/-- The mirror of `setp_low`: a constant first, `>` or `≤`. -/
theorem setp_low_swap {c : Cmp} {w : Nat} {sg : Bool} {mo : Option Nat} {x y k : Nat}
    (hc : (c == .gt || c == .le) = true) (hl : Cert.lowOnly mo w k = true) (h : Agree mo (some x) (some y)) :
    c.on w sg k x = c.on w sg k y := by
  have e : ∀ z, c.on w sg k z = (if c = .gt then Cmp.lt else Cmp.ge).on w sg z k := by
    intro z; cases c <;> simp at hc <;> cases sg <;> simp [Cmp.on, Cmp.test]
  rw [e, e]; exact setp_low (by cases c <;> simp at hc ⊢) hl h

/-- **The operators' varying bits are sound** (`opM`): a computation on agreeing operands, its result
`AluOp.apply`'s. -/
theorem opM_agree (hw : env'.window = env.window) (hA : RAgree C s s') {o : AluOp} {srcs : List (Src Reg)}
    {xs ys : List Nat} (hx : srcs.mapM (s.val env) = some xs) (hy : srcs.mapM (s'.val env') = some ys) :
    Agree (C.opM o srcs) (some (o.apply xs)) (some (o.apply ys)) := by
  cases hm : C.opM o srcs with
  | none => trivial
  | some m =>
  unfold Cert.opM at hm
  split at hm
  · -- mov
    obtain ⟨x, y, rfl, rfl, e1⟩ := agree_one hw hA hx hy
    rw [hm] at e1; simpa [AluOp.apply] using e1
  · -- and with an immediate
    obtain ⟨x1, x2, y1, y2, rfl, rfl, e1, -, -, h2, -, g2⟩ := agree_two hw hA hx hy
    simp only [TState.val, Option.some.injEq] at h2 g2; subst h2 g2
    obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [hma, agree_some] at e1
    simp only [AluOp.apply, agree_some]; exact and_imm_agree e1
  · -- and with an immediate, first
    obtain ⟨x1, x2, y1, y2, rfl, rfl, -, e2, h1, -, g1, -⟩ := agree_two hw hA hx hy
    simp only [TState.val, Option.some.injEq] at h1 g1; subst h1 g1
    obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [hma, agree_some] at e2
    simp only [AluOp.apply, agree_some, Nat.land_comm _ x2, Nat.land_comm _ y2]; exact and_imm_agree e2
  -- and, or, xor
  iterate 3
    obtain ⟨x1, x2, y1, y2, rfl, rfl, e1, e2, -⟩ := agree_two hw hA hx hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨ma, hma, mb, hmb, rfl⟩ := hm
    rw [hma, agree_some] at e1
    rw [hmb, agree_some] at e2
    simp only [AluOp.apply, agree_some]
    first
      | exact bitwise_agree Nat.testBit_and e1 e2
      | exact bitwise_agree Nat.testBit_or e1 e2
      | exact bitwise_agree Nat.testBit_xor e1 e2
  · -- not
    obtain ⟨x, y, rfl, rfl, e1⟩ := agree_one hw hA hx hy
    obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [hma, agree_some] at e1
    simp only [AluOp.apply, agree_some]; exact not_agree e1
  · -- shl by an immediate
    obtain ⟨x1, x2, y1, y2, rfl, rfl, e1, -, -, h2, -, g2⟩ := agree_two hw hA hx hy
    simp only [TState.val, Option.some.injEq] at h2 g2; subst h2 g2
    obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [hma, agree_some] at e1
    simp only [AluOp.apply, agree_some]; exact shl_imm_agree e1
  · -- shr by an immediate
    obtain ⟨x1, x2, y1, y2, rfl, rfl, e1, -, -, h2, -, g2⟩ := agree_two hw hA hx hy
    simp only [TState.val, Option.some.injEq] at h2 g2; subst h2 g2
    obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [hma, agree_some] at e1
    simp only [AluOp.apply, agree_some, Bool.false_eq_true, ↓reduceIte]; exact shr_imm_agree e1
  -- add, sub, mulLo
  iterate 3
    obtain ⟨x1, x2, y1, y2, rfl, rfl, e1, e2, -⟩ := agree_two hw hA hx hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨ma, hma, mb, hmb, rfl⟩ := hm
    rw [hma, agree_some] at e1
    rw [hmb, agree_some] at e2
    simp only [AluOp.apply, agree_some]
    refine up_agree (by first | exact Nat.mod_lt _ (by positivity) | exact ofInt_lt _ _)
      (by first | exact Nat.mod_lt _ (by positivity) | exact ofInt_lt _ _) fun t ht hmt => ?_
    have c1 : Nat.ModEq (2 ^ t) x1 y1 := mod_of_agree e1 (or_mod hmt).1
    have c2 : Nat.ModEq (2 ^ t) x2 y2 := mod_of_agree e2 (or_mod hmt).2
    first
      | rw [mod_mod_le ht, mod_mod_le ht]; exact c1.add c2
      | rw [mod_mod_le ht, mod_mod_le ht]; exact c1.mul c2
      | rw [ofInt_mod ht, ofInt_mod ht]
        exact ofInt_congr (Int.ModEq.sub (natCast_congr c1) (natCast_congr c2))
  · -- madLo
    obtain ⟨x1, x2, x3, y1, y2, y3, rfl, rfl, e1, e2, e3⟩ := agree_three hw hA hx hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨ma, hma, mb, hmb, mc, hmc, rfl⟩ := hm
    rw [hma, agree_some] at e1
    rw [hmb, agree_some] at e2
    rw [hmc, agree_some] at e3
    simp only [AluOp.apply, agree_some]
    refine up_agree (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) fun t ht hmt => ?_
    have c1 : Nat.ModEq (2 ^ t) x1 y1 := mod_of_agree e1 (or_mod (or_mod hmt).1).1
    have c2 : Nat.ModEq (2 ^ t) x2 y2 := mod_of_agree e2 (or_mod (or_mod hmt).1).2
    have c3 : Nat.ModEq (2 ^ t) x3 y3 := mod_of_agree e3 (or_mod hmt).2
    rw [mod_mod_le ht, mod_mod_le ht]; exact (c1.mul c2).add c3
  -- setp against an immediate, either side
  iterate 2
    obtain ⟨x1, x2, y1, y2, rfl, rfl, e1, e2, h1, h2, g1, g2⟩ := agree_two hw hA hx hy
    split at hm
    · next hc =>
      cases hm
      simp only [Bool.and_eq_true] at hc
      simp only [TState.val, Option.some.injEq] at h1 h2 g1 g2
      first
        | (subst h2 g2; simp only [AluOp.apply]; rw [setp_low hc.1 hc.2 e1]; exact agree_zero.2 rfl)
        | (subst h1 g1; simp only [AluOp.apply]; rw [setp_low_swap hc.1 hc.2 e2]; exact agree_zero.2 rfl)
    · obtain ⟨rfl, hu⟩ := opDefault_some hm
      rw [vals_eq hw hA (by simpa [Cert.srcU, Cert.srcM] using hu) hx hy]; exact agree_zero.2 rfl
  · obtain ⟨rfl, hu⟩ := opDefault_some hm
    rw [vals_eq hw hA hu hx hy]; exact agree_zero.2 rfl

end Arms

/-- Read `j` of a record's first stage, a return of value `v` (a load's element `j`, `Step.loadStep`). -/
def ReadAt (r : StepOut L) (j : Nat) (v : Val) : Prop :=
  ∃ fp sem, (r.own[0]?).bind (·[j]?) = some (Ev.acc ⟨fp, .read sem .ret v⟩)

/-! ## The arms of the step -/

section Steps

variable {C : Cert} {env env' : Env Reg L} {s s' s1 s1' : TState Reg} {r r' : StepOut L}

/-- A register computation of a deterministic operator (`detOp`): `opM`'s bits. -/
theorem transfer_alu (hw : env'.window = env.window) (hA : RAgree C s s') {o : AluOp} {d : Reg}
    {srcs : List (Src Reg)} {c c' : Nat} (hd : detOp o = true)
    (h : Instr.step env s (.alu o d srcs) c = some (r, s1))
    (h' : Instr.step env' s' (.alu o d srcs) c' = some (r', s1')) :
    Agree (C.opM o srcs) (s1.regs d) (s1'.regs d) := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h h'
  obtain ⟨xs, hx, h⟩ := h
  obtain ⟨ys, hy, h'⟩ := h'
  simp [AluOp.gives, detOp_unspec hd] at h h'
  obtain ⟨⟨-, rfl⟩, -, rfl⟩ := h
  obtain ⟨⟨-, rfl⟩, -, rfl⟩ := h'
  simpa [TState.set, TState.adv] using opM_agree hw hA hx hy

/-- `unpack` of a uniform source: one value in each destination. -/
theorem transfer_unpack (hw : env'.window = env.window) (hA : RAgree C s s') {w : Nat} {ds : List Reg}
    {a : Src Reg} {c c' : Unit} (hu : C.srcU a = true) {x : Reg} (hx : x ∈ ds)
    (h : Instr.step env s (.unpack w ds a) c = some (r, s1))
    (h' : Instr.step env' s' (.unpack w ds a) c' = some (r', s1')) : s1.regs x = s1'.regs x := by
  simp only [Instr.step, Option.bind_eq_bind] at h h'
  rw [← val_eq hw hA hu] at h'
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', hv', h'⟩ := Option.bind_eq_some_iff.1 h'
  rw [hv] at hv'; cases hv'
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h h'
  rw [← h.2, ← h'.2]
  exact fold_regs_eq (g := Prod.fst) (v := fun p => v / 2 ^ (p.2 * w) % 2 ^ w) (fun t p => rfl) _ _ _ _ rfl
    (by simpa [List.zipIdx_map_fst] using hx)

/-- `clusterlaunchcontrol.query_cancel` of a uniform response: one value. -/
theorem transfer_clc (hw : env'.window = env.window) (hA : RAgree C s s') {d : Reg} {hh : Src Reg} {ok : Nat}
    {fld : Option (Nat × Nat)} {c c' : Unit} (hu : C.srcU hh = true)
    (h : Instr.step env s (.clcQuery d hh ok fld) c = some (r, s1))
    (h' : Instr.step env' s' (.clcQuery d hh ok fld) c' = some (r', s1')) : s1.regs d = s1'.regs d := by
  simp only [Instr.step, Option.bind_eq_bind] at h h'
  rw [← val_eq hw hA hu] at h'
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', hx', h'⟩ := Option.bind_eq_some_iff.1 h'
  rw [hx] at hx'; cases hx'
  cases fld with
  | none =>
    simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h h'
    rw [← h.2, ← h'.2]; simp [TState.set, TState.adv]
  | some pl =>
    simp only [Option.pure_def, Option.bind_some] at h h'
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h h'
    rw [← h.2, ← h'.2]; simp [TState.set, TState.adv]

/-- A rendezvous step writing a function `F` of the instance to `d`: one value where the lanes read one instance. -/
theorem meet_set {i i' : Instr Reg} {x x' : Nat} {ord ord' ok ok' : Bool} {mt mt' : Meet}
    {rest rest' : List (List (Ev L))} {F : Offers → Nat} {d : Reg}
    (h : meetStep env s i x ord mt rest (some (s.set d (F mt.1))) ok = some (r, s1))
    (h' : meetStep env' s' i' x' ord' mt' rest' (some (s'.set d (F mt'.1))) ok' = some (r', s1'))
    (hf : s1.fault = false) (hf' : s1'.fault = false)
    (hI : ∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' → ins = ins') : s1.regs d = s1'.regs d := by
  obtain ⟨hm, s0, hs0, hr⟩ := meetStep_unfaulted h hf
  obtain ⟨hm', s0', hs0', hr'⟩ := meetStep_unfaulted h' hf'
  cases hs0; cases hs0'
  rw [hr, hr', hI _ _ _ _ _ _ hm hm']
  simp [TState.set]

/-- `vote.sync`: a function of the one instance. -/
theorem transfer_vote {md : VoteMode} {d : Reg} {a mm : Src Reg} {neg : Bool} {c c' : Meet}
    (h : Instr.step env s (.vote md d a neg mm) c = some (r, s1))
    (h' : Instr.step env' s' (.vote md d a neg mm) c' = some (r', s1'))
    (hf : s1.fault = false) (hf' : s1'.fault = false)
    (hI : ∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' → ins = ins') : s1.regs d = s1'.regs d := by
  simp only [Instr.step, Option.bind_eq_bind] at h h'
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  exact meet_set h h' hf hf' hI

/-- `redux.sync`: a function of the one instance. -/
theorem transfer_redux {o : AluOp} {e : Nat} {d : Reg} {a mm : Src Reg} {c c' : Meet}
    (h : Instr.step env s (.redux o e d a mm) c = some (r, s1))
    (h' : Instr.step env' s' (.redux o e d a mm) c' = some (r', s1'))
    (hf : s1.fault = false) (hf' : s1'.fault = false)
    (hI : ∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' → ins = ins') : s1.regs d = s1'.regs d := by
  simp only [Instr.step, Option.bind_eq_bind] at h h'
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  exact meet_set h h' hf hf' hI

/-- `elect.sync`'s leader: the first lane of the one nonempty instance. -/
theorem transfer_elect {d p : Reg} {mm : Src Reg} {c c' : Meet × Nat} (hdp : d ≠ p)
    (h : Instr.step env s (.elect d p mm) c = some (r, s1))
    (h' : Instr.step env' s' (.elect d p mm) c' = some (r', s1'))
    (hf : s1.fault = false) (hf' : s1'.fault = false)
    (hI : ∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' → ins = ins')
    (hN : ∀ l o ins, MeetR r l o ins → ∃ q o', ins q = some o') : s1.regs d = s1'.regs d := by
  simp only [Instr.step, Option.bind_eq_bind] at h h'
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨hm, s0, hs0, hr⟩ := meetStep_unfaulted h hf
  obtain ⟨hm', s0', hs0', hr'⟩ := meetStep_unfaulted h' hf'
  cases hs0; cases hs0'
  have he := hI _ _ _ _ _ _ hm hm'
  obtain ⟨q, o', hq⟩ := hN _ _ _ hm
  cases hv : (List.finRange 32).findSome? fun j => (c.1.1 j).map (·.arg) with
  | none =>
    have := List.findSome?_eq_none_iff.1 hv q (List.mem_finRange q)
    simp [hq] at this
  | some v =>
    rw [he] at hv
    rw [hr, hr']
    simp [TState.set, hdp, he, hv]

/-- `shfl.sync.idx` from lane `b`'s offer, `b` uniform and in range (`c = 31`). -/
theorem transfer_shfl (hw : env'.window = env.window) (hA : RAgree C s s') {d p : Reg} {a b mm : Src Reg}
    {n : Nat} {c c' : Meet} (hb : C.srcU b = true) (h1 : n % 32 = 31) (h2 : n / 256 % 32 = 0)
    (h : Instr.step env s (.shfl .idx d p a b (.imm n) mm) c = some (r, s1))
    (h' : Instr.step env' s' (.shfl .idx d p a b (.imm n) mm) c' = some (r', s1'))
    (hf : s1.fault = false) (hf' : s1'.fault = false)
    (hI : ∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' → ins = ins') : s1.regs d = s1'.regs d := by
  simp only [Instr.step, Option.bind_eq_bind] at h h'
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨vb, hvb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨vc, hvc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨vb', hvb', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨vc', hvc', h'⟩ := Option.bind_eq_some_iff.1 h'
  simp only [TState.val, Option.some.injEq] at hvc hvc'
  subst hvc hvc'
  rw [shflSrc_idx_last h1 h2] at h h'
  obtain ⟨hm, s0, hs0, hr⟩ := meetStep_unfaulted h hf
  obtain ⟨hm', s0', hs0', hr'⟩ := meetStep_unfaulted h' hf'
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hs0
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 hs0'
  have := val_eq hw hA hb
  rw [hvb, hvb'] at this; cases this
  rw [hI _ _ _ _ _ _ hm hm', ho'] at ho; cases ho
  rw [hr, hr']; simp [TState.set]

/-- Operands reading registers equal in two states read one value. -/
theorem val_congr (hw : env'.window = env.window) {t t' : TState Reg} {a : Src Reg}
    (h : ∀ y, a.reg? = some y → t.regs y = t'.regs y) : t.val env a = t'.val env' a := by
  cases a <;> simp_all [TState.val, Src.reg?]

/-- **A waiting loop's body over uniform operands** (`bodyU`): from states agreeing on the polled register and the
lines run so far, and otherwise the steps' own, two runs leave one value in each register written. -/
theorem runBody_agree (hw : env'.window = env.window) (hA : RAgree C s s') {d : Reg} :
    ∀ (body : LoopBody Reg) (done : List Reg) (t t' u u' : TState Reg), C.bodyU d done body = true →
      (∀ y, (y = d ∨ y ∈ done) → t.regs y = t'.regs y) →
      (∀ y, ¬(y = d ∨ y ∈ done) → t.regs y = s.regs y ∧ t'.regs y = s'.regs y) →
      runBody (TState.val env) t body = some u → runBody (TState.val env') t' body = some u' →
      ∀ y, (y = d ∨ y ∈ done ∨ y ∈ body.map (·.2.1)) → u.regs y = u'.regs y
  | [], done, t, t', u, u', _, h1, _, hu, hu', y, hy => by
    simp only [runBody, Option.some.injEq] at hu hu'
    subst hu hu'
    exact h1 y (by simpa using hy)
  | (o, e, xs) :: b, done, t, t', u, u', hb, h1, h2, hu, hu', y, hy => by
    simp only [Cert.bodyU, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hb
    have hval : ∀ a ∈ xs, t.val env a = t'.val env' a := by
      intro a ha
      by_cases hr : ∀ z, a.reg? = some z → (z = d ∨ z ∈ done)
      · exact val_congr hw fun z hz => h1 z (hr z hz)
      · have hu : C.srcU a = true := by
          rcases hb.1 a ha with hu | hu
          · exact hu
          · exfalso; apply hr; intro z hz; rw [hz] at hu; simpa using hu
        obtain ⟨z, hz⟩ := not_forall.1 hr
        obtain ⟨hz, hz'⟩ := not_imp.1 hz
        have e1 : t.val env a = s.val env a := val_congr rfl fun y hy => by rw [hz] at hy; cases hy; exact (h2 z hz').1
        have e2 : t'.val env' a = s'.val env' a :=
          val_congr rfl fun y hy => by rw [hz] at hy; cases hy; exact (h2 z hz').2
        rw [e1, e2]; exact val_eq hw hA hu
    simp only [runBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu hu'
    obtain ⟨vs, hvs, _, -, hu⟩ := hu
    obtain ⟨vs', hvs', _, -, hu'⟩ := hu'
    rw [mapM_congr' hval, hvs'] at hvs; cases hvs
    refine runBody_agree hw hA b (e :: done) _ _ u u' hb.2 ?_ ?_ hu hu' y ?_
    · intro z hz
      simp only [TState.set]
      split_ifs with hze
      · rfl
      · exact h1 z (by simp at hz; tauto)
    · intro z hz
      simp only [List.mem_cons, not_or] at hz
      simp only [TState.set, hz.2.1, ↓reduceIte]
      exact h2 z (by simp only [not_or]; exact ⟨hz.1, hz.2.2⟩)
    · simp at hy ⊢; tauto

/-- A waiting loop whose body computes uniform registers (`bodyU`): one value in each register written. -/
theorem transfer_wait (hw : env'.window = env.window) (hA : RAgree C s s') {o sc d a ph q body p pos hint}
    {c c' : Val × Val} (hb : C.bodyU d [] body = true) {x : Reg} (hx : x ∈ d :: body.map (·.2.1))
    (h : Instr.step env s (.waitLoop o sc d a ph q body p pos hint) c = some (r, s1))
    (h' : Instr.step env' s' (.waitLoop o sc d a ph q body p pos hint) c' = some (r', s1')) :
    s1.regs x = s1'.regs x := by
  simp only [Instr.step, Option.bind_eq_bind] at h h'
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨u', hu', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h h'
  rw [← h.2, ← h'.2]
  exact runBody_agree hw hA body [] _ _ u u' hb (fun y hy => by simp at hy; simp [TState.set, hy])
    (fun y hy => by simp at hy; simp [TState.set, hy]) hu hu' x (by simpa using hx)

/-- A `.param` load whose reads give one number at the read's width each (`hP`): one value in each destination. -/
theorem transfer_param {sem : Strength Rd} {k : Nat} {ds : List Reg} {a : Src Reg} {c c' : List (Val × Nat)}
    {x : Reg} (hx : x ∈ ds)
    (h : Instr.step env s (.ld sem (.sp .param) k ds a) c = some (r, s1))
    (h' : Instr.step env' s' (.ld sem (.sp .param) k ds a) c' = some (r', s1'))
    (hP : ∀ j v v', ReadAt r j v → ReadAt r' j v' →
      ∃ n n', v = .num n ∧ v' = .num n' ∧ n % 2 ^ (8 * k) = n' % 2 ^ (8 * k)) :
    s1.regs x = s1'.regs x := by
  simp only [Instr.step, loadStep, Option.bind_eq_bind] at h h'
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ls, hls, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨ls', hls', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, hg', h'⟩ := Option.bind_eq_some_iff.1 h'
  simp only [Option.guard_eq_some'] at hg hg'
  obtain ⟨hlen, hload⟩ := hg
  obtain ⟨hlen', hload'⟩ := hg'
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  have hl := elems_length hls
  have hl' := elems_length hls'
  have hpt : ∀ j (hj : j < c.length) (hj' : j < c'.length), c[j].2 = c'[j].2 := by
    intro j hj hj'
    obtain ⟨n, n', e1, e2, e3⟩ := hP j c[j].1 c'[j].1
      ⟨ls[j]'(by omega), sem, by simp; exact ⟨c[j].2, List.getElem?_zip_eq_some.2
        ⟨List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj⟩⟩⟩
      ⟨ls'[j]'(by omega), sem, by simp; exact ⟨c'[j].2, List.getElem?_zip_eq_some.2
        ⟨List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj'⟩⟩⟩
    have l1 := hload _ (List.getElem_mem hj)
    have l2 := hload' _ (List.getElem_mem hj')
    rw [e1] at l1
    rw [e2] at l2
    simp only [Loaded] at l1 l2
    rw [l1, l2, e3]
  exact fold_regs_eq (g := Prod.fst) (v := fun p => p.2.2) (fun t p => rfl) _ _ _ _
    (List.ext_getElem (by simp [hlen, hlen']) fun j h1 h2 => by
      simp [hpt j (by simp at h1; omega) (by simp at h2; omega)])
    (by rw [List.map_fst_zip (by omega)]; exact hx)

end Steps

/-- **The transfer functions are sound**: two lanes stepping instruction `i` from agreeing states, their meetings
reading one nonempty instance and, at a `.param` load, their reads one number each, write every register `i` writes
(`Instr.dsts`) within the bits `outM` certifies. -/
theorem transfer {C : Cert} {paramU : Bool} {env env' : Env Reg L} (hw : env'.window = env.window)
    {s s' s1 s1' : TState Reg} (hA : RAgree C s s') {i : Instr Reg} {c c' : Choice i} {r r' : StepOut L}
    (h : Instr.step env s i c = some (r, s1)) (h' : Instr.step env' s' i c' = some (r', s1'))
    (hf : s1.fault = false) (hf' : s1'.fault = false)
    (hI : ∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' → ins = ins')
    (hN : ∀ l o ins, MeetR r l o ins → ∃ q o', ins q = some o')
    (hP : ∀ sem k ds a, i = .ld sem (.sp .param) k ds a → ∀ j v v', ReadAt r j v → ReadAt r' j v' →
      ∃ n n', v = .num n ∧ v' = .num n' ∧ n % 2 ^ (8 * k) = n' % 2 ^ (8 * k))
    {x : Reg} (hx : x ∈ Instr.dsts i) : Agree (C.outM paramU i x) (s1.regs x) (s1'.regs x) := by
  cases i <;> (try simp only [Cert.outM]) <;> (try exact True.intro)
  case alu o d srcs =>
    obtain rfl : x = d := by simpa [Instr.dsts] using hx
    split
    · exact transfer_alu hw hA ‹_› h h'
    · exact True.intro
  case unpack w ds a =>
    split
    · exact agree_zero.2 (transfer_unpack hw hA ‹_› (by simpa [Instr.dsts] using hx) h h')
    · exact True.intro
  case clcQuery d hh ok fld =>
    obtain rfl : x = d := by simpa [Instr.dsts] using hx
    split
    · exact agree_zero.2 (transfer_clc hw hA ‹_› h h')
    · exact True.intro
  case waitLoop o sc d a ph q body p pos hint =>
    split
    · exact agree_zero.2 (transfer_wait hw hA ‹_› (by simpa [Instr.dsts] using hx) h h')
    · exact True.intro
  case shfl md d p a b cc mm =>
    cases cc <;> try (simp; exact True.intro)
    case imm n =>
    show Agree (if (x == d && md == .idx && C.srcU b && (n % 32 == 31 && n / 256 % 32 == 0)) = true then some 0
      else none) _ _
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, hb⟩, h1, h2⟩ := hc
      exact agree_zero.2 (transfer_shfl hw hA hb h1 h2 h h' hf hf' hI)
    · exact True.intro
  case vote md d a neg mm =>
    obtain rfl : x = d := by simpa [Instr.dsts] using hx
    exact agree_zero.2 (transfer_vote h h' hf hf' hI)
  case redux o e d a mm =>
    obtain rfl : x = d := by simpa [Instr.dsts] using hx
    exact agree_zero.2 (transfer_redux h h' hf hf' hI)
  case elect d p mm =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨rfl, hdp⟩ := hc
      exact agree_zero.2 (transfer_elect hdp h h' hf hf' hI hN)
    · exact True.intro
  case ld sem sp k ds a =>
    rcases sp with _ | (_ | _ | _ | _ | _ | _) | _ <;> simp only <;> try exact True.intro
    split
    · exact agree_zero.2 (transfer_param (by simpa [Instr.dsts] using hx) h h' (hP _ _ _ _ rfl))
    · exact True.intro

end Lachesis.Warp
