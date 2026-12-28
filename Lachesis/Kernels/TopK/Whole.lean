import Kernels.TopK.PathA

/-! # What holds of the whole text, whatever a thread is told: tactics -/

namespace Lachesis.TopK
open Front Classical

variable {k : KLaunch} {d : KDecoded}

/-- Where thread `t` may write in the launch: its row's bytes of global memory, and shared or local ones. -/
def Rg (k : KLaunch) (t : Thread k) (l : Loc) : Prop := IsB l ∧ ¬Given k l ∧ ¬IsPar l ∧ (IsG l → Mine k (rw_ k t.1) l)

theorem Whole.br' {e : Env Reg Loc} {R : Loc → Prop} {w : Nat} {T0 T1 : Tree} (h0 : w = 0 → Whole e R T0) (h1 : w ≠ 0 → Whole e R T1) : Whole e R (br w T0 T1) := by
  unfold br; split
  · exact h0 ‹_›
  · exact h1 ‹_›
theorem Whole.done' {e : Env Reg Loc} {R : Loc → Prop} : Whole e R .done := trivial
theorem Whole.more' {e : Env Reg Loc} {R : Loc → Prop} : Whole e R .more := trivial
section
variable {e : Env Reg Loc} {R : Loc → Prop} {K : List Nat → Tree} (h : ∀ as : List Nat, Whole e R (K as))
include h
theorem Whole.ld' {sp w n a} (hs : sp ≠ .sp .tmem) : Whole e R (.act (.ld sp w n a) K) := ⟨hs, trivial, fun as _ => h as⟩
theorem Whole.coll' {s a f} : Whole e R (.act (.coll s a f) K) := ⟨trivial, trivial, fun as _ => h as⟩
theorem Whole.bar' {s} : Whole e R (.act (.bar s) K) := ⟨trivial, trivial, fun as _ => h as⟩
theorem Whole.arr' {s} : Whole e R (.act (.arr s) K) := ⟨trivial, trivial, fun as _ => h as⟩
theorem Whole.await' {s} : Whole e R (.act (.await s) K) := ⟨trivial, trivial, fun as _ => h as⟩
theorem Whole.poll' {a b} : Whole e R (.act (.poll a b) K) := ⟨trivial, trivial, fun as _ => h as⟩
theorem Whole.pick' {o v} : Whole e R (.act (.pick o v) K) := ⟨trivial, trivial, fun as _ => h as⟩
theorem Whole.mapa' {a b} : Whole e R (.act (.mapa a b) K) := ⟨trivial, trivial, fun as _ => h as⟩
theorem Whole.st' {sp w a v} (hi : (Act.st sp w a v).into e R) : Whole e R (.act (.st sp w a v) K) := ⟨trivial, hi, fun as _ => h as⟩
theorem Whole.atom' {o a v} (hi : (Act.atom o a v).into e R) : Whole e R (.act (.atom o a v) K) := ⟨trivial, hi, fun as _ => h as⟩
theorem Whole.mb' {a v} (hi : (Act.mbInit a v).into e R) : Whole e R (.act (.mbInit a v) K) := ⟨trivial, hi, fun as _ => h as⟩
theorem Whole.ex' {a v x} (hi : (Act.expect a v x).into e R) : Whole e R (.act (.expect a v x) K) := ⟨trivial, hi, fun as _ => h as⟩
theorem Whole.cp' {a b n m} (hi : (Act.copy a b n m).into e R) : Whole e R (.act (.copy a b n m) K) := ⟨trivial, hi, fun as _ => h as⟩
end
theorem Whole.tau' {e : Env Reg Loc} {R : Loc → Prop} {T : Tree} (h : Whole e R T) : Whole e R (.tau T) := h

section
variable (h : Setup k d) (t : Thread k)
include h

/-- A byte of a block's own is no given one. -/
theorem rg_own {v : String} {p : Nat × Option Nat} {o : Nat} : Rg k t (.byte v (some p) o) := by
  refine ⟨trivial, fun hg => ?_, (fun ⟨_, h⟩ => by cases h), ?_⟩
  · obtain ⟨_, _, _, _, _, _, h3⟩ := given_at h hg
    obtain ⟨_, _, _, _, e⟩ := KLaunch.allocLoc_heap h3
    cases e
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

theorem st_own {w : Win} (hw : ∀ al n l, (env k d t).locate w al n = some l → ∃ v p o, l = .byte v (some p) o) {wd a : Nat} {vs : List Nat} : (Act.st w wd a vs).into (env k d t) (Rg k t) := by
  intro fps he fp hf l hl
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨_, -, he⟩ := he
  obtain ⟨i, -, hi⟩ := mapM_mem he fp hf
  obtain ⟨j, -, hj⟩ := mapM_mem hi l hl
  obtain ⟨v, p, o, rfl⟩ := hw _ _ _ hj
  exact rg_own h t

theorem shLoc_own {al c n : Nat} {l : Loc} (hl : shLoc al c n = some l) : ∃ v p o, l = .byte v (some p) o := by
  obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some hl
  split at h <;> cases h; exact ⟨_, _, _, rfl⟩

theorem st_sh {wd a : Nat} {vs : List Nat} : (Act.st (.sp .shared) wd a vs).into (env k d t) (Rg k t) :=
  st_own h t fun al n l hl => by rw [h.locate_sh] at hl; split at hl <;> [exact shLoc_own h hl; cases hl]
theorem st_clu {wd a : Nat} {vs : List Nat} : (Act.st .cluster wd a vs).into (env k d t) (Rg k t) :=
  st_own h t fun al n l hl => by rw [h.locate_clu] at hl; split at hl <;> [exact shLoc_own h hl; cases hl]
theorem st_loc {wd a : Nat} {vs : List Nat} : (Act.st (.sp .local) wd a vs).into (env k d t) (Rg k t) :=
  st_own h t fun al n l hl => by
    change k.locate d t.1 t.2 (.sp .local) al n = _ at hl
    simp only [KLaunch.locate, Vars.locateIn] at hl
    obtain ⟨v, o, rfl⟩ := locate_shape hl; exact ⟨_, _, _, rfl⟩
theorem bytes_own {al q a : Nat} {fp : Fp} (he : (env k d t).bytes (.sp .shared) al q a = some fp) : ∀ l ∈ fp, Rg k t l := fun l hl => by
  obtain ⟨v, o, rfl⟩ := bytes_shared h he l hl; exact rg_own h t
theorem at_own {op a v} : (Act.atom op a v).into (env k d t) (Rg k t) := fun _ he => bytes_own h t he
theorem mb_own {a v} : (Act.mbInit a v).into (env k d t) (Rg k t) := fun _ he => bytes_own h t he
theorem ex_own {a v x} : (Act.expect a v x).into (env k d t) (Rg k t) := fun _ he => bytes_own h t he
theorem cp_own {a b n m} : (Act.copy a b n m).into (env k d t) (Rg k t) := ⟨fun _ he => bytes_own h t he, fun _ he => bytes_own h t he⟩

omit h t in
theorem and_msk (x : Nat) : AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [x, 2]], 8188] = 4 * (x % 2048) := by
  have e : ∀ y : Nat, y &&& 8188 = y / 4 % 2048 * 4 := fun y => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [show 8188 = (2 ^ 11 - 1) * 2 ^ 2 from rfl, show 4 = 2 ^ 2 from rfl, show 2048 = 2 ^ 11 from rfl, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : 2 ≤ i
    · rw [show i - 2 + 2 = i by omega]; cases y.testBit i <;> simp [hi]
    · simp [hi]
  rw [show AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [x, 2]], 8188] = (AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [x, 2]] &&& 8188) % 2 ^ 64 by simp [AluOp.apply], a_cvt64, a_shl, e, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  omega

/-- The row's output. -/
def obase (k : KLaunch) (t : Thread k) : Nat := Arr.output.addr k + 8192 * rw_ k t.1

theorem mine_rg {l : Loc} (hl : Mine k (rw_ k t.1) l) : Rg k t l := by
  obtain ⟨_, _, h3⟩ := mine_heap h hl
  refine ⟨by rw [h3]; trivial, fun hg => given_mine h hg hl, (fun ⟨_, h'⟩ => by rw [h3] at h'; cases h'), fun _ => hl⟩

theorem st_out {b r v : Nat} (hb : b = obase k t) (hr : r % 2 ^ 32 < 2048) : (Act.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [b, AluOp.apply (.mulWide 32 false) [r, 4]]) 0) [v]).into (env k d t) (Rg k t) := by
  subst hb
  have h1 := h.row33 t; have h2 := h.arr_lt .output
  simp only [Arr.size] at h2
  have ha : AluOp.apply (.add 64) [obase k t, AluOp.apply (.mulWide 32 false) [r, 4]] = Arr.output.addr k + 8192 * rw_ k t.1 + 4 * (r % 2 ^ 32) := by
    rw [a_add64, a_mulWide]; unfold obase; norm_num; omega
  intro fps he fp hf l hl
  rw [ha, dis0 (by omega), show [v].length = 1 from rfl, out_elems h t h1.1 hr rfl] at he
  cases he
  rw [List.mem_singleton.1 hf] at hl
  exact mine_rg h t (outw_mine h h1.1 hr l hl)

/-- The same place with its index cut to eleven bits by a mask. -/
theorem st_msk {b x v : Nat} (hb : b = obase k t) : (Act.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [b, AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [x, 2]], 8188]]) 0) [v]).into (env k d t) (Rg k t) := by
  have e : AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [x, 2]], 8188] = AluOp.apply (.mulWide 32 false) [x % 2048, 4] := by
    have hm := and_msk x
    rw [a_mulWide, hm]; omega
  rw [e]; exact st_out h t hb (by omega)

theorem s41 : v41 k t = obase k t := by
  have h1 := h.row33 t; have h2 := h.arr_lt .output
  simp only [Arr.size] at h2
  change par k 8 8 + _ ≤ _ at h2
  simp only [v41, v70030, v24, v1, v8, a_add64, a_shl, a_mulWide]
  show _ = par k 8 8 + 8192 * _
  norm_num; omega
end

theorem or1_zero {x y : Nat} : AluOp.apply (.or 1) [x, y] = 0 ↔ x % 2 = 0 ∧ y % 2 = 0 := by
  change (x ||| y) % 2 ^ 1 = 0 ↔ _
  rw [Nat.pow_one, ← Nat.and_one_is_mod, Nat.and_or_distrib_right, Nat.or_eq_zero_iff, Nat.and_one_is_mod, Nat.and_one_is_mod]
theorem ind_mod {p : Prop} [Decidable p] : ind p % 2 = 0 ↔ ¬p := by unfold ind; split <;> simp_all

/-- An index cut to eleven bits stays below 2,048 with one of them turned. -/
theorem low_and {x : Nat} : AluOp.apply (.and 32) [x, 2047] < 2048 := by
  rw [a_and, show 2047 = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem low_xor {x : Nat} (hx : x < 2048) : AluOp.apply (.xor 32) [x, 1024] % 2 ^ 32 < 2048 := by
  have := Nat.xor_lt_two_pow (n := 11) (x := x) (y := 1024) hx (by decide)
  rw [show AluOp.apply (.xor 32) [x, 1024] = (x ^^^ 1024) % 2 ^ 32 by simp [AluOp.apply]]; omega

/-- The end of a store to the output: its index is below 2,048, by the branch before. -/
macro "index_lt" : tactic => `(tactic| (simp only [a_gtu, a_leu, a_geu, or1_zero, ind_mod, ind_eq, ind_ne, ne_eq] at *; first | omega | (simp only [a_add] at *; omega)))

/-- A window that is no thread block's text. -/
def untext : Win → Bool | .sp .tmem => false | _ => true
theorem Whole.ldp {e : Env Reg Loc} {R : Loc → Prop} {sp : Win} {w n a : Nat} {K : List Nat → Tree} (hs : untext sp = true) (h : ∀ as : List Nat, Whole e R (K as)) : Whole e R (.act (.ld sp w n a) K) := ⟨fun he => by subst he; exact absurd hs (by decide), trivial, fun as _ => h as⟩

section
variable (h : Setup k d) (t : Thread k)
include h
/-- The row's workspace. -/
def wbase (k : KLaunch) (t : Thread k) : Nat := Arr.workspace.addr k + 16384 * rw_ k t.1

omit t in
theorem work_elems (t : Thread k) {ρ i a : Nat} (hρ : ρ < rows k) (hi : i < 2048) (ha : a = Arr.workspace.addr k + 16384 * ρ + 8 * i) :
    ∃ fps, (env k d t).elems (.sp .global) 4 2 a = some fps ∧ ∀ fp ∈ fps, ∀ l ∈ fp, Mine k ρ l := by
  subst ha
  obtain ⟨h1, h2⟩ := h.host.arrays .workspace
  have h3 : 8 ∣ Arr.workspace.addr k := h1
  simp only [Arr.size] at h2
  refine ⟨_, h.elems_gl t (buf_work h hρ) (by omega) (by omega) (by omega) (by omega), fun fp hf l hl => ?_⟩
  obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hf
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have := List.mem_range.1 hj; have := List.mem_range.1 hi'
  exact ⟨_, .inr ⟨by omega, by omega⟩, hρ, rfl⟩
theorem st_work {p i v w : Nat} (hp : p = (wbase k t + 8 * i) % 2 ^ 64) (hi : i < 2048) : (Act.st (.sp .global) 4 (dis 64 p 0) [v, w]).into (env k d t) (Rg k t) := by
  subst hp
  have h1 := h.row33 t; have h4 := h.arr_lt .workspace
  simp only [Arr.size] at h4
  have h5 : Arr.workspace.addr k + 16384 * rw_ k t.1 + 8 * i < 2 ^ 64 := by omega
  intro fps he fp hf l hl
  obtain ⟨_, h6, h7⟩ := work_elems h t h1.1 hi rfl
  rw [wbase, Nat.mod_eq_of_lt h5, dis0 h5, show [v, w].length = 2 from rfl, h6] at he
  cases he
  exact mine_rg h t (h7 fp hf l hl)

theorem s1266 : v1266 k t = wbase k t := by
  have h1 := h.row33 t; have h2 := h.arr_lt .workspace
  simp only [Arr.size] at h2
  change par k 24 8 + _ ≤ _ at h2
  simp only [v1266, v1265, v70005, v24, v1, a_add64, a_mulWide, a_shl]
  change _ = par k 24 8 + _
  norm_num; omega
/-- A merged entry's store to the workspace. -/
theorem st_wsp {b r v w : Nat} (hb : b = wbase k t) (hr : r % 2 ^ 32 < 2048) : (Act.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [b, AluOp.apply (.mulWide 32 false) [r, 8]]) 0) [v, w]).into (env k d t) (Rg k t) :=
  st_work h t (by rw [hb, a_add64, a_mulWide]; norm_num; omega) hr

/-- The pointer of the loop that fills a short row's output. -/
def AtO (k : KLaunch) (t : Thread k) (c p : Nat) : Prop := p = obase k t + 4 * ((c + 1024) % 2 ^ 32) ∧ (c + 1024) % 2 ^ 32 < 2048
theorem AtO.next {c p : Nat} (hw : AtO k t c p) (hb : AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [c, 1024], c] ≠ 0) : AtO k t (AluOp.apply (.add 32) [c, 1024]) (AluOp.apply (.add 64) [p, 4096]) := by
  obtain ⟨hp, h2⟩ := hw
  have h1 := h.row33 t; have h4 := h.arr_lt .output
  simp only [Arr.size] at h4
  rw [a_ltu, ind_ne, a_add] at hb
  rw [a_add, a_add64]
  unfold AtO obase at *
  generalize rw_ k t.1 = ρ at *
  refine ⟨?_, ?_⟩ <;> omega
theorem AtO.start : AtO k t (AluOp.apply (.or 32) [v2 k t, 4294966272]) (AluOp.apply (.add 64) [v8 k t, v34 k t]) := by
  have h3 := h.tid t
  have h4 : AluOp.apply (.or 32) [v2 k t, 4294966272] = 4294966272 + t.2.val := by
    change AluOp.apply (.or 32) [t.2.val, 4294966272] = _
    rw [a_or, Nat.or_comm, show 4294966272 = 2 ^ 10 * 4194303 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [h4, h.s34]
  unfold AtO obase
  omega
theorem st_ato {c p v : Nat} (hw : AtO k t c p) : (Act.st (.sp .global) 4 (dis 64 p 0) [v]).into (env k d t) (Rg k t) := by
  have h1 := h.row33 t; have h2 := h.arr_lt .output
  simp only [Arr.size] at h2
  obtain ⟨hp, hr⟩ := hw
  generalize (c + 1024) % 2 ^ 32 = r at hr hp
  have ha : obase k t + 4 * r < 2 ^ 64 := by
    unfold obase; have := h1.1; clear h1; generalize rw_ k t.1 = ρ at *; omega
  intro fps he fp hf l hl
  rw [hp, dis0 ha, show [v].length = 1 from rfl, obase, out_elems h t h1.1 hr rfl] at he
  cases he
  rw [List.mem_singleton.1 hf] at hl
  exact mine_rg h t (outw_mine h h1.1 hr l hl)
end

open Lean Elab Tactic Meta in
/-- The proof that a tree is whole, written node by node: a leaf is whole by the theorem of the cut point there, its pointers being the row's output, or by what is known of a loop's next round. -/
partial def wholeTerm (stx : TSyntax `ident) (h k d t e R T : Expr) : TermElabM Expr := do
  let T := T.headBeta
  let nat := mkConst ``Nat
  let side (g : Expr) : TermElabM Expr := do
    let m ← mkFreshExprMVar g
    let gs ← try Tactic.run m.mvarId! (evalTactic (← `(tactic| first | (with_reducible assumption) | (with_reducible exact s41 $stx _) | (with_reducible exact pack8 $stx _ ‹_›) | exact pack8 $stx _ (s41 $stx _) | (with_reducible exact s1266 $stx _) | (with_reducible exact AtO.next $stx _ ‹_› ‹_›) | exact AtO.start $stx _ | (with_reducible exact low_and) | (with_reducible exact low_xor ‹_›) | (with_reducible exact Nat.mod_lt_of_lt ‹_›) | index_lt))) catch _ => throwError "side {m.mvarId!}"
    unless gs.isEmpty do throwError "side {g}"
    instantiateMVars m
  let leaf (f : Expr) (args : Array Expr) : TermElabM Expr := do
    let mut f := f
    let mut ty ← inferType f
    for a in args do
      let .forallE .. := ← whnfR ty | throwError "leaf {ty}"
      f := mkApp f a; ty ← inferType f
    while ty.isForall do
      f := mkApp f (← side ty.bindingDomain!); ty ← inferType f
    return f
  match T.getAppFn, T.getAppArgs with
  | .const ``br _, #[w, A, B] =>
    let z := mkNatLit 0
    let e0 := mkApp3 (mkConst ``Eq [.succ .zero]) nat w z
    let p0 ← withLocalDeclD `hb e0 fun x => do mkLambdaFVars #[x] (← wholeTerm stx h k d t e R A)
    let p1 ← withLocalDeclD `hb (mkApp3 (mkConst ``Ne [.succ .zero]) nat w z) fun x => do mkLambdaFVars #[x] (← wholeTerm stx h k d t e R B)
    return mkAppN (mkConst ``Whole.br') #[e, R, w, A, B, p0, p1]
  | .const ``Tree.done _, _ => return mkApp2 (mkConst ``Whole.done') e R
  | .const ``Tree.more _, _ => return mkApp2 (mkConst ``Whole.more') e R
  | .const ``Tree.tau _, #[A] => return mkApp4 (mkConst ``Whole.tau') e R A (← wholeTerm stx h k d t e R A)
  | .const ``Tree.act _, #[a, K] =>
    let p ← withLocalDeclD `as (mkApp (mkConst ``List [.zero]) nat) fun x => do mkLambdaFVars #[x] (← wholeTerm stx h k d t e R (K.beta #[x]))
    let as := a.getAppArgs
    let own (c r : Lean.Name) := mkAppN (mkConst c) (#[e, R, K, p] ++ as ++ #[mkAppN (mkConst r) (#[k, d, h, t] ++ as)])
    let free (c : Lean.Name) := mkAppN (mkConst c) (#[e, R, K, p] ++ as)
    match a.getAppFn.constName! with
    | ``Act.ld => return mkAppN (mkConst ``Whole.ldp) #[e, R, as[0]!, as[1]!, as[2]!, as[3]!, K, mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true), p]
    | ``Act.coll => return free ``Whole.coll'
    | ``Act.bar => return free ``Whole.bar'
    | ``Act.arr => return free ``Whole.arr'
    | ``Act.await => return free ``Whole.await'
    | ``Act.poll => return free ``Whole.poll'
    | ``Act.pick => return free ``Whole.pick'
    | ``Act.mapa => return free ``Whole.mapa'
    | ``Act.atom => return own ``Whole.atom' ``at_own
    | ``Act.mbInit => return own ``Whole.mb' ``mb_own
    | ``Act.expect => return own ``Whole.ex' ``ex_own
    | ``Act.copy => return own ``Whole.cp' ``cp_own
    | ``Act.st =>
      let st (r : Lean.Name) := mkAppN (mkConst ``Whole.st') (#[e, R, K, p] ++ as ++ #[mkAppN (mkConst r) #[k, d, h, t, as[1]!, as[2]!, as[3]!]])
      match as[0]!.getAppFn.constName!, as[0]!.getAppArgs with
      | ``Win.cluster, _ => return st ``st_clu
      | _, #[.const ``Space.shared _] => return st ``st_sh
      | _, #[.const ``Space.local _] => return st ``st_loc
      | _, _ =>
        let g := mkApp3 (mkConst ``Act.into) e R a
        let m ← mkFreshExprMVar g
        let gs ← Tactic.run m.mvarId! (evalTactic (← `(tactic| with_reducible first | refine st_out $stx _ ?_ ?_ | exact st_ato $stx _ ‹_› | refine st_msk $stx _ ?_ | refine st_wsp $stx _ ?_ ?_)))
        for g in gs do g.assign (← g.withContext do side (← g.getType))
        return mkAppN (mkConst ``Whole.st') (#[e, R, K, p] ++ as ++ #[← instantiateMVars m])
    | c => throwError "act {c}"
  | .const (.str _ s) _, args =>
    unless s.startsWith "T" || s.startsWith "B" do throwError "leaf {T}"
    let nm : Lean.Name := .str (.str (.str .anonymous "Lachesis") "TopK") ("wh" ++ (if s.startsWith "T" then "" else "B") ++ (s.drop 1).toString)
    -- the tree's arguments are `k t F`, the next rounds, the registers; the theorem's `k d t h F`, each next round with what is known of it, the registers
    let mut ys := #[k, d, t, h, args[2]!]
    for a in args[3:] do
      if (← inferType a).isForall || (← inferType a).isConstOf ``Tree then ys := ys.push a |>.push (← known a) else ys := ys.push a
    leaf (mkConst nm) ys
  | f, args => leaf (← known f) args
where known (f : Expr) : MetaM Expr := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let c := d.type.getForallBody
    if c.isApp && c.getAppArgs.back!.getAppFn == f then return d.toExpr
  throwError "nothing known of {f}"

open Lean Elab Tactic Meta in
/-- The goal says that a cut point's tree is whole. -/
elab "whole" h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let #[e, R, T] := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs | throwError "goal"
  let #[k, d, t] := e.getAppArgs | throwError "env"
  let some T ← unfoldDefinition? T | throwError "tree"
  g.assign (← instantiateMVars (← Term.withSynthesize (wholeTerm h (← Term.elabTerm h none) k d t e R T)))

open Lean Elab Tactic Meta in
/-- One round more of a loop: the term is the round's theorem, and the kernel alone sees that the goal's tree is that round. -/
elab "round" t:term : tactic => withMainContext do
  let e ← instantiateMVars (← Term.withSynthesize (Term.elabTerm t none))
  (← getMainGoal).assign e
end Lachesis.TopK
