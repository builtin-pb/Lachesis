import Kernels.TopK.E7
import Kernels.TopK.H4

/-! # The third step whatever its threads are told: where they store, and where they meet

What a thread stores through its own window is its block's (`Mild`); so all there is to follow is the lines of the bars and the meetings, and the stores through the cluster's window. The theorems of the text's points are written by a program. -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- An act that no one meets at, and that stores through the thread's own window only. -/
def Act.mild : Act → Bool | .ld .. | .pick .. | .mapa .. | .atom .. | .st (.sp .shared) .. | .st (.sp .local) .. => true | _ => false

/-- The lines of the third step's bars, and what follows in warp `w` up to the cluster's. -/
def G3 (w s : Nat) : Option (List Nat) :=
  if s = 9522 then some [9536] else if s = 4372 then some [4373] else if s = 5334 then some (if w = 0 then [5340, 5342, 5344, 5346, 5348, 5350, 5352, 5354, 5356, 5358, 5408] else [5408])
  else if s = 3805 ∨ s = 3824 ∨ s = 3921 ∨ s = 4552 ∨ s = 5310 then some [] else none

/-- What a thread stores through its own window is its block's. -/
theorem own_loc (h : Setup k d) {t : Thread k} : ∀ sp al a l, sp = .shared ∨ sp = .local → (env k d t).locate (.sp sp) al a = some l → Shr t.1 l := fun sp al a l hs hl => by
  rcases hs with rfl | rfl
  · rw [h.locate_sh] at hl; split at hl
    · obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some hl
      split at h <;> cases h; exact ⟨_, _, _, rfl⟩
    · cases hl
  · change k.locate d t.1 t.2 (.sp .local) al a = _ at hl
    simp only [KLaunch.locate, Vars.locateIn] at hl
    obtain ⟨v, o, rfl⟩ := locate_shape hl; exact ⟨_, _, _, rfl⟩

/-- The tree stays in the thread's block, but for what goes through the cluster's window within `Y`. -/
def Mild (d : KDecoded) (t : Thread k) (Y : Loc → Prop) (T : Tree) : Prop := ∀ (M0 : Mem) (Inp : Loc → Prop), Stay (env k d t) M0 Inp (fun l => Shr t.1 l ∨ Y l) (G3 (t.2.val / 32)) [] T

section
variable {t : Thread k} {Y : Loc → Prop}
theorem Mild.br' {w : Nat} {T0 T1 : Tree} (h0 : Mild d t Y T0) (h1 : Mild d t Y T1) : Mild d t Y (br w T0 T1) := by unfold br; split <;> assumption
theorem Act.mild_into (h : Setup k d) {a : Act} (ha : a.mild = true) : a.into (env k d t) (fun l => Shr t.1 l ∨ Y l) := by
  have hl := own_loc h (t := t)
  have hst {sp : Space} (hs : sp = .shared ∨ sp = .local) {wd a : Nat} {vs : List Nat} : (Act.st (.sp sp) wd a vs).into (env k d t) (fun l => Shr t.1 l ∨ Y l) := fun fps he fp hf l hl' => by
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨_, -, he⟩ := he
    obtain ⟨i, -, hi⟩ := mapM_mem he fp hf
    obtain ⟨j, -, hj⟩ := mapM_mem hi l hl'
    exact .inl (hl _ _ _ _ hs hj)
  cases a with
  | st sp => cases sp with
    | sp s => cases s <;> first | exact hst (.inl rfl) | exact hst (.inr rfl) | cases ha
    | _ => cases ha
  | atom op a v => intro fp he l hl'
                   simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
                   obtain ⟨_, -, he⟩ := he
                   obtain ⟨j, -, hj⟩ := mapM_mem he l hl'
                   exact .inl (hl _ _ _ _ (.inl rfl) hj)
  | ld | pick | mapa => trivial
  | _ => cases ha
theorem Stay.mild (h : Setup k d) {G : Nat → Option (List Nat)} {L : List Nat} {M0 : Mem} {Inp : Loc → Prop} {a : Act} {K : List Nat → Tree} (ha : a.mild = true) (hK : ∀ as, a.told (env k d t) M0 Inp as → Stay (env k d t) M0 Inp (fun l => Shr t.1 l ∨ Y l) G L (K as)) : Stay (env k d t) M0 Inp (fun l => Shr t.1 l ∨ Y l) G L (.act a K) := by
  have := Act.mild_into (t := t) (Y := Y) h ha
  cases a <;> first | exact ⟨this, hK⟩ | cases ha
theorem Mild.act' (h : Setup k d) {a : Act} {K : List Nat → Tree} (ha : a.mild = true) (hK : ∀ as : List Nat, Mild d t Y (K as)) : Mild d t Y (.act a K) := fun M0 Inp => Stay.mild h ha fun as _ => hK as M0 Inp
theorem Mild.coll' {s x : Nat} {f} {K : List Nat → Tree} (hs : ∀ w, G3 w s = none) (h : ∀ as : List Nat, Mild d t Y (K as)) : Mild d t Y (.act (.coll s x f) K) :=
  fun M0 Inp => ⟨hs _, [], .inr ⟨rfl, rfl⟩, fun x => h [x] M0 Inp⟩
theorem Mild.bar' {s : Nat} {K : List Nat → Tree} (hs : ∀ w, G3 w s = some []) (h : ∀ as : List Nat, Mild d t Y (K as)) : Mild d t Y (.act (.bar s) K) :=
  fun M0 Inp => ⟨rfl, [], hs _, h [] M0 Inp⟩
theorem Mild.tau' {T : Tree} (h : Mild d t Y T) : Mild d t Y (.tau T) := h
theorem Mild.more' : Mild d t Y .more := fun _ _ => trivial
/-- PROBE1's end: a bar, and the cluster's. -/
theorem md11372 (_ : Setup k d) (F : Nat) (a8956 a8957 a8958 a8959 a8985 a52845 a53321 : Nat) : Mild d t Y (T11372 (t := t) F a8956 a8957 a8958 a8959 a8985 a52845 a53321) := fun _ _ => ⟨rfl, [4373], rfl, rfl, rfl, _, rfl⟩
end

open Lean Elab Tactic Meta in
/-- The proof that a tree is mild, node by node, by the theorems of the points at its leaves; `ctx` are the arguments that all of them share, `hs` the launch's setting. -/
partial def mildTerm (ctx : Array Expr) (hs T : Expr) : MetaM Expr := do
  let T := T.headBeta
  let go := mildTerm ctx hs
  match T.getAppFn, T.getAppArgs with
  | .const ``br _, #[w, A, B] => mkAppOptM ``Mild.br' #[none, none, none, none, w, A, B, ← go A, ← go B]
  | .const ``Tree.more _, _ => mkAppOptM ``Mild.more' #[ctx[0]!, ctx[1]!, ctx[2]!, ctx[3]!]
  | .const ``Tree.tau _, #[A] => mkAppOptM ``Mild.tau' #[ctx[0]!, ctx[1]!, ctx[2]!, ctx[3]!, A, ← go A]
  | .const ``Tree.act _, #[a, K] =>
    let p ← withLocalDeclD `as (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun x => do mkLambdaFVars #[x] (← go (K.beta #[x]))
    let as := a.getAppArgs
    let lt := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let rf (x : Expr) := mkLambda `w .default (mkConst ``Nat) (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``Option [.zero]) lt) x)
    let pre := #[ctx[0]!, ctx[1]!, ctx[2]!, ctx[3]!]
    match a.getAppFn.constName! with
    | ``Act.coll => return mkAppN (mkConst ``Mild.coll') (pre ++ #[as[0]!, as[1]!, as[2]!, K, rf (mkApp (mkConst ``Option.none [.zero]) lt), p])
    | ``Act.bar => return mkAppN (mkConst ``Mild.bar') (pre ++ #[as[0]!, K, rf (mkApp2 (mkConst ``Option.some [.zero]) lt (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))), p])
    | _ => return mkAppN (mkConst ``Mild.act') (pre ++ #[hs, a, K, mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true), p])
  | .const (.str _ s) _, args =>
    unless s.startsWith "T" || s.startsWith "B" do throwError "leaf {T}"
    let nm : Lean.Name := .str (.str (.str .anonymous "Lachesis") "TopK") ("md" ++ (if s.startsWith "T" then "" else "B") ++ (s.drop 1).toString)
    let mut ys := ctx.push args[2]!
    for a in args[3:] do
      if (← inferType a).isForall || (← inferType a).isConstOf ``Tree then ys := ys.push a |>.push (← known a) else ys := ys.push a
    return mkAppN (mkConst nm) ys
  | f, args => return mkAppN (← known f) args
where
  known (f : Expr) : MetaM Expr := do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let c := d.type.getForallBody
      if c.isApp && c.getAppArgs.back!.getAppFn == f then return d.toExpr
    throwError "nothing known of {f}"
open Lean Elab Tactic Meta in
elab "mild" h:term:max hs:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let #[k, d, t, Y, T] := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs | throwError "goal"
  let h ← instantiateMVars (← Term.withSynthesize (Term.elabTerm h none))
  let hs ← instantiateMVars (← Term.withSynthesize (Term.elabTerm hs none))
  let some T ← unfoldDefinition? T | throwError "tree"
  let p ← instantiateMVars (← mildTerm #[k, d, t, Y, h] hs T)
  g.assign p

/-- What the scatter's points and SINGLE1's end in: the counts sent round, and the least and greatest key. -/
structure Leaf3 (d : KDecoded) (t : Thread k) (Y : Loc → Prop) : Prop where
  set : Setup k d
  m2686 : ∀ F s : Nat, Mild d t Y (T2686 (t := t) F s)
  m12048 : ∀ F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a52845 a53306 a53927 a53930 : Nat, Mild d t Y (T12048 (t := t) F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a52845 a53306 a53927 a53930)
theorem md2686 {t : Thread k} {Y : Loc → Prop} (H : Leaf3 d t Y) (F s : Nat) : Mild d t Y (T2686 (t := t) F s) := H.m2686 F s
theorem md12048 {t : Thread k} {Y : Loc → Prop} (H : Leaf3 d t Y) (F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a52845 a53306 a53927 a53930 : Nat) : Mild d t Y (T12048 (t := t) F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a52845 a53306 a53927 a53930) := H.m12048 F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a52845 a53306 a53927 a53930

/-! ## The points themselves, written by a program -/
section
set_option linter.unusedVariables false
set_option maxRecDepth 100000
variable {t : Thread k} {Y : Loc → Prop}
theorem md11367 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356 : Nat, Mild d t Y (T11367 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356) := by
  intros; mild h h
theorem md11340 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11340 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11313 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11313 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11286 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11286 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11259 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11259 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11232 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11232 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11205 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11205 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11178 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11178 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11151 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11151 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11124 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11124 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11097 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11097 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11070 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11070 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11043 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11043 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md11016 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T11016 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md10989 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T10989 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem md10962 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356 : Nat, Mild d t Y (T10962 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9041 a52845 a53356) := by
  intros; mild h h
theorem mdB10934 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356 : Nat, Mild d t Y (B10934 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356) := by
  intros; mild h h
theorem md10934 (h : Setup k d) (F : Nat) (n : Nat) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356 : Nat, Mild d t Y (T10934 (k := k) (t := t) F n a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356) := by
  induction n with
  | zero => intros; exact Mild.more'
  | succ n ih => intro a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356; exact Mild.tau' (mdB10934 h F (T10934 (k := k) (t := t) F n) ih a8956 a8957 a8958 a8959 a8985 a9000 a52845 a53356)
theorem mdB10903 (h : Setup k d) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7)) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9015 a52845 : Nat, Mild d t Y (B10903 (k := k) (t := t) F rec0 a8956 a8957 a8958 a8959 a8985 a9000 a9015 a52845) := by
  intros; mild h h
theorem md10903 (h : Setup k d) (F : Nat) (n : Nat) : ∀ a8956 a8957 a8958 a8959 a8985 a9000 a9015 a52845 : Nat, Mild d t Y (T10903 (k := k) (t := t) F n a8956 a8957 a8958 a8959 a8985 a9000 a9015 a52845) := by
  induction n with
  | zero => intros; exact Mild.more'
  | succ n ih => intro a8956 a8957 a8958 a8959 a8985 a9000 a9015 a52845; exact Mild.tau' (mdB10903 h F (T10903 (k := k) (t := t) F n) ih a8956 a8957 a8958 a8959 a8985 a9000 a9015 a52845)
theorem md2683 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 : Nat, Mild d t Y (T2683 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708) := by
  intros; mild h h.set
theorem md2663 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1784 a2042 a2059 : Nat, Mild d t Y (T2663 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1784 a2042 a2059) := by
  intros; mild h h.set
theorem md2623 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 : Nat, Mild d t Y (T2623 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784) := by
  intros; mild h h.set
theorem md2603 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1996 a2013 : Nat, Mild d t Y (T2603 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1996 a2013) := by
  intros; mild h h.set
theorem md2563 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 : Nat, Mild d t Y (T2563 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784) := by
  intros; mild h h.set
theorem md2543 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1950 a1967 : Nat, Mild d t Y (T2543 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1950 a1967) := by
  intros; mild h h.set
theorem md2503 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 : Nat, Mild d t Y (T2503 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784) := by
  intros; mild h h.set
theorem md2483 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1904 a1921 : Nat, Mild d t Y (T2483 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1904 a1921) := by
  intros; mild h h.set
theorem md2443 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 : Nat, Mild d t Y (T2443 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784) := by
  intros; mild h h.set
theorem md2423 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1858 a1875 : Nat, Mild d t Y (T2423 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1858 a1875) := by
  intros; mild h h.set
theorem md2383 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 : Nat, Mild d t Y (T2383 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784) := by
  intros; mild h h.set
theorem md2363 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1812 a1829 : Nat, Mild d t Y (T2363 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 a1812 a1829) := by
  intros; mild h h.set
theorem md2323 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784 : Nat, Mild d t Y (T2323 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1784) := by
  intros; mild h h.set
theorem md2303 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1766 a1783 a1784 : Nat, Mild d t Y (T2303 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1766 a1783 a1784) := by
  intros; mild h h.set
theorem md2263 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1738 : Nat, Mild d t Y (T2263 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1738) := by
  intros; mild h h.set
theorem md2243 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1720 a1737 a1738 : Nat, Mild d t Y (T2243 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708 a1711 a1717 a1720 a1737 a1738) := by
  intros; mild h h.set
theorem mdB2195 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4)) : ∀ a1283 a1287 a1289 a1686 a1708 : Nat, Mild d t Y (B2195 (k := k) (t := t) F rec0 a1283 a1287 a1289 a1686 a1708) := by
  intros; mild h h.set
theorem md2195 (h : Leaf3 d t Y) (F : Nat) (n : Nat) : ∀ a1283 a1287 a1289 a1686 a1708 : Nat, Mild d t Y (T2195 (k := k) (t := t) F n a1283 a1287 a1289 a1686 a1708) := by
  induction n with
  | zero => intros; exact Mild.more'
  | succ n ih => intro a1283 a1287 a1289 a1686 a1708; exact Mild.tau' (mdB2195 h F (T2195 (k := k) (t := t) F n) ih a1283 a1287 a1289 a1686 a1708)
theorem md12019 (h : Leaf3 d t Y) (F : Nat) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9865 a9868 a52845 a53306 a53927 : Nat, Mild d t Y (T12019 (k := k) (t := t) F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9865 a9868 a52845 a53306 a53927) := by
  intros; mild h h.set
theorem md35219 (h : Leaf3 d t Y) (F : Nat) : ∀ a62748 a62752 a62754 a63108 a63161 a63176 a63753 a63760 a63761 a63763 a63766 a63769 a63778 a63779 a64077 a64085 : Nat, Mild d t Y (T35219 (k := k) (t := t) F a62748 a62752 a62754 a63108 a63161 a63176 a63753 a63760 a63761 a63763 a63766 a63769 a63778 a63779 a64077 a64085) := by
  intros; mild h h.set
theorem md11954 (h : Leaf3 d t Y) (F : Nat) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9865 a9868 a9875 a9876 a52845 a53306 a53927 : Nat, Mild d t Y (T11954 (k := k) (t := t) F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9865 a9868 a9875 a9876 a52845 a53306 a53927) := by
  intros; mild h h.set
theorem mdB11831 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17)) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9868 a9875 a9876 a9878 a9880 a52845 a53306 a53927 : Nat, Mild d t Y (B11831 (k := k) (t := t) F rec0 a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9868 a9875 a9876 a9878 a9880 a52845 a53306 a53927) := by
  intros; mild h h.set
theorem md11831 (h : Leaf3 d t Y) (F : Nat) (n : Nat) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9868 a9875 a9876 a9878 a9880 a52845 a53306 a53927 : Nat, Mild d t Y (T11831 (k := k) (t := t) F n a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9868 a9875 a9876 a9878 a9880 a52845 a53306 a53927) := by
  induction n with
  | zero => intros; exact Mild.more'
  | succ n ih => intro a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9868 a9875 a9876 a9878 a9880 a52845 a53306 a53927; exact Mild.tau' (mdB11831 h F (T11831 (k := k) (t := t) F n) ih a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a9868 a9875 a9876 a9878 a9880 a52845 a53306 a53927)
theorem md11813 (h : Leaf3 d t Y) (F : Nat) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a52845 a53306 a53927 : Nat, Mild d t Y (T11813 (k := k) (t := t) F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a52845 a53306 a53927) := by
  intros; mild h h.set
theorem md34769 (h : Leaf3 d t Y) (F : Nat) : ∀ a62748 a62752 a62754 a63108 a63161 a63176 a63753 a63760 a63761 a63763 a63766 a63776 a63778 a63779 a63784 : Nat, Mild d t Y (T34769 (k := k) (t := t) F a62748 a62752 a62754 a63108 a63161 a63176 a63753 a63760 a63761 a63763 a63766 a63776 a63778 a63779 a63784) := by
  intros; mild h h.set
theorem mdB11707 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a9762 a52845 a53306 a53927 a63784 : Nat, Mild d t Y (B11707 (k := k) (t := t) F rec0 a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a9762 a52845 a53306 a53927 a63784) := by
  intros; mild h h.set
theorem md11707 (h : Leaf3 d t Y) (F : Nat) (n : Nat) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a9762 a52845 a53306 a53927 a63784 : Nat, Mild d t Y (T11707 (k := k) (t := t) F n a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a9762 a52845 a53306 a53927 a63784) := by
  induction n with
  | zero => intros; exact Mild.more'
  | succ n ih => intro a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a9762 a52845 a53306 a53927 a63784; exact Mild.tau' (mdB11707 h F (T11707 (k := k) (t := t) F n) ih a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9754 a9756 a9757 a9762 a52845 a53306 a53927 a63784)
theorem mdB11688 (h : Leaf3 d t Y) (F : Nat) (rec0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree) (hrec0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Nat, Mild d t Y (rec0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11)) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9745 a52845 a53306 a53927 : Nat, Mild d t Y (B11688 (k := k) (t := t) F rec0 a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9745 a52845 a53306 a53927) := by
  intros; mild h h.set
theorem md11688 (h : Leaf3 d t Y) (F : Nat) (n : Nat) : ∀ a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9745 a52845 a53306 a53927 : Nat, Mild d t Y (T11688 (k := k) (t := t) F n a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9745 a52845 a53306 a53927) := by
  induction n with
  | zero => intros; exact Mild.more'
  | succ n ih => intro a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9745 a52845 a53306 a53927; exact Mild.tau' (mdB11688 h F (T11688 (k := k) (t := t) F n) ih a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9745 a52845 a53306 a53927)
end

/-! ## The points where blocks reach into one another's memory, and the step's trees put together -/

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}

/-- Where block `r` may store in other blocks' memory: its count, and its least and greatest key. -/
def Y3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := ∃ R < 8, l ∈ wv (blk h hρ R) nmC (4 * r) ∨ l ∈ wd (blk h hρ R) (148352 + 4 * r) ∨ l ∈ wd (blk h hρ R) (148384 + 4 * r)
include h hρ

/-- A word stored through the cluster's window. -/
theorem st_cw {R o x : Nat} (hR : R < 8) (ho : o + 4 ≤ 156416) (h4 : o % 4 = 0) {Y : Loc → Prop} (hY : ∀ l ∈ wd (blk h hρ R) o, Y l) : (Act.st .cluster 4 (R * 2 ^ 24 + (1280 + o)) [x]).into (eb h hρ r q) (fun l => Shr (blk h hρ r) l ∨ Y l) := fun fps he fp hf l hl => by
  replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
  rw [elems_cl h hρ hR ho h4] at he
  cases he; rw [List.mem_singleton.1 hf] at hl; exact .inr (hY l hl)

set_option maxRecDepth 100000 in
theorem md12078 (hr : r < 8) (hq : q < 1024) (F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a52845 a53306 a53927 a53930 : Nat) : Mild d (tb h hρ r q) (Y3 k d h hρ r) (T12078 (t := tb h hρ r q) F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a52845 a53306 a53927 a53930) := fun M0 Inp => by
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have hqv : (tb h hρ r q).2.val / 32 = q / 32 := by rw [show (tb h hρ r q).2.val = q from h2]
  have e48 : v48 k (tb h hρ r q) = q / 32 := by rw [v48, h2, a_shr, show Nat.min (5 % 2 ^ 32) 32 = 5 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have e47 : v47 k (tb h hρ r q) = q % 32 := by rw [v47, h2, a_and, show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hqv]
  unfold T12078
  have fin (as : List Nat) : Stay (eb h hρ r q) M0 Inp (fun l => Shr (blk h hρ r) l ∨ Y3 k d h hρ r l) (G3 (q / 32)) [5408] (T12156 (t := tb h hρ r q) F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a52845 a53306 a53927 a53930) := ⟨rfl, rfl, _, rfl⟩
  by_cases hw : q / 32 = 0
  swap
  · refine ⟨rfl, [5408], by unfold G3; simp [hw], ?_⟩
    beta_reduce
    rw [br_pos (by rw [v3548, e48, a_ne, ind_ne]; omega)]
    exact fin []
  refine ⟨rfl, [5340, 5342, 5344, 5346, 5348, 5350, 5352, 5354, 5356, 5358, 5408], by unfold G3; simp [hw], ?_⟩
  beta_reduce
  rw [br_zero (by rw [v3548, e48, a_ne, ind_eq]; omega)]
  refine Stay.mild h rfl fun a _ => Stay.mild h rfl fun a1 _ => ?_
  iterate 10 refine ⟨rfl, _, .inl ⟨rfl, by simp⟩, fun _ => ?_⟩
  refine Stay.br' (fun hc => ?_) fun _ => fin []
  rw [v1187, e47, a_gtu, ind_eq] at hc
  have hq8 : q % 32 < 8 := by omega
  obtain ⟨m1, m2⟩ := s10165 h (tb h hρ r q)
  have h17 : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have h82 : v2094 k (tb h hρ r q) = 4 * r := by rw [v2094, h17, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
  have mp {o' : Nat} (ho : o' ≤ 156416) : (eb h hρ r q).mapa (win k (tb h hρ r q) + (1280 + o')) (q % 32) = some (q % 32 * 2 ^ 24 + (1280 + o')) := by
    rw [h.mapa, win_r h hρ hr]
    have g1 : (r * 2 ^ 24 + (1280 + o')) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + (1280 + o')) % W24 = 1280 + o' := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, by omega⟩]
  have key {o' : Nat} (ho : o' ≤ 150000) : dis 32 (AluOp.apply (.add 32) [q % 32 * 2 ^ 24 + (1280 + o'), v2094 k (tb h hρ r q)]) 0 = q % 32 * 2 ^ 24 + (1280 + (o' + 4 * r)) := by rw [h82, a_add]; exact (dis0 (by omega)).trans (by omega)
  change Stay _ _ _ _ _ _ (told (v10165 k (tb h hρ r q)) (v47 k (tb h hρ r q)) fun a => .act (.st .cluster 4 (dis 32 (AluOp.apply (.add 32) [a, v2094 k (tb h hρ r q)]) 0) [_]) fun _ => told (v10186 k (tb h hρ r q)) (v47 k (tb h hρ r q)) fun a => .act (.st .cluster 4 (dis 32 (AluOp.apply (.add 32) [a, v2094 k (tb h hρ r q)]) 0) [_]) fun _ => _)
  refine Stay.told (by rw [m1, e47]; exact mp (by omega)) (by omega) ?_
  rw [key (by omega)]
  refine ⟨st_cw h hρ (by omega) (by omega) (by omega) fun l hl => ⟨_, by omega, .inr (.inl hl)⟩, fun _ _ => Stay.told (by rw [m2, e47]; exact mp (by omega)) (by omega) ?_⟩
  rw [key (by omega)]
  exact ⟨st_cw h hρ (by omega) (by omega) (by omega) fun l hl => ⟨_, by omega, .inr (.inr hl)⟩, fun _ _ => fin []⟩

set_option maxRecDepth 100000 in
/-- The two ends, for any thread of block `r`. -/
theorem leaf3 (hr : r < 8) (hq : q < 1024) : Leaf3 d (tb h hρ r q) (Y3 k d h hρ r) where
  set := h
  m2686 F s := fun M0 Inp => by
    have h19 : v2 k (tb h hρ r q) = q := th_val h hq
    have hnx (K : List Nat → Tree) (hK : T2686 (t := tb h hρ r q) F s = .act (.bar 9522) K) : K [] = (T2686 (t := tb h hρ r q) F s).next [] := by rw [hK]; rfl
    have e : ∃ K, T2686 (t := tb h hρ r q) F s = .act (.bar 9522) K := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ := e
    have h1 := hnx K hK
    rw [hK]
    refine ⟨rfl, [9536], rfl, ?_⟩
    rw [h1, T2686_next]
    have fin (a b c : Nat) : Stay (eb h hρ r q) M0 Inp (fun l => Shr (blk h hρ r) l ∨ Y3 k d h hρ r l) (G3 ((tb h hρ r q).2.val / 32)) [9536] (T2699 (t := tb h hρ r q) F s a b c) := ⟨rfl, rfl, _, rfl⟩
    refine Stay.mild h rfl fun a _ => Stay.mild h rfl fun a1 _ => Stay.br' (fun hc => ?_) fun _ => fin _ _ _
    rw [v2089, h19, a_gtu, ind_eq] at hc
    have hq8 : q < 8 := by omega
    have hmp : (eb h hρ r q).mapa (v2092 k (tb h hρ r q)) (v2 k (tb h hρ r q)) = some (q * 2 ^ 24 + 1144) := by
      rw [show v2092 k (tb h hρ r q) = win k (tb h hρ r q) + 1144 from rfl, h19, h.mapa, win_r h hρ hr]
      have g1 : (r * 2 ^ 24 + 1144) / W24 = r := by change _ / 2 ^ 24 = _; omega
      have g2 : (r * 2 ^ 24 + 1144) % W24 = 1144 := by change _ % 2 ^ 24 = _; omega
      rw [g1, g2, ite_eq_left ⟨hr, hq8⟩]
    have had : dis 32 (AluOp.apply (.add 32) [q * 2 ^ 24 + 1144, v2094 k (tb h hρ r q)]) 0 = q * 2 ^ 24 + (1144 + 4 * r) := by
      rw [v2094, show v0 k (tb h hρ r q) = r from blk_rk h hρ hr, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; exact (dis0 (by omega)).trans (by omega)
    refine Stay.mild h rfl fun a2 ha2 => ⟨fun fps he fp hf l hl => ?_, fun _ _ => fin _ _ _⟩
    have := ha2.2 _ hmp; subst this
    replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
    rw [List.getD_cons_zero, had, elems_cv h hρ hq8 (by omega) (by omega)] at he
    cases he; rw [List.mem_singleton.1 hf] at hl; exact .inr ⟨q, hq8, .inl hl⟩
  m12048 F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a9756 a9757 a52845 a53306 a53927 a53930 := by
    have m := md12078 h hρ hr hq F a9655 a9656 a9657 a9679 a9682 a9690 a9691 a9695 a52845 a53306 a53927 a53930
    unfold T12048
    refine Mild.bar' (fun _ => rfl) fun _ => ?_
    iterate 10 refine Mild.coll' (fun _ => rfl) fun _ => ?_
    exact Mild.br' (Mild.act' h rfl fun _ => Mild.act' h rfl fun _ => m) m

variable {t : Thread k} {Y : Loc → Prop}
omit h hρ in
theorem mdRec (H : Leaf3 d t Y) (F L s n g b0 : Nat) : Mild d t Y (recH (t := t) F L s n g b0) := by
  have h := H.set
  unfold recH
  refine Mild.act' h rfl fun a => Mild.act' h rfl fun a1 => ?_
  have sg (hn : ¬probed b0) : Mild d t Y (T11538 (t := t) F L s n b0 g (a.getD 0 0) ((AluOp.sub 32).apply [2048, a.getD 0 0]) (bs' (a1.getD 0 0)) 1 0 b0) := by
    rw [single_eq hn]; exact md11688 H F F _ _ _ _ _ _ _ _ _ _ _ _
  beta_reduce
  by_cases h1 : c1 b0 = 0
  · by_cases h2 : c2 b0 = 0
    · rw [h1, h2, br_zero rfl, br_zero rfl]; exact md10903 h F F _ _ _ _ _ _ _ _
    · rw [h1, br_zero rfl, br_pos h2]; exact sg fun hp => h2 hp.2
  · rw [br_pos h1]; exact sg fun hp => h1 hp.1
omit h hρ in
theorem md2172 (H : Leaf3 d t Y) (F L s n g : Nat) : Mild d t Y (T2172 (t := t) F L s n g) := fun M0 Inp => by
  have e : ∃ K, T2172 (t := t) F L s n g = .act (.bar 3824) K := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := e
  have h1 : K [] = (T2172 (t := t) F L s n g).next [] := by rw [hK]; rfl
  rw [hK]
  refine ⟨rfl, [], rfl, ?_⟩
  rw [h1, T2172_next']
  exact Mild.act' H.set rfl (fun a => Mild.br' (Mild.br' (md2195 H F F _ _ _ _ _) (md2686 H _ _)) (mdRec H _ _ _ _ _ _)) M0 Inp
omit h hρ in
theorem md2153 (H : Leaf3 d t Y) (F L s n g x y : Nat) : Mild d t Y (T2153 (t := t) F L s n g x y) := fun M0 Inp => by
  have e : ∃ K, T2153 (t := t) F L s n g x y = .act (.bar 3805) K := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := e
  have h1 : K [] = (T2153 (t := t) F L s n g x y).next [] := by rw [hK]; rfl
  rw [hK]
  refine ⟨rfl, [], rfl, ?_⟩
  rw [h1, T2153_next]
  have h := H.set
  exact Mild.act' h rfl (fun a => Mild.coll' (fun _ => rfl) fun _ => Mild.coll' (fun _ => rfl) fun _ => Mild.br' (Mild.act' h rfl fun _ => Mild.act' h rfl fun _ => Mild.act' h rfl fun _ => md2172 H _ _ _ _ _) (md2172 H _ _ _ _ _)) M0 Inp

/-- **The third step's wide claim**: whatever thread `q` of block `r` is told, it stores in its own block, but for the counts and the keys sent round; and the lines where its warp meets are `G3`. -/
theorem stay3 {F L : Nat} (hr : r < 8) (hq : q < 1024) (M0 : Mem) (Inp : Loc → Prop) : Stay (eb h hρ r q) M0 Inp (fun l => Shr (blk h hρ r) l ∨ Y3 k d h hρ r l) (G3 (q / 32)) [] (((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) := by
  have H := leaf3 h hρ (r := r) hr hq
  have hqv : (tb h hρ r q).2.val = q := th_val h hq
  have : Mild d (tb h hρ r q) (Y3 k d h hρ r) (((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) := by
    rw [T2123_next]
    refine Mild.act' h rfl fun a => ?_
    unfold sc
    iterate 5 refine Mild.coll' (fun _ => rfl) fun _ => ?_
    exact Mild.br' (Mild.act' h rfl fun _ => md2153 H _ _ _ _ _ _ _) (md2153 H _ _ _ _ _ _ _)
  have := this M0 Inp
  rwa [hqv] at this
end
end Lachesis.TopK
#print axioms Lachesis.TopK.stay3
