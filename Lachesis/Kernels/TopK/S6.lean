import Kernels.TopK.S5
import Kernels.TopK.K5
import Kernels.TopK.N2

/-! # The steps after the third, whatever their threads are told: where they store, and where they meet

As `S1.lean`, for RESCAN1's and SINGLE1's points: `Meek` where nothing goes to global memory, `Loud` where the row's own output does. The theorems of the points are written by a program. -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The lines of these steps' bars, and what follows up to the cluster's: `f`, whether the last round leads to the listed way. No warp meets after the last bar before an arrival. -/
noncomputable def G5 (f : Bool) (s : Nat) : Option (List Nat) :=
  if s = 7784 then some [7785] else if s = 5802 then some [5816] else if s = 8878 then some [8892] else if s = 8054 then some [8068] else if s = 7871 then (if f then some [7903] else some []) else Gb s

/-- The tree stays in the thread's block, but for what lies within `Y`. -/
def Meek (d : KDecoded) (t : Thread k) (Y : Loc → Prop) (f : Bool) (T : Tree) : Prop := ∀ (M0 : Mem) (Inp : Loc → Prop), Stay (env k d t) M0 Inp (fun l => Shr t.1 l ∨ Y l) (G5 f) [] T
/-- The same of a tree that stores to the row's own global memory, by what is known of its stores. -/
def Loud (d : KDecoded) (t : Thread k) (Y : Loc → Prop) (f : Bool) (T : Tree) : Prop := (∀ l, Mine k (rw_ k t.1) l → Y l) → Whole (env k d t) (Rg k t) T → ∀ (M0 : Mem) (Inp : Loc → Prop), Stay (env k d t) M0 Inp (fun l => Shr t.1 l ∨ Y l) (G5 f) [] T

section
variable {t : Thread k} {Y : Loc → Prop} {f : Bool}
theorem Meek.br' {w : Nat} {T0 T1 : Tree} (h0 : Meek d t Y f T0) (h1 : Meek d t Y f T1) : Meek d t Y f (br w T0 T1) := by unfold br; split <;> assumption
theorem Meek.act' (h : Setup k d) {a : Act} {K : List Nat → Tree} (ha : a.mild = true) (hK : ∀ as : List Nat, Meek d t Y f (K as)) : Meek d t Y f (.act a K) := fun M0 Inp => Stay.mild h ha fun as _ => hK as M0 Inp
theorem Meek.coll' {s x : Nat} {g} {K : List Nat → Tree} (hs : ∀ f, G5 f s = none) (h : ∀ as : List Nat, Meek d t Y f (K as)) : Meek d t Y f (.act (.coll s x g) K) :=
  fun M0 Inp => ⟨hs _, [], .inr ⟨rfl, rfl⟩, fun x => h [x] M0 Inp⟩
theorem Meek.bar' {s : Nat} {K : List Nat → Tree} (hs : ∀ f, G5 f s = some []) (h : ∀ as : List Nat, Meek d t Y f (K as)) : Meek d t Y f (.act (.bar s) K) :=
  fun M0 Inp => ⟨rfl, [], hs _, h [] M0 Inp⟩
theorem Meek.tau' {T : Tree} (h : Meek d t Y f T) : Meek d t Y f (.tau T) := h
theorem Meek.more' : Meek d t Y f .more := fun _ _ => trivial
theorem Meek.done' : Meek d t Y f .done := fun _ _ => trivial

theorem Loud.br' {w : Nat} {T0 T1 : Tree} (h0 : Loud d t Y f T0) (h1 : Loud d t Y f T1) : Loud d t Y f (br w T0 T1) := by unfold br; split <;> assumption
/-- An act of the emissions: as before, or a store to global memory. -/
def Act.loud : Act → Bool | .st (.sp .global) .. => true | a => a.mild
theorem Loud.act' (h : Setup k d) {a : Act} {K : List Nat → Tree} (ha : a.loud = true) (hK : ∀ as : List Nat, Loud d t Y f (K as)) : Loud d t Y f (.act a K) := fun hY hw M0 Inp => by
  by_cases hm : a.mild = true
  · exact Stay.mild h hm fun as hs => hK as hY (hw.2.2 as hs.1) M0 Inp
  · cases a with
    | st sp w p vs => cases sp with
      | sp s => cases s with
        | global => exact ⟨fun fps he fp hf l hl => .inr (hY l (into_mine h rfl hw.2.1 fps he fp hf l hl)), fun as hs => hK as hY (hw.2.2 as hs.1) M0 Inp⟩
        | _ => exact absurd ha hm
      | _ => exact absurd ha hm
    | _ => exact absurd ha hm
theorem Loud.bar' {s : Nat} {K : List Nat → Tree} (hs : ∀ f, G5 f s = some []) (h : ∀ as : List Nat, Loud d t Y f (K as)) : Loud d t Y f (.act (.bar s) K) :=
  fun hY hw M0 Inp => ⟨rfl, [], hs _, h [] hY (hw.2.2 [] rfl) M0 Inp⟩
theorem Loud.tau' {T : Tree} (h : Loud d t Y f T) : Loud d t Y f (.tau T) := h
theorem Loud.more' : Loud d t Y f .more := fun _ _ _ _ => trivial
theorem Loud.done' : Loud d t Y f .done := fun _ _ _ _ => trivial
end

open Lean Elab Tactic Meta in
/-- As `mildTerm`, by the theorems in `ns`. -/
partial def meekTerm (ns pre : String) (ctx : Array Expr) (hs T : Expr) : MetaM Expr := do
  let T := T.headBeta
  let go := meekTerm ns pre ctx hs
  let nm (s : String) : Lean.Name := .str (.str (.str (.str .anonymous "Lachesis") "TopK") ns) s
  let c5 := ctx[:5].toArray
  match T.getAppFn, T.getAppArgs with
  | .const ``br _, #[w, A, B] => return mkAppN (mkConst (nm "br'")) (c5 ++ #[w, A, B, ← go A, ← go B])
  | .const ``Tree.more _, _ => return mkAppN (mkConst (nm "more'")) c5
  | .const ``Tree.done _, _ => return mkAppN (mkConst (nm "done'")) c5
  | .const ``Tree.tau _, #[A] => return mkAppN (mkConst (nm "tau'")) (c5 ++ #[A, ← go A])
  | .const ``Tree.act _, #[a, K] =>
    let p ← withLocalDeclD `as (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun x => do mkLambdaFVars #[x] (← go (K.beta #[x]))
    let as := a.getAppArgs
    let lt := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let rf (x : Expr) := mkLambda `f .default (mkConst ``Bool) (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``Option [.zero]) lt) x)
    match a.getAppFn.constName! with
    | ``Act.coll => return mkAppN (mkConst (nm "coll'")) (c5 ++ #[as[0]!, as[1]!, as[2]!, K, rf (mkApp (mkConst ``Option.none [.zero]) lt), p])
    | ``Act.bar => return mkAppN (mkConst (nm "bar'")) (c5 ++ #[as[0]!, K, rf (mkApp2 (mkConst ``Option.some [.zero]) lt (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))), p])
    | _ => return mkAppN (mkConst (nm "act'")) (c5 ++ #[hs, a, K, mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true), p])
  | .const (.str _ s) _, args =>
    unless s.startsWith "T" || s.startsWith "B" do throwError "leaf {T}"
    let nm : Lean.Name := .str (.str (.str .anonymous "Lachesis") "TopK") (pre ++ (if s.startsWith "T" then "" else "B") ++ (s.drop 1).toString)
    let mut ys := ctx.push args[2]!
    for a in args[3:] do
      if (← inferType a).isForall || (← inferType a).isConstOf ``Tree then ys := ys.push a |>.push (← known a) else ys := ys.push a
    return mkAppN (mkConst nm) ys
  | g, args => return mkAppN (← known g) args
where
  known (g : Expr) : MetaM Expr := do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let c := d.type.getForallBody
      if c.isApp && c.getAppArgs.back!.getAppFn == g then return d.toExpr
    throwError "nothing known of {g}"
open Lean Elab Tactic Meta in
elab "meek" ns:str pre:str h:term:max hs:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let #[k, d, t, Y, f, T] := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs | throwError "goal"
  let h ← instantiateMVars (← Term.withSynthesize (Term.elabTerm h none))
  let hs ← instantiateMVars (← Term.withSynthesize (Term.elabTerm hs none))
  let T ← match T.getAppFn with
    | .const (.str _ s) _ => if (s.startsWith "T" || s.startsWith "B") && (s.drop 1).isNat then pure ((← unfoldDefinition? T).getD T) else pure T
    | _ => pure T
  g.assign (← instantiateMVars (← meekTerm ns.getString pre.getString #[k, d, t, Y, f, h] hs T))

/-- What these steps do at their ends: `m12648`, `m15746` and `m14921` send the counts round. -/
structure Leaf5 (d : KDecoded) (t : Thread k) (Y : Loc → Prop) (f : Bool) : Prop where
  set : Setup k d
  m12648 : ∀ F s c : Nat, Meek d t Y f (T12648 (k := k) (t := t) F s c)
  m15746 : ∀ F s rm : Nat, Meek d t Y f (T15746 (k := k) (t := t) F s rm)
  m14921 : ∀ F s rm a b c : Nat, Meek d t Y f (T14921 (k := k) (t := t) F s rm a b c)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

/-- One of the first eight threads stores a word of block `r`'s in block `q`'s own memory. -/
theorem Stay.put {M0 : Mem} {Inp Y : Loc → Prop} {G : Nat → Option (List Nat)} {L : List Nat} {a w v x : Nat} {nm : String} {T : Tree} (hr : r < 8) (hq : q < 8) (hv : ∀ {al c o : Nat}, o < 32 → 4 % al = 0 → o % al = 0 → shLoc al c (a + o) = some (.byte nm (some (c, none)) o)) (ha : a + 32 ≤ 1280)
    (hw : w = win k (tb h hρ r q) + a) (hv0 : v = (AluOp.shl 32).apply [v0 k (tb h hρ r q), 2]) (hY : ∀ l ∈ wv (blk h hρ q) nm (4 * r), Y l) (hT : Stay (eb h hρ r q) M0 Inp (fun l => Shr (blk h hρ r) l ∨ Y l) G L T) :
    Stay (eb h hρ r q) M0 Inp (fun l => Shr (blk h hρ r) l ∨ Y l) G L (.act (.mapa w q) fun as => .act (.st .cluster 4 (dis 32 ((AluOp.add 32).apply [as.getD 0 0, v]) 0) [x]) fun _ => T) := by
  subst hw hv0
  have hmp : (eb h hρ r q).mapa (win k (tb h hρ r q) + a) q = some (q * 2 ^ 24 + a) := by
    rw [h.mapa, win_r h hρ hr]
    have g1 : (r * 2 ^ 24 + a) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + a) % W24 = a := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, hq⟩]
  refine Stay.mild h rfl fun as has => ?_
  have := has.2 _ hmp; subst this
  beta_reduce
  refine ⟨fun fps he fp hf l hl => ?_, fun _ _ => hT⟩
  have had : dis 32 ((AluOp.add 32).apply [q * 2 ^ 24 + a, (AluOp.shl 32).apply [v0 k (tb h hρ r q), 2]]) 0 = q * 2 ^ 24 + (a + 4 * r) := by
    rw [show v0 k (tb h hρ r q) = r from blk_rk h hρ hr, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; exact (dis0 (by omega)).trans (by omega)
  replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
  rw [List.getD_cons_zero, had, elems_cvG h hρ (fun h1 h2 h3 => hv h1 h2 h3) (by omega) hq (by omega) (by omega)] at he
  cases he; rw [List.mem_singleton.1 hf] at hl; exact .inr (hY l hl)

/-- The counts are sent to the others' `nmK`. -/
theorem leaf5 {Y : Loc → Prop} {f : Bool} (hr : r < 8) (hq : q < 1024) (hY : ∀ l, Y6 k d h hρ r l → Y l) : Leaf5 d (tb h hρ r q) Y f where
  set := h
  m12648 := fun F _ _ => fun M0 Inp => by
    refine ⟨rfl, [5816], rfl, Stay.mild h rfl fun a _ => Stay.mild h rfl fun a1 _ => Stay.br' (fun hc => ?_) fun _ => ⟨rfl, rfl, _, rfl⟩⟩
    have e2 : v2 k (tb h hρ r q) = q := th_val h hq
    rw [v2089, e2, a_gtu, ind_eq] at hc; rw [e2]
    exact Stay.put h hρ hr (by omega) (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) rfl rfl (fun l hl => (hY l ⟨q, by omega, hl⟩)) ⟨rfl, rfl, _, rfl⟩
  m15746 := fun F _ _ => fun M0 Inp => by
    refine ⟨rfl, [8892], rfl, Stay.mild h rfl fun a _ => Stay.mild h rfl fun a1 _ => Stay.br' (fun hc => ?_) fun _ => ⟨rfl, rfl, _, rfl⟩⟩
    have e2 : v2 k (tb h hρ r q) = q := th_val h hq
    rw [v2089, e2, a_gtu, ind_eq] at hc; rw [e2]
    exact Stay.put h hρ hr (by omega) (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) rfl rfl (fun l hl => (hY l ⟨q, by omega, hl⟩)) ⟨rfl, rfl, _, rfl⟩
  m14921 := fun F _ _ _ _ _ => fun M0 Inp => by
    refine ⟨rfl, [8068], rfl, Stay.br' (fun hc => Stay.mild h rfl fun a _ => Stay.mild h rfl fun a1 _ => ?_) fun _ => ⟨rfl, rfl, _, rfl⟩⟩
    have e2 : v2 k (tb h hρ r q) = q := th_val h hq
    rw [v2089, e2, a_gtu, ind_eq] at hc; rw [e2]
    exact Stay.put h hρ hr (by omega) (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) rfl rfl (fun l hl => (hY l ⟨q, by omega, hl⟩)) ⟨rfl, rfl, _, rfl⟩
end
end Lachesis.TopK
#print axioms Lachesis.TopK.leaf5
