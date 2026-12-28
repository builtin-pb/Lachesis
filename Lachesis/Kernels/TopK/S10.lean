import Kernels.TopK.S9

/-! # The listed way's steps store where they may, and meet at known lines -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ
set_option maxRecDepth 100000 in
/-- From the sum of PROBE1's round to the listed way's first arrival: a block stores in the others' memories whether its lists are whole. -/
theorem list1_stay {F m p rm c1 c2 : Nat} {c : RsP} {Y : Loc → Prop} (hY : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmR (4 * r), Y l) (hr : r < 8) (hq : q < 1024) (hpb : c.pb = 1) (hnl : c.nl = 0) :
    Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y l) (G5 true) [] (((rsS (tb h hρ r q) F m c 1 p rm c1 c2).next []).next []) := by
  refine Meek.round h (t := tb h hρ r q) (fun M0 Inp => ?_) (mem0 k d) (Given k)
  have e : ∃ K, rsA (tb h hρ r q) c 1 p rm c1 c2 (T14731 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) c.nl = .act (.bar 7871) K := ⟨_, rfl⟩
  have hx := T14731_next (t := tb h hρ r q) (c := c) F m 1 p rm c1 c2
  obtain ⟨K, e⟩ := e
  rw [e] at hx ⊢
  refine ⟨rfl, [7903], rfl, ?_⟩
  change K [] = _ at hx
  rw [hx, hpb]
  refine Stay.mild h rfl fun a _ => ?_
  rw [br_zero (by decide +kernel : (AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [1, 1], AluOp.selp.apply [2, 3, 1]] = 0)]
  unfold rsX
  rw [br_zero hnl]
  refine Stay.br' (fun hc => ?_) fun _ => ⟨rfl, rfl, _, rfl⟩
  have e2 : v2 k (tb h hρ r q) = q := th_val h hq
  rw [v2089, e2, a_gtu, ind_eq] at hc; rw [e2]
  exact Stay.put h hρ hr (by omega) (fun h1 h2 h3 => shLoc_R h1 h2 h3) (by omega) rfl rfl (hY q (by omega)) ⟨rfl, rfl, _, rfl⟩

omit h hρ in
set_option maxRecDepth 100000 in
theorem mf14770 {t : Thread k} {Y : Loc → Prop} {f : Bool} (h : Leaf5 d t Y f) (F a0 a1 a2 a3 a4 a5 a6 : Nat) : Meek d t Y f (((T14770 (t := t) F a0 a1 a2 a3 a4 a5 a6).next []).next []) := by
  unfold T14770 Tree.next Tree.next; dsimp only; meek "Meek" "mf" h h.set
/-- From there to the counts sent round, by the lists or without. -/
theorem list2_stay {F : Nat} {f : Bool} (hr : r < 8) (hq : q < 1024) (a0 a1 a2 a3 a4 a5 a6 : Nat) :
    Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G5 f) [] (((T14770 (t := tb h hρ r q) F a0 a1 a2 a3 a4 a5 a6).next []).next []) :=
  mf14770 (leaf5 h hρ (f := f) hr hq fun _ hl => hl) F a0 a1 a2 a3 a4 a5 a6 (mem0 k d) (Given k)
/-- From the counts sent round to the end. -/
theorem list3_stay {F : Nat} {f : Bool} (a0 a1 a2 a3 a4 : Nat) :
    Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G5 f) [] (((T14935 (t := tb h hρ r q) F a0 a1 a2 a3 a4).next []).next []) :=
  lo14935 h F _ _ _ _ _ (fun l hl => by rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at hl; exact hl) (Whole.next2 ⟨rfl, rfl⟩ (wh14935 h F _ _ _ _ _)) (mem0 k d) (Given k)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.list1_stay
#print axioms Lachesis.TopK.list2_stay
#print axioms Lachesis.TopK.list3_stay
