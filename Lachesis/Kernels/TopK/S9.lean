import Kernels.TopK.S8
import Kernels.TopK.N9

/-! # The steps after the third store where they may, and meet at known lines -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable {t : Thread k} {Y : Loc → Prop} {f : Bool}
/-- Past a bar that does not lead straight to an arrival. -/
theorem Meek.next {s : Nat} {T : Tree} (hT : ∃ K, T = .act (.bar s) K) (hs : G5 f s = some []) (h : Meek d t Y f (T.next [])) : Meek d t Y f T := by
  obtain ⟨K, rfl⟩ := hT; exact fun M0 Inp => ⟨rfl, [], hs, h M0 Inp⟩
theorem Meek.sc' {s δ l v x : Nat} {K : Nat → Tree} (hs : ∀ f, G5 f s = none) (h : ∀ x, Meek d t Y f (K x)) : Meek d t Y f (sc s δ l v x K) := Meek.coll' hs fun _ => h _
theorem Meek.pfT (h : Setup k d) {s1 s2 s3 s4 s5 ln v1 v2 v3 v4 v5 v6 ad ad' : Nat} {Nx : Nat → Nat → Nat → Tree} (h1 : ∀ f, G5 f s1 = none) (h2 : ∀ f, G5 f s2 = none) (h3 : ∀ f, G5 f s3 = none) (h4 : ∀ f, G5 f s4 = none) (h5 : ∀ f, G5 f s5 = none)
    (hN : ∀ a b x, Meek d t Y f (Nx a b x)) : Meek d t Y f (pfT s1 s2 s3 s4 s5 ln v1 v2 v3 v4 v5 v6 ad ad' Nx) :=
  Meek.act' h rfl fun _ => Meek.sc' h1 fun _ => Meek.sc' h2 fun _ => Meek.sc' h3 fun _ => Meek.sc' h4 fun _ => Meek.sc' h5 fun _ => Meek.br' (Meek.act' h rfl fun _ => hN _ _ _) (hN _ _ _)
theorem Meek.w0T (h : Setup k d) {s1 s2 s3 s4 s5 ln v1 v2 v3 v4 v5 v6 ad : Nat} {Nx : Tree} (h1 : ∀ f, G5 f s1 = none) (h2 : ∀ f, G5 f s2 = none) (h3 : ∀ f, G5 f s3 = none) (h4 : ∀ f, G5 f s4 = none) (h5 : ∀ f, G5 f s5 = none)
    (hN : Meek d t Y f Nx) : Meek d t Y f (w0T s1 s2 s3 s4 s5 ln v1 v2 v3 v4 v5 v6 ad Nx) :=
  Meek.br' (Meek.act' h rfl fun _ => Meek.sc' h1 fun _ => Meek.sc' h2 fun _ => Meek.sc' h3 fun _ => Meek.sc' h4 fun _ => Meek.sc' h5 fun _ => Meek.act' h rfl fun _ => hN) hN
theorem Meek.fnT (h : Setup k d) {z rm h0 h1 x i1 i0 T y : Nat} {Nx : Tree} (hN : Meek d t Y f Nx) : Meek d t Y f (fnT z rm h0 h1 x i1 i0 T y Nx) :=
  Meek.br' (Meek.act' h rfl fun _ => hN) (Meek.br' (Meek.act' h rfl fun _ => hN) hN)
theorem Meek.mgT (h : Setup k d) {z v ad rm h0 h1 x i1 i0 : Nat} {Nx : Tree} (hN : Meek d t Y f Nx) : Meek d t Y f (mgT z v ad rm h0 h1 x i1 i0 Nx) :=
  Meek.act' h rfl fun _ => Meek.br' (Meek.act' h rfl fun _ => Meek.fnT h hN) (Meek.fnT h hN)

set_option maxRecDepth 100000 in
/-- **A round after its sum**, up to the round's last bar. -/
theorem Meek.round (h : Setup k d) {F m i p rm c1 c2 : Nat} {c : RsP} (hN : Meek d t Y f (rsA t c i p rm c1 c2 (T14731 (t := t) F (T12956 (t := t) F m)) c.nl)) : Meek d t Y f (((rsS t F m c i p rm c1 c2).next []).next []) := by
  rw [rsS_next]
  refine Meek.pfT h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun a0 a1 x => Meek.next ⟨_, rfl⟩ rfl ?_
  rw [T14681_next]
  refine Meek.w0T h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Meek.next ⟨_, rfl⟩ rfl ?_)
  rw [T14709_next]
  exact Meek.mgT h hN

set_option maxRecDepth 100000 in
theorem Meek.probe (h : Setup k d) {F L s n b0 rm g bz : Nat} : Meek d t Y f (((T11446 (t := t) F L s n b0 rm g bz).next []).next []) := by
  rw [T11446_next]
  exact Meek.pfT h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun a0 a1 x => me11479 h F _ _ _ _ _ _ _ _ _ _

/-- A tree that is told nothing before it goes on. -/
theorem Whole.next2 {e : Env Reg Loc} {R : Loc → Prop} {s s' : Nat} {K K' : List Nat → Tree} {T : Tree} (hT : T = .act (.arr s) K ∧ K [] = .act (.await s') K') (hw : Whole e R T) : Whole e R ((T.next []).next []) := by
  obtain ⟨rfl, e1⟩ := hT
  have h1 : Whole e R (K []) := hw.2.2 [] rfl
  change Whole e R ((K []).next [])
  rw [e1] at h1 ⊢; exact h1.2.2 [] rfl
set_option maxRecDepth 100000 in
theorem lo15759 (h : Setup k d) (F a0 a1 a2 a3 : Nat) : Loud d t Y f (((T15759 (t := t) F a0 a1 a2 a3).next []).next []) := by
  unfold T15759 Tree.next Tree.next; dsimp only; meek "Loud" "lo" h h
set_option maxRecDepth 100000 in
theorem lo12662 (h : Setup k d) (F a0 a1 a2 a3 : Nat) : Loud d t Y f (((T12662 (t := t) F a0 a1 a2 a3).next []).next []) := by
  unfold T12662 Tree.next Tree.next; dsimp only; meek "Loud" "lo" h h
set_option maxRecDepth 100000 in
theorem lo14935 (h : Setup k d) (F a0 a1 a2 a3 a4 : Nat) : Loud d t Y f (((T14935 (t := t) F a0 a1 a2 a3 a4).next []).next []) := by
  unfold T14935 Tree.next Tree.next; dsimp only; meek "Loud" "lo" h h
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ
set_option maxRecDepth 100000 in
/-- **Every step after the third but the listed way's.** -/
theorem wide6 {F : Nat} : Wide6 k d h hρ F (fun _ => G5 false) fun _ => G5 false where
  probe := fun r _ q _ _ _ _ _ _ _ _ => Meek.probe h (t := tb h hρ r q) (mem0 k d) (Given k)
  round := fun r hr q hq m c i p rm c1 c2 hnl => by
    refine Meek.round h (t := tb h hρ r q) (Meek.next ⟨_, rfl⟩ rfl ?_) (mem0 k d) (Given k)
    rw [T14731_next]
    refine Meek.act' h rfl fun _ => Meek.br' ?_ ?_
    · unfold rsX; rw [br_pos hnl]; exact mf15295 (leaf5 h hρ (f := false) hr hq fun _ hl => hl) F _ _ _ _ _
    · unfold rsA; apply me12956 h
  single := fun r hr q hq s n b0 bz pp rd lo rm g ab lg bs => by
    unfold T12156 Tree.next Tree.next; dsimp only
    refine (Meek.act' h rfl fun _ => Meek.act' h rfl fun _ => Meek.act' h rfl fun _ => Meek.act' h rfl fun _ => ?_ : Meek d (tb h hρ r q) (Y6 k d h hρ r) false _) (mem0 k d) (Given k)
    have g (pv : Nat) := mf12184 (leaf5 h hρ (f := false) hr hq fun _ hl => hl) F s n pv ab g
    exact Meek.br' (Meek.br' (Meek.act' h rfl fun _ => Meek.act' h rfl fun _ => g _) (g _)) (me12855 h F _ _ _ _ _ _ _ _ _ _ _)
  last := fun r _ q _ s rm na ne => lo15759 h F _ _ _ _ (fun l hl => by rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at hl; exact hl) (Whole.next2 ⟨rfl, rfl⟩ (wh15759 h F _ _ _ _)) (mem0 k d) (Given k)
  last1 := fun r _ q _ s rm na ne => lo12662 h F _ _ _ _ (fun l hl => by rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at hl; exact hl) (Whole.next2 ⟨rfl, rfl⟩ (wh12662 h F _ _ _ _)) (mem0 k d) (Given k)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.wide6
