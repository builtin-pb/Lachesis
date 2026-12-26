import Kernels.TopK.K8

/-! # SINGLE1: the least and the greatest key of the bin's scores, over a warp, over a block, over the cluster -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- `Cta.fixed` where the lanes meet on their way. -/
theorem Cta.fixedW {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rdU O D : Loc → Prop} {first : Bool} {B N b : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts Z : Nat → Tree} {lg : Nat → List Eff} (R : Nat → Loc → Prop)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hlg : ∀ q < 1024, ∀ x ∈ lg q, ∃ fp v, x = .put fp v ∧ fp.Nodup ∧ ∀ l ∈ fp, O l) (ag : ∀ q < 1024, ∀ q' < 1024, ∀ x ∈ lg q, ∀ y ∈ lg q', Agree x y)
    (free : ∀ q < 1024, Free (e q) M0 Inp (R q) (fun _ => False) [] (0 + 1024 * 0) 0 (Ts q))
    (run : ∀ w < 32, Ww e M (fun t l => rdU l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, es (32 * w + q) = lg (32 * w + q) ∧ Ts (32 * w + q) = Z (32 * w + q)) B (fun _ => []) Ts)
    (next : ∀ M', (∀ l, O l → (M' l).plain) → (∀ l, (∀ q < 1024, ∀ x ∈ lg q, l ∉ x.locs) → M' l = M l) → (∀ q < 1024, ∀ fp v, .put fp v ∈ lg q → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) → ∀ Ts', (∀ q < 1024, Ts' q = Z q) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta e M0 Inp rdU O D first B Fin N (b + 1) M' Ts'') :
    Cta e M0 Inp rdU O D first B Fin (N + 1) b M Ts := by
  refine Cta.phase (R := R) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Z q) hO (fun l _ => hD l) (fun _ h => h.elim) free run (fun q hq es T hP x hx => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl hs hO' hput htick => ?_
  · rw [hP.1] at hx; obtain ⟨fp, v, rfl, h1, h2⟩ := hlg q hq x hx; exact ⟨h1, h2⟩
  · have ag' {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy; exact ag q hq q' hq' x hx y hy
    exact ⟨fun q hq q' hq' _ x hx y hy => ag' hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag' hq hq hx hy⟩
  · exact next M' hpl (fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => hl q hq x (by rw [← (hP q hq).1]; exact hx) hl') (fun q hq fp v hx => hput q hq fp v (by rw [(hP q hq).1]; exact hx)) Ts' fun q hq => (hP q hq).2

/-! ## The least and the greatest over the lanes of a warp -/
theorem shfl32 {q δ s w : Nat} {arg : Nat → Nat} (hq : q < 32) (hδ : δ ∈ [16, 8, 4, 2, 1]) : shflF .bfly q δ 31 (offers s w arg) = some (arg (32 * w + (q ^^^ δ))) := by
  have h1 : ∀ q < 32, ∀ δ ∈ [16, 8, 4, 2, 1], (shflSrc .bfly q δ 31).1 % 32 = q ^^^ δ := by decide +kernel
  unfold shflF offers
  simp only [Option.map_some, h1 q hq δ hδ]
theorem xor32 : ∀ q < 32, ∀ δ ∈ [16, 8, 4, 2, 1], q ^^^ δ < 32 := by decide +kernel
/-- One exchange of both, over `δ` lanes. -/
def mmF (δ s : Nat) (lane x y : Nat) (K : Nat → Nat → Tree) : Tree := .act (.coll s (x % 2 ^ 32) (shflF .bfly lane δ 31)) fun a => .act (.coll (s + 2) (y % 2 ^ 32) (shflF .bfly lane δ 31)) fun b => K ((AluOp.min 32 false).apply [x, a.getD 0 0]) ((AluOp.max 32 false).apply [y, b.getD 0 0])
theorem maxU {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (AluOp.max 32 false).apply [x, y] = max x y := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
  split <;> omega
/-- What each lane holds after the exchange. -/
def stp (f : Nat → Nat → Nat) (δ : Nat) (x : Nat → Nat) (q : Nat) : Nat := f (x q) (x (q ^^^ δ))
theorem Ww.mm {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {w n s δ : Nat} {Q : (Nat → List Eff) → (Nat → Tree) → Prop} {es : Nat → List Eff} {Ts : Nat → Tree} {x y : Nat → Nat} {K : Nat → Nat → Nat → Tree}
    (hδ : δ ∈ [16, 8, 4, 2, 1]) (hT : ∀ q < 32, Ts (32 * w + q) = mmF δ s q (x q) (y q) (K q)) (hx : ∀ q < 32, x q < 2 ^ 32) (hy : ∀ q < 32, y q < 2 ^ 32)
    (h : ∀ Ts', (∀ q < 32, Ts' (32 * w + q) = K q (stp min δ x q) (stp max δ y q)) → Ww e M rd w Q n es Ts') : Ww e M rd w Q (n + 2) es Ts := by
  refine .coll (s := s) (arg := fun t => x (t - 32 * w) % 2 ^ 32) (f := fun q => shflF .bfly q δ 31) (K := fun t a => .act (.coll (s + 2) (y (t - 32 * w) % 2 ^ 32) (shflF .bfly (t - 32 * w) δ 31)) fun b => K (t - 32 * w) ((AluOp.min 32 false).apply [x (t - 32 * w), a.getD 0 0]) ((AluOp.max 32 false).apply [y (t - 32 * w), b.getD 0 0])) (x := fun t => x ((t - 32 * w) ^^^ δ) % 2 ^ 32)
    (fun q hq => by rw [hT q hq]; simp only [mmF, Nat.add_sub_cancel_left]) (fun q hq => ?_) fun T1 h1 => ?_
  · rw [shfl32 hq hδ]; simp only [Nat.add_sub_cancel_left]
  refine .coll (s := s + 2) (arg := fun t => y (t - 32 * w) % 2 ^ 32) (f := fun q => shflF .bfly q δ 31) (K := fun t b => K (t - 32 * w) (stp min δ x (t - 32 * w)) ((AluOp.max 32 false).apply [y (t - 32 * w), b.getD 0 0])) (x := fun t => y ((t - 32 * w) ^^^ δ) % 2 ^ 32)
    (fun q hq => ?_) (fun q hq => ?_) fun T2 h2 => h T2 fun q hq => ?_
  · have := hx q hq; have := hx _ (xor32 q hq δ hδ)
    rw [h1 q hq]; simp only [Nat.add_sub_cancel_left, List.getD_cons_zero, stp]
    rw [Nat.mod_eq_of_lt (show x (q ^^^ δ) < 2 ^ 32 by omega), minU (by omega) (by omega)]
  · rw [shfl32 hq hδ]; simp only [Nat.add_sub_cancel_left]
  · have := hy q hq; have := hy _ (xor32 q hq δ hδ)
    rw [h2 q hq]; simp only [Nat.add_sub_cancel_left, List.getD_cons_zero]
    rw [Nat.mod_eq_of_lt (show y (q ^^^ δ) < 2 ^ 32 by omega), maxU (by omega) (by omega)]; rfl

/-- After all five. -/
def al5 (f : Nat → Nat → Nat) (x : Nat → Nat) : Nat → Nat := stp f 1 (stp f 2 (stp f 4 (stp f 8 (stp f 16 x))))
theorem span32 : ∀ e < 32, ∃ a ∈ [0, 16], ∃ b ∈ [0, 8], ∃ c ∈ [0, 4], ∃ d ∈ [0, 2], ∃ f ∈ [0, 1], e = a ^^^ (b ^^^ (c ^^^ (d ^^^ f))) := by decide +kernel
/-- A relation that both arguments of `f` have to its value holds from every lane to every lane's. -/
theorem al5_all {f : Nat → Nat → Nat} {x : Nat → Nat} {R : Nat → Nat → Prop} (hR : ∀ a, R a a) (hT : ∀ a b c, R a b → R b c → R a c) (hf : ∀ a b, R (f a b) a ∧ R (f a b) b) {q q' : Nat} (hq : q < 32) (hq' : q' < 32) : R (al5 f x q) (x q') := by
  have one (δ : Nat) (y : Nat → Nat) (q e : Nat) (he : e ∈ [0, δ]) : R (stp f δ y q) (y (q ^^^ e)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [Nat.xor_zero]; exact (hf _ _).1
    · exact (hf _ _).2
  have hx : q ^^^ q' < 32 := Nat.xor_lt_two_pow (n := 5) hq hq'
  obtain ⟨a, ha, b, hb, c, hc, d, hd, g, hg, e⟩ := span32 _ hx
  have := hT _ _ _ (one 1 _ q g hg) (hT _ _ _ (one 2 _ (q ^^^ g) d hd) (hT _ _ _ (one 4 _ (q ^^^ g ^^^ d) c hc) (hT _ _ _ (one 8 _ (q ^^^ g ^^^ d ^^^ c) b hb) (one 16 x (q ^^^ g ^^^ d ^^^ c ^^^ b) a ha))))
  have e2 : q ^^^ g ^^^ d ^^^ c ^^^ b ^^^ a = q' := by
    have : q ^^^ (q ^^^ q') = q' := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [e] at this
    rw [← this]
    simp only [Nat.xor_assoc]
    congr 1
    simp only [Nat.xor_comm, Nat.xor_left_comm]
  rwa [e2] at this
theorem al5_ex {f : Nat → Nat → Nat} {x : Nat → Nat} (hf : ∀ a b, f a b = a ∨ f a b = b) {q : Nat} (hq : q < 32) : ∃ q' < 32, al5 f x q = x q' := by
  have one (δ : Nat) (hδ : δ ∈ [16, 8, 4, 2, 1]) (y : Nat → Nat) (q : Nat) (hq : q < 32) : ∃ q' < 32, stp f δ y q = y q' := by
    rcases hf (y q) (y (q ^^^ δ)) with h | h
    · exact ⟨q, hq, h⟩
    · exact ⟨_, xor32 q hq δ hδ, h⟩
  obtain ⟨q1, h1, e1⟩ := one 1 (by simp) (stp f 2 (stp f 4 (stp f 8 (stp f 16 x)))) q hq
  obtain ⟨q2, h2, e2⟩ := one 2 (by simp) (stp f 4 (stp f 8 (stp f 16 x))) q1 h1
  obtain ⟨q3, h3, e3⟩ := one 4 (by simp) (stp f 8 (stp f 16 x)) q2 h2
  obtain ⟨q4, h4, e4⟩ := one 8 (by simp) (stp f 16 x) q3 h3
  obtain ⟨q5, h5, e5⟩ := one 16 (by simp) x q4 h4
  exact ⟨q5, h5, by unfold al5; rw [e1, e2, e3, e4, e5]⟩
theorem stp_lt {f : Nat → Nat → Nat} (hf : ∀ a b, f a b = a ∨ f a b = b) {δ : Nat} (hδ : δ ∈ [16, 8, 4, 2, 1]) {x : Nat → Nat} (hx : ∀ q < 32, x q < 2 ^ 32) : ∀ q < 32, stp f δ x q < 2 ^ 32 := fun q hq => by
  rcases hf (x q) (x (q ^^^ δ)) with h | h
  · unfold stp; rw [h]; exact hx q hq
  · unfold stp; rw [h]; exact hx _ (xor32 q hq δ hδ)
theorem min_or (a b : Nat) : min a b = a ∨ min a b = b := by omega
theorem max_or (a b : Nat) : max a b = a ∨ max a b = b := by omega

/-- All five exchanges. -/
def mm5 (s lane x y : Nat) (K : Nat → Nat → Tree) : Tree := mmF 16 s lane x y fun x y => mmF 8 (s + 4) lane x y fun x y => mmF 4 (s + 8) lane x y fun x y => mmF 2 (s + 12) lane x y fun x y => mmF 1 (s + 16) lane x y K
theorem Ww.mm5 {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {w n s : Nat} {Q : (Nat → List Eff) → (Nat → Tree) → Prop} {es : Nat → List Eff} {Ts : Nat → Tree} {x y : Nat → Nat} {K : Nat → Nat → Nat → Tree}
    (hT : ∀ q < 32, Ts (32 * w + q) = TopK.mm5 s q (x q) (y q) (K q)) (hx : ∀ q < 32, x q < 2 ^ 32) (hy : ∀ q < 32, y q < 2 ^ 32)
    (h : ∀ Ts', (∀ q < 32, Ts' (32 * w + q) = K q (al5 min x q) (al5 max y q)) → Ww e M rd w Q n es Ts') : Ww e M rd w Q (n + 10) es Ts := by
  have x1 := stp_lt min_or (δ := 16) (by simp) hx; have y1 := stp_lt max_or (δ := 16) (by simp) hy
  have x2 := stp_lt min_or (δ := 8) (by simp) x1; have y2 := stp_lt max_or (δ := 8) (by simp) y1
  have x3 := stp_lt min_or (δ := 4) (by simp) x2; have y3 := stp_lt max_or (δ := 4) (by simp) y2
  have x4 := stp_lt min_or (δ := 2) (by simp) x3; have y4 := stp_lt max_or (δ := 2) (by simp) y3
  exact Ww.mm (n := n + 8) (δ := 16) (by simp) hT hx hy fun T1 h1 => Ww.mm (n := n + 6) (δ := 8) (by simp) h1 x1 y1 fun T2 h2 => Ww.mm (n := n + 4) (δ := 4) (by simp) h2 x2 y2 fun T3 h3 =>
    Ww.mm (n := n + 2) (δ := 2) (by simp) h3 x3 y3 fun T4 h4 => Ww.mm (n := n) (δ := 1) (by simp) h4 x4 y4 h
theorem Free.mm5 {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {xx : Fp} {B r0 s lane x y : Nat} {K : Nat → Nat → Tree} (hK : ∀ x y, Free e M1 I1 R A xx B r0 (K x y)) : Free e M1 I1 R A xx B r0 (TopK.mm5 s lane x y K) := by
  have one {δ s x y : Nat} {K : Nat → Nat → Tree} (hK : ∀ x y, Free e M1 I1 R A xx B r0 (K x y)) : Free e M1 I1 R A xx B r0 (mmF δ s lane x y K) := .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => hK _ _⟩)⟩)
  exact one fun _ _ => one fun _ _ => one fun _ _ => one fun _ _ => one hK
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Ww.mm5
#print axioms Lachesis.TopK.al5_all
#print axioms Lachesis.TopK.al5_ex
