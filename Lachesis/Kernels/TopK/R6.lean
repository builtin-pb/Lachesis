import Kernels.TopK.R5

/-! # A phase over a block's back list: two counters give tickets, and a ticket may name a place of the output -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

omit [Behind] in
/-- **One phase**, what it owns being shown of the tickets that it gives. -/
theorem Cta.phaseL {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rd O D : Loc → Prop} {first : Bool} {B n b : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {R : Nat → Loc → Prop} {A : Loc → Prop} (P : Nat → List Eff → Tree → Prop)
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, O l → first = true → b ≤ 1 → ¬D l) (hA : ∀ l, A l → rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ∀ t < 1024, ¬R t l)
    (free : ∀ t < 1024, Free (e t) M0 Inp (R t) A [] (0 + 1024 * 0) 0 (Ts t))
    (run : ∀ w < 32, Ww e M (fun t l => rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts)
    (own : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ x ∈ es t, Wordy x ∧ ∀ l ∈ x.locs, O l) ∧ (∀ t < 1024, ∀ t' < 1024, ∀ x ∈ es t, ∀ y ∈ es t', Agree x y))
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ l, O l → (M' l).plain) → (∀ l, ¬Wrote es l → M' l = M l) → (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → M'.Has fp v) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta e M0 Inp rd O D first B Fin n (b + 1) M' Ts'') :
    Cta e M0 Inp rd O D first B Fin (n + 1) b M Ts := by
  refine .inr ⟨R, A, [], 0, 0, fun w es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q)), ?_⟩
  constructor
  · exact .inl rfl
  · exact fun l hl => hA l (by simpa using hl)
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, free⟩
  · exact ⟨_, _, fun _ _ => .id, .inl fun _ _ => trivial, run⟩
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨hw, ag⟩ := own es fin Ts' hP hL
    refine ⟨⟨fun t ht t' ht' _ x hx y hy => ?_, fun t ht => ?_⟩, fun l ⟨t, ht, x, hx, hl⟩ => (hw t ht x hx).2 l hl, fun t ht fp v hx => ⟨fun l hl => hO l ((hw t ht _ hx).2 l hl), fun h1 h2 l hl => hD l ((hw t ht _ hx).2 l hl) h1 h2⟩, fun t ht _ _ _ hx => ((hw t ht _ hx).1).elim, fun t ht _ _ hx => ((hw t ht _ hx).1).elim, fun t ht _ _ hx => ((hw t ht _ hx).1).elim⟩
    · have := ag t ht t' ht' x hx y hy
      cases x <;> cases y <;> exact this
    · refine List.pairwise_of_forall_mem_list (r := Follow) fun x hx y hy => ?_
      have h := ag t ht t ht x hx y hy
      have h1 := (hw t ht _ hx).1; have h2 := (hw t ht _ hy).1
      cases x <;> cases y <;> first | exact h | trivial | exact h1.elim | exact h2.elim
  · intro es fin Ts' hP hL
    replace hP := OnWarp.all hP
    obtain ⟨hw, ag⟩ := own es fin Ts' hP hL
    obtain ⟨M', k1, k2, k3, k4⟩ := settle (M := M) fin (fun t ht x hx => (hw t ht x hx).1) (fun t ht t' ht' _ => ag t ht t' ht') fun t ht => List.pairwise_of_forall_mem_list fun x hx y hy => ag t ht t ht x hx y hy
    refine ⟨M', k1, next es fin Ts' M' hP hL (fun l hl => ?_) k2 k3 k4⟩
    by_cases hw' : Wrote es l
    · obtain ⟨t, ht, x, hx, hl'⟩ := hw'
      have := (hw t ht x hx).1
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl'
      cases x
      case put => rw [k3 t ht _ _ hx i l hi]; trivial
      case tick => rw [k4 t ht _ _ _ _ hx i l hi]; trivial
      all_goals exact this.elim
    · rw [k2 l hw']; exact hO l hl

/-! ## The log of a turn -/

/-- The store that a ticket is good for: of `v`, at its place, if it has one. -/
def puG (k : KLaunch) (ρ v : Nat) : Option Nat → List Eff
  | some g => [.put (outw k ρ g) v]
  | none => []
omit [Behind] in
theorem puG_mem {ρ v : Nat} {w : Option Nat} {e : Eff} (he : e ∈ puG k ρ v w) : ∃ g, w = some g ∧ e = .put (outw k ρ g) v := by
  cases w with
  | none => cases he
  | some g => exact ⟨g, rfl, List.mem_singleton.1 he⟩
/-- What the turn at place `p` of the list logs, its ticket `y`: `J p` is stored. -/
def gL (k : KLaunch) (ρ c : Nat) (C T : Nat → Prop) [DecidablePred C] [DecidablePred T] (wA wT : Nat → Option Nat) (J : Nat → Nat) (p y : Nat) : List Eff :=
  if C p then .tick (wd c 128) (.alu (.add 32)) 1 y :: puG k ρ (J p) (wA y) else if T p then .tick (wd c 256) (.alu (.add 32)) 1 y :: puG k ρ (J p) (wT y) else []

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat} {C T : Nat → Prop} [DecidablePred C] [DecidablePred T] {wA wT : Nat → Option Nat} {J : Nat → Nat}
include h hρ

omit h hρ in
theorem gL_mem {c p y : Nat} {e : Eff} (he : e ∈ gL k ρ c C T wA wT J p y) : (C p ∧ (e = .tick (wd c 128) (.alu (.add 32)) 1 y ∨ ∃ g, wA y = some g ∧ e = .put (outw k ρ g) (J p))) ∨ (T p ∧ (e = .tick (wd c 256) (.alu (.add 32)) 1 y ∨ ∃ g, wT y = some g ∧ e = .put (outw k ρ g) (J p))) := by
  unfold gL at he
  split at he
  · refine .inl ⟨‹_›, ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl rfl
    · exact .inr (puG_mem he)
  split at he
  · refine .inr ⟨‹_›, ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl rfl
    · exact .inr (puG_mem he)
  · cases he
omit h hρ [Behind] in
theorem ticks_puG {c o v : Nat} {w : Option Nat} : ticksAt (wd c o) (puG k ρ v w) = [] := by cases w <;> rfl
omit h hρ in
theorem ticks_gL {c : Nat} (hCT : ∀ p, C p → ¬T p) {y : Nat → Nat} : ∀ {l : List Nat}, ticksAt (wd c 128) (l.flatMap fun p => gL k ρ c C T wA wT J p (y p)) = (l.filter fun p => C p).map (fun p => (.alu (.add 32), 1, y p)) ∧
    ticksAt (wd c 256) (l.flatMap fun p => gL k ρ c C T wA wT J p (y p)) = (l.filter fun p => T p).map fun p => (.alu (.add 32), 1, y p)
  | [] => ⟨rfl, rfl⟩
  | p :: l => by
    obtain ⟨i1, i2⟩ := ticks_gL hCT (y := y) (l := l)
    rw [List.flatMap_cons, ticksAt_append, ticksAt_append, i1, i2]
    unfold gL
    by_cases h1 : C p
    · rw [ite_eq_left h1, List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_neg (by simpa using hCT p h1), ticksAt_one, ticksAt_one, ticks_puG, ticks_puG]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h1, List.filter_cons_of_neg (by simpa using h1)]
      by_cases h2 : T p
      · rw [ite_eq_left h2, List.filter_cons_of_pos (by simpa using h2), ticksAt_one, ticksAt_one, ticks_puG, ticks_puG]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h2, List.filter_cons_of_neg (by simpa using h2)]; exact ⟨rfl, rfl⟩

/-- **What the tickets of `C` left**: the numbers below `E` that `C` holds of, each with a ticket of its own, have their `J` at the ticket's place, if that is one. -/
def Drew (k : KLaunch) (ρ E : Nat) (C : Nat → Prop) [DecidablePred C] (w : Nat → Option Nat) (J : Nat → Nat) (M : Mem) : Prop :=
  ∃ f : Nat → Nat, (∀ y < num E C, f y < E ∧ C (f y) ∧ ∀ g, w y = some g → M.Has (outw k ρ g) (J (f y))) ∧ ∀ y < num E C, ∀ y' < num E C, f y = f y' → y = y'

set_option maxRecDepth 100000 in
/-- **The phase**: both counters end at how many there are, and each ticket below that is given once. -/
theorem Cta.tick2 {E B N b : Nat} {V : Nat → List Nat} {M : Mem} (hV : Cover E V) (hE : E < 2 ^ 32) (hCT : ∀ p, C p → ¬T p) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0)
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} {Ts Z : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ l, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → O l ∧ rdU l)
    (hwA : ∀ y < num E C, ∀ g, wA y = some g → g < 2048 ∧ (∀ l ∈ outw k ρ g, O l) ∧ (∀ y' < num E C, wA y' = some g → y = y') ∧ ∀ y' < num E T, wT y' ≠ some g)
    (hwT : ∀ y < num E T, ∀ g, wT y = some g → g < 2048 ∧ (∀ l ∈ outw k ρ g, O l) ∧ ∀ y' < num E T, wT y' = some g → y = y')
    (hZ : ∀ q < 1024, (Z q).halts) (free : ∀ q < 1024, Free (eb h hρ r q) (mem0 k d) (Given k) (Mine k ρ) (fun l => l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256) [] (0 + 1024 * 0) 0 (Ts q))
    (run : ∀ q < 1024, ∀ rd' : Nat → Loc → Prop, (∀ l, rdU l → l ∉ wd (blk h hρ r) 128 → l ∉ wd (blk h hρ r) 256 → ¬Mine k ρ l → rd' q l) → Lw (eb h hρ r) M rd' q (fun es T' => Vs (gL k ρ (blk h hρ r) C T wA wT J) (V q) es ∧ T' = Z q) B [] (Ts q))
    (next : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, l ∉ wd (blk h hρ r) 128 → l ∉ wd (blk h hρ r) 256 → ¬Mine k ρ l → M' l = M l) → (∀ l, (∀ y, wA y = none) → (∀ y, wT y = none) → l ∉ wd (blk h hρ r) 128 → l ∉ wd (blk h hρ r) 256 → M' l = M l) →
      Holds4 M' (blk h hρ r) 128 (num E C) → Holds4 M' (blk h hρ r) 256 (num E T) → (∀ q < 1024, Ts' q = Z q) →
      Drew k ρ E C wA J M' ∧ Drew k ρ E T wT J M' ∧ (∀ g < 2048, (∀ y < num E C, wA y ≠ some g) → (∀ y < num E T, wT y ≠ some g) → ∀ l ∈ outw k ρ g, M' l = M l) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 1) Fin N (b + 1) M' Ts'') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 1) Fin (N + 1) b M Ts := by
  let P (q : Nat) (es : List Eff) (T' : Tree) : Prop := (q < 1024 ∧ Vs (gL k ρ (blk h hρ r) C T wA wT J) (V q) es) ∧ T' = Z q
  have hnd (P : Nat → Prop) [DecidablePred P] (q : Nat) : ((fun q => if q < 1024 then (V q).filter fun p => P p else []) q).Nodup := by
    beta_reduce; split
    · exact (hV.nodup _ ‹_›).filter _
    · exact .nil
  have hC (P : Nat → Prop) [DecidablePred P] (q p : Nat) : (q, p) ∈ cV V E P ↔ q < 1024 ∧ p ∈ (fun q => if q < 1024 then (V q).filter fun p => P p else []) q := by
    rw [cV_mem hV]; beta_reduce
    refine and_congr_right fun hq => ?_
    rw [ite_eq_left hq]; simp
  have hc (P : Nat → Prop) [DecidablePred P] : (cV V E P).card < 2 ^ 32 := by rw [cV_card hV]; have := num_le E P; omega
  have tix (es : Nat → List Eff) (fin : Fp → Nat) (hes : ∀ q < 1024, Vs (gL k ρ (blk h hρ r) C T wA wT J) (V q) (es q)) (hf : Linear M es fin) : ∃ Y : Nat → Nat → Nat, (∀ q < 1024, es q = (V q).flatMap fun p => gL k ρ (blk h hρ r) C T wA wT J p (Y q p)) ∧
      ((∀ q < 1024, ∀ p ∈ V q, C p → Y q p < num E C) ∧ ∀ q < 1024, ∀ p ∈ V q, C p → ∀ q' < 1024, ∀ p' ∈ V q', C p' → Y q p = Y q' p' → p = p') ∧ (∀ q < 1024, ∀ p ∈ V q, T p → Y q p < num E T) ∧ ∀ q < 1024, ∀ p ∈ V q, T p → ∀ q' < 1024, ∀ p' ∈ V q', T p' → Y q p = Y q' p' → p = p' := by
    have : ∀ q, ∃ y : Nat → Nat, q < 1024 → es q = (V q).flatMap fun p => gL k ρ (blk h hρ r) C T wA wT J p (y p) := fun q => by
      by_cases hq : q < 1024
      · obtain ⟨y, _, e⟩ := hes q hq; exact ⟨y, fun _ => e⟩
      · exact ⟨fun _ => 0, fun h => absurd h hq⟩
    choose Y hY using this
    obtain ⟨a1, a2, -⟩ := tickets hf h1 _ Y (fun q => if q < 1024 then (V q).filter fun p => C p else []) (fun q hq => by rw [hY q hq, (ticks_gL hCT).1, ite_eq_left hq]) (hnd _) (hC _) (hc _)
    obtain ⟨b1, b2, -⟩ := tickets hf h2 _ Y (fun q => if q < 1024 then (V q).filter fun p => T p else []) (fun q hq => by rw [hY q hq, (ticks_gL hCT).2, ite_eq_left hq]) (hnd _) (hC _) (hc _)
    rw [cV_card hV] at a1 b1
    exact ⟨Y, hY, ⟨fun q hq p hp hx => a1 (q, p) ((cV_mem hV).2 ⟨hq, hp, hx⟩), fun q hq p hp hx q' hq' p' hp' hx' e => (Prod.mk.inj (a2 (q, p) ((cV_mem hV).2 ⟨hq, hp, hx⟩) (q', p') ((cV_mem hV).2 ⟨hq', hp', hx'⟩) e)).2⟩,
      fun q hq p hp hx => b1 (q, p) ((cV_mem hV).2 ⟨hq, hp, hx⟩), fun q hq p hp hx q' hq' p' hp' hx' e => (Prod.mk.inj (b2 (q, p) ((cV_mem hV).2 ⟨hq, hp, hx⟩) (q', p') ((cV_mem hV).2 ⟨hq', hp', hx'⟩) e)).2⟩
  have d1 : ∀ l ∈ wd (blk h hρ r) 128, l ∉ wd (blk h hρ r) 256 := wd_disj (by omega)
  have ow {g o : Nat} (hg : g < 2048) : Disj (outw k ρ g) (wd (blk h hρ r) o) := outw_wd h hρ hg
  refine Cta.phaseL (R := fun _ => Mine k ρ) (A := fun l => l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256) P hO (fun l _ => hD l) (fun l hl => ⟨(hOw l hl).2, hD l, fun _ _ => hl.elim (mine_off h hρ) (mine_off h hρ)⟩) free (fun w hw => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hpl hs hput htick => ?_
  · refine Ww.lanes (P := P) (n := B) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact hZ q hT.1.1
    have hq1 : 32 * w + q < 1024 := by omega
    exact Lw.imp (fun es T hT => ⟨⟨hq1, hT.1⟩, hT.2⟩) (run (32 * w + q) hq1 _ fun l g1 g2 g3 g4 => ⟨g1, hD l, fun hl => hl.elim g2 g3, by simp, fun _ _ _ => g4⟩)
  · obtain ⟨Y, hY, ⟨a1, a2⟩, b1, b2⟩ := tix es fin (fun q hq => (hP q hq).1.2) hf
    refine ⟨fun q hq x hx => ?_, fun q hq q' hq' x hx y hy => ?_⟩
    · rw [hY q hq] at hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      rcases gL_mem hx with ⟨hb, rfl | ⟨g, hg, rfl⟩⟩ | ⟨hb, rfl | ⟨g, hg, rfl⟩⟩
      · exact ⟨wd_nodup, fun l hl => (hOw l (.inl hl)).1⟩
      · obtain ⟨g1, g2, _⟩ := hwA _ (a1 q hq p hp hb) g hg; exact ⟨outw_nodup h hρ g1, g2⟩
      · exact ⟨wd_nodup, fun l hl => (hOw l (.inr hl)).1⟩
      · obtain ⟨g1, g2, _⟩ := hwT _ (b1 q hq p hp hb) g hg; exact ⟨outw_nodup h hρ g1, g2⟩
    · rw [hY q hq] at hx; rw [hY q' hq'] at hy
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨p', hp', hy⟩ := List.mem_flatMap.1 hy
      have two {g g' u v : Nat} (g1 : g < 2048) (g2 : g' < 2048) (e : g = g' → u = v) : Agree (.put (outw k ρ g) u) (.put (outw k ρ g') v) := by
        by_cases e1 : g = g'
        · exact .inr ⟨by rw [e1], e e1⟩
        · exact .inl (outw_disj h hρ g1 g2 e1)
      rcases gL_mem hx with ⟨hb, rfl | ⟨g, hg, rfl⟩⟩ | ⟨hb, rfl | ⟨g, hg, rfl⟩⟩ <;> rcases gL_mem hy with ⟨hb', rfl | ⟨g', hg', rfl⟩⟩ | ⟨hb', rfl | ⟨g', hg', rfl⟩⟩
      · exact .inl rfl
      · exact (ow (hwA _ (a1 q' hq' p' hp' hb') g' hg').1).symm'
      · exact .inr d1
      · exact (ow (hwT _ (b1 q' hq' p' hp' hb') g' hg').1).symm'
      · exact ow (hwA _ (a1 q hq p hp hb) g hg).1
      · obtain ⟨g1, _, g3, _⟩ := hwA _ (a1 q hq p hp hb) g hg
        exact two g1 (hwA _ (a1 q' hq' p' hp' hb') g' hg').1 fun e => by rw [a2 q hq p hp hb q' hq' p' hp' hb' (g3 _ (a1 q' hq' p' hp' hb') (e ▸ hg'))]
      · exact ow (hwA _ (a1 q hq p hp hb) g hg).1
      · obtain ⟨g1, _, _, g4⟩ := hwA _ (a1 q hq p hp hb) g hg
        exact two g1 (hwT _ (b1 q' hq' p' hp' hb') g' hg').1 fun e => absurd (e ▸ hg') (g4 _ (b1 q' hq' p' hp' hb'))
      · exact .inr (Disj.symm' d1)
      · exact (ow (hwA _ (a1 q' hq' p' hp' hb') g' hg').1).symm'
      · exact .inl rfl
      · exact (ow (hwT _ (b1 q' hq' p' hp' hb') g' hg').1).symm'
      · exact ow (hwT _ (b1 q hq p hp hb) g hg).1
      · obtain ⟨g1, _, _, g4⟩ := hwA _ (a1 q' hq' p' hp' hb') g' hg'
        exact two (hwT _ (b1 q hq p hp hb) g hg).1 g1 fun e => absurd (e ▸ hg) (g4 _ (b1 q hq p hp hb))
      · exact ow (hwT _ (b1 q hq p hp hb) g hg).1
      · obtain ⟨g1, _, g3⟩ := hwT _ (b1 q hq p hp hb) g hg
        exact two g1 (hwT _ (b1 q' hq' p' hp' hb') g' hg').1 fun e => by rw [b2 q hq p hp hb q' hq' p' hp' hb' (g3 _ (b1 q' hq' p' hp' hb') (e ▸ hg'))]
  · obtain ⟨Y, hY, ⟨a1, a2⟩, b1, b2⟩ := tix es fin (fun q hq => (hP q hq).1.2) hf
    have wr {l : Loc} (hl : Wrote es l) : l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 ∨ Mine k ρ l ∧ ((∃ y g, wA y = some g) ∨ ∃ y g, wT y = some g) := by
      obtain ⟨q, hq, x, hx, hl⟩ := hl
      rw [hY q hq] at hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      rcases gL_mem hx with ⟨hb, rfl | ⟨g, hg, rfl⟩⟩ | ⟨hb, rfl | ⟨g, hg, rfl⟩⟩
      · exact .inl hl
      · exact .inr (.inr ⟨outw_mine h hρ (hwA _ (a1 q hq p hp hb) g hg).1 l hl, .inl ⟨_, _, hg⟩⟩)
      · exact .inr (.inl hl)
      · exact .inr (.inr ⟨outw_mine h hρ (hwT _ (b1 q hq p hp hb) g hg).1 l hl, .inr ⟨_, _, hg⟩⟩)
    have sep {o : Nat} (ho : o = 128 ∨ o = 256) : ∀ q < 1024, ∀ x ∈ es q, (∃ op a v, x = .tick (wd (blk h hρ r) o) op a v) ∨ ∀ l ∈ wd (blk h hρ r) o, l ∉ x.locs := fun q hq x hx => by
      rw [hY q hq] at hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      rcases gL_mem hx with ⟨hb, rfl | ⟨g, hg, rfl⟩⟩ | ⟨hb, rfl | ⟨g, hg, rfl⟩⟩
      · rcases ho with rfl | rfl
        · exact .inl ⟨_, _, _, rfl⟩
        · exact .inr (Disj.symm' d1)
      · exact .inr (ow (hwA _ (a1 q hq p hp hb) g hg).1).symm'
      · rcases ho with rfl | rfl
        · exact .inr d1
        · exact .inl ⟨_, _, _, rfl⟩
      · exact .inr (ow (hwT _ (b1 q hq p hp hb) g hg).1).symm'
    have cnt {o : Nat} (P' : Nat → Prop) [DecidablePred P'] (hv : Holds4 M (blk h hρ r) o 0) (ho : o = 128 ∨ o = 256) (hk : ∀ q < 1024, ticksAt (wd (blk h hρ r) o) (es q) = ((V q).filter fun p => P' p).map fun p => (.alu (.add 32), 1, Y q p)) : Holds4 M' (blk h hρ r) o (num E P') := by
      have := settled_ones (M' := M') (n := fun q => ((V q).filter fun p => P' p).length) hf hv (fun q hq => by
        rw [hk q hq]; refine ⟨by simp, fun x hx => ?_⟩; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, rfl⟩) (by rw [hV.num]; have := num_le E P'; omega) (sep ho) hs htick
      rwa [hV.num, Nat.zero_add] at this
    refine next M' Ts' hpl (fun l g1 g2 g3 => hs l fun hw => (wr hw).elim g1 fun hw => hw.elim g2 fun hw => g3 hw.1) (fun l n1 n2 g1 g2 => hs l fun hw => (wr hw).elim g1 fun hw => hw.elim g2 fun hw => hw.2.elim (fun ⟨y, g, e⟩ => ?_) fun ⟨y, g, e⟩ => ?_) (cnt _ h1 (.inl rfl) fun q hq => by rw [hY q hq]; exact (ticks_gL hCT).1) (cnt _ h2 (.inr rfl) fun q hq => by rw [hY q hq]; exact (ticks_gL hCT).2) (fun q hq => (hP q hq).2) ⟨?_, ?_, fun g hg n1 n2 l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩
    rotate_left 2
    · obtain ⟨-, -, c1⟩ := tickets hf h1 _ Y (fun q => if q < 1024 then (V q).filter fun p => C p else []) (fun q hq => by rw [hY q hq, (ticks_gL hCT).1, ite_eq_left hq]) (hnd _) (hC _) (hc _)
      rw [cV_card hV] at c1
      choose! f hf1 hf2 using c1
      refine ⟨fun y => (f y).2, fun y hy => ?_, fun y hy y' hy' e => by rw [← hf2 y hy, ← hf2 y' hy', cV_inj hV (hf1 y hy) (hf1 y' hy') e]⟩
      obtain ⟨hq, hp1, hp2⟩ := (cV_mem hV).1 (hf1 y hy)
      refine ⟨hV.lt hq hp1, hp2, fun g hg => hput _ hq _ _ ?_⟩
      rw [hY _ hq]; exact List.mem_flatMap.2 ⟨_, hp1, by rw [gL, ite_eq_left hp2, hf2 y hy, hg]; exact .tail _ (.head _)⟩
    · obtain ⟨-, -, c1⟩ := tickets hf h2 _ Y (fun q => if q < 1024 then (V q).filter fun p => T p else []) (fun q hq => by rw [hY q hq, (ticks_gL hCT).2, ite_eq_left hq]) (hnd _) (hC _) (hc _)
      rw [cV_card hV] at c1
      choose! f hf1 hf2 using c1
      refine ⟨fun y => (f y).2, fun y hy => ?_, fun y hy y' hy' e => by rw [← hf2 y hy, ← hf2 y' hy', cV_inj hV (hf1 y hy) (hf1 y' hy') e]⟩
      obtain ⟨hq, hp1, hp2⟩ := (cV_mem hV).1 (hf1 y hy)
      refine ⟨hV.lt hq hp1, hp2, fun g hg => hput _ hq _ _ ?_⟩
      rw [hY _ hq]; exact List.mem_flatMap.2 ⟨_, hp1, by rw [gL, ite_eq_right fun h' => hCT _ h' hp2, ite_eq_left hp2, hf2 y hy, hg]; exact .tail _ (.head _)⟩
    · rw [hY q hq] at hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      have off {g' : Nat} (h1 : g' < 2048) (h2 : g ≠ g') (h3 : l ∈ outw k ρ g') : False := outw_disj h hρ hg h1 h2 l hl h3
      rcases gL_mem hx with ⟨hb, rfl | ⟨g', hg', rfl⟩⟩ | ⟨hb, rfl | ⟨g', hg', rfl⟩⟩
      · exact ow hg l hl hl'
      · exact off (hwA _ (a1 q hq p hp hb) g' hg').1 (fun e => n1 _ (a1 q hq p hp hb) (e ▸ hg')) hl'
      · exact ow hg l hl hl'
      · exact off (hwT _ (b1 q hq p hp hb) g' hg').1 (fun e => n2 _ (b1 q hq p hp hb) (e ▸ hg')) hl'
    · rw [n1] at e; cases e
    · rw [n2] at e; cases e
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.tick2
