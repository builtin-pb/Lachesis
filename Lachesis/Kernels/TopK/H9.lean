import Kernels.TopK.H7

/-! # The last loops over the staged scores: who is above the pivot, and who is at it, by tickets -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

-- the key's arithmetic is nowhere to be looked through
attribute [local irreducible] k16

/-- The threads' visits that `P` picks out, by thread and place. -/
def cV (V : Nat → List Nat) (n : Nat) (P : Nat → Prop) [DecidablePred P] : Finset (Nat × Nat) := (Finset.range 1024 ×ˢ Finset.range n).filter fun a => a.2 ∈ V a.1 ∧ P a.2
omit [Behind] in
theorem cV_mem {V : Nat → List Nat} {n : Nat} (hV : Cover n V) {P : Nat → Prop} [DecidablePred P] {q p : Nat} : (q, p) ∈ cV V n P ↔ q < 1024 ∧ p ∈ V q ∧ P p := by
  unfold cV
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hV.lt h1 h2.1⟩, h2⟩⟩
/-- **A list in shared memory**: from place `o` on `m` numbers below `n` of which `C` holds, no two alike. -/
def Listed (M : Mem) (c o m n : Nat) (C : Nat → Prop) : Prop := ∃ f : Nat → Nat, (∀ y < m, f y < n ∧ C (f y) ∧ Holds4 M c (o + 4 * y) (f y)) ∧ ∀ y < m, ∀ y' < m, f y = f y' → y = y'
omit [Behind] in
theorem Listed.keep {M M' : Mem} {c o m n : Nat} {C : Nat → Prop} (h : Listed M c o m n C) (hk : ∀ y < m, ∀ v, Holds4 M c (o + 4 * y) v → Holds4 M' c (o + 4 * y) v) : Listed M' c o m n C :=
  let ⟨f, h1, h2⟩ := h; ⟨f, fun y hy => ⟨(h1 y hy).1, (h1 y hy).2.1, hk y hy _ (h1 y hy).2.2⟩, h2⟩

omit [Behind] in
theorem flat_disj {V : Nat → List Nat} {N : Nat} (h : ((List.range N).flatMap V).Nodup) {a b x : Nat} (ha : a < N) (hb : b < N) (h1 : x ∈ V a) (h2 : x ∈ V b) : a = b := by
  have hd := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  have key {a b : Nat} (ha : a < N) (hb : b < N) (hab : a < b) (h1 : x ∈ V a) (h2 : x ∈ V b) : False := by
    have := hd a b (by simpa using ha) (by simpa using hb) hab
    simp only [List.getElem_range, Function.onFun] at this; exact this h1 h2
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact (key ha hb h h1 h2).elim
  · exact h
  · exact (key hb ha h h2 h1).elim
set_option maxRecDepth 10000 in
/-- Each place is one thread's. -/
theorem cV_inj {V : Nat → List Nat} {n : Nat} (hV : Cover n V) {P : Nat → Prop} [DecidablePred P] : ∀ {a b : Nat × Nat}, a ∈ cV V n P → b ∈ cV V n P → a.2 = b.2 → a = b
  | (q, p), (q', p'), ha, hb, e => by
    obtain rfl : p = p' := e
    exact congrArg (·, p) (flat_disj (hV.perm.nodup_iff.2 List.nodup_range) ((cV_mem hV).1 ha).1 ((cV_mem hV).1 hb).1 ((cV_mem hV).1 ha).2.1 ((cV_mem hV).1 hb).2.1)
theorem cV_card {V : Nat → List Nat} {n : Nat} (hV : Cover n V) (P : Nat → Prop) [DecidablePred P] : (cV V n P).card = num n P := by
  rw [← hV.num P]
  let ℓ := (List.range 1024).flatMap fun q => ((V q).filter fun p => P p).map fun p => (q, p)
  have hℓ : ℓ.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun q hq => ((hV.nodup q (List.mem_range.1 hq)).filter _).map fun a b h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp fun {a b} hab p h1 h2 => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, h3⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj h3).1.symm
  have e : cV V n P = ℓ.toFinset := by
    ext ⟨q, p⟩
    rw [cV_mem hV, List.mem_toFinset]
    simp only [ℓ, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨q, h1, p, ⟨h2, h3⟩, rfl, rfl⟩, fun ⟨_, h1, _, h2, e1, e2⟩ => by subst e1 e2; exact ⟨h1, h2⟩⟩
  rw [e, List.toFinset_card_of_nodup hℓ, List.length_flatMap]
  simp

/-- A visit's log: above the pivot (`C`) a ticket of the first counter, and the place stored by it; at the pivot (`T`) one of the second, stored where there is room. -/
def g2 (c N rm : Nat) (C T : Nat → Prop) [DecidablePred C] [DecidablePred T] (p y : Nat) : List Eff :=
  if C p then [.tick (wd c 128) (.alu (.add 32)) 1 y, .put (wd c (148096 + 4 * ff N y)) p] else if T p then .tick (wd c 256) (.alu (.add 32)) 1 y :: (if y < rm then [.put (wd c (528 + 4 * y)) p] else []) else []

section
variable {c N rm : Nat} {C T : Nat → Prop} [DecidablePred C] [DecidablePred T]
omit [Behind] in
theorem g2_mem {p y : Nat} {e : Eff} (he : e ∈ g2 c N rm C T p y) : (C p ∧ (e = .tick (wd c 128) (.alu (.add 32)) 1 y ∨ e = .put (wd c (148096 + 4 * ff N y)) p)) ∨ (¬C p ∧ T p ∧ (e = .tick (wd c 256) (.alu (.add 32)) 1 y ∨ y < rm ∧ e = .put (wd c (528 + 4 * y)) p)) := by
  unfold g2 at he
  split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact .inl ⟨‹_›, he⟩
  split at he
  · refine .inr ⟨‹_›, ‹_›, ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl rfl
    split at he
    · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  · cases he
omit [Behind] in
theorem ticks_g2 (hCT : ∀ p, C p → ¬T p) {y : Nat → Nat} : ∀ {l : List Nat}, ticksAt (wd c 128) (l.flatMap fun p => g2 c N rm C T p (y p)) = (l.filter fun p => C p).map (fun p => (.alu (.add 32), 1, y p)) ∧
    ticksAt (wd c 256) (l.flatMap fun p => g2 c N rm C T p (y p)) = (l.filter fun p => T p).map fun p => (.alu (.add 32), 1, y p)
  | [] => ⟨rfl, rfl⟩
  | p :: l => by
    classical
    obtain ⟨i1, i2⟩ := ticks_g2 hCT (y := y) (l := l)
    have e (o : Nat) : ticksAt (wd c o) ((p :: l).flatMap fun p => g2 c N rm C T p (y p)) = ticksAt (wd c o) (g2 c N rm C T p (y p)) ++ ticksAt (wd c o) (l.flatMap fun p => g2 c N rm C T p (y p)) := by
      rw [List.flatMap_cons]; unfold ticksAt; exact List.filterMap_append
    have n1 : wd c 256 ≠ wd c 128 := fun h => by have := wd_inj h; omega
    have n2 : wd c 128 ≠ wd c 256 := fun h => by have := wd_inj h; omega
    rw [e, e, i1, i2]
    by_cases h1 : C p
    · have h2 := hCT p h1
      rw [List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_neg (by simpa using h2), g2, ite_eq_left h1]
      constructor <;> simp [ticksAt, n2]
    · rw [List.filter_cons_of_neg (by simpa using h1), g2, ite_eq_right h1]
      by_cases h2 : T p
      · rw [List.filter_cons_of_pos (by simpa using h2), ite_eq_left h2]
        split <;> constructor <;> simp [ticksAt, n1]
      · rw [List.filter_cons_of_neg (by simpa using h2), ite_eq_right h2]; exact ⟨rfl, rfl⟩
end

/-- The turn: `z` the block's shared memory, `pv` the pivot, `p` the place that is stored; `f` what a ticket is taken for. -/
def t2 (f : List Nat → Nat) (z pv rm p u : Nat) (K : Tree) : Tree :=
  br (ind (k16 u ≤ pv)) (.act (.atom (.alu (.add 32)) (z + 128) 1) fun a => .act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [z, (AluOp.shl 32).apply [f a, 2]]) 148096) [p]) fun _ => K)
    (br (ind (¬k16 u = pv)) (.act (.atom (.alu (.add 32)) (z + 256) 1) fun a => br ((AluOp.setp Cmp.ge 32 false).apply [a.getD 0 0, rm]) (.act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [z, (AluOp.shl 32).apply [a.getD 0 0, 2]]) 528) [p]) fun _ => K) K) K)
omit [Behind] in
theorem cap_vT {e : Env Reg Loc} {x : Fp} {N q m : Nat} {E E' : Nat → Nat → Tree → Tree} {a : Nat → Nat} {X : Tree} (hE : ∀ j u K, cap e x N (E j u K) = E' j u (cap e x N K)) : ∀ n j, cap e x N (vT E a q m X n j) = vT E' a q m (cap e x N X) n j
  | 0, _ => rfl
  | n + 1, j => by
    rw [vT, vT, cap_br, cap_act rfl]
    refine congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => ?_)) rfl
    rw [show bendA e x N (.ld (.sp .shared) 2 1 (a j)) u = u from rfl, hE, cap_vT hE n (j + 1)]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat}
include h hρ

omit [Behind] in
theorem t2_adr {y : Nat} (hr : r < 8) (hy : y < 2 ^ 21) : dis 32 ((AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [y, 2]]) 148096 = win k (tb h hρ r q) + (1280 + (148096 + 4 * y)) ∧ dis 32 ((AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [y, 2]]) 528 = win k (tb h hρ r q) + (1280 + (528 + 4 * y)) := by
  have hw := win_r h hρ (q := q) hr
  rw [a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, Nat.mod_eq_of_lt (show y * 2 ^ 2 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨(disp (j := 148096) (by omega)).trans (by omega), (disp (j := 528) (by omega)).trans (by omega)⟩

/-- What a ticket is taken for in the bent tree. -/
def fN (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q N : Nat) (a : List Nat) : Nat := (bendA (eb h hρ r q) (wd (blk h hρ r) 128) N (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1280 + 128) 1) a).getD 0 0
omit [Behind] in
theorem fN_eq {N y : Nat} : fN k d h hρ r q N [y] = ff N y := by
  unfold fN bendA ff
  by_cases hyN : y < N
  · rw [ite_eq_left hyN]; (try simp only)
    rw [ite_eq_right fun h' => by obtain ⟨_, y', e, h'⟩ := h'; cases e; exact h' hyN]; rfl
  · rw [ite_eq_right hyN]; (try simp only)
    rw [ite_eq_left ⟨byt h hρ (o := 128) (by omega) (by omega) (by omega), y, rfl, hyN⟩]; rfl

omit [Behind] in
theorem cap_t2 {N pv rm p u : Nat} {K : Tree} : cap (eb h hρ r q) (wd (blk h hρ r) 128) N (t2 (·.getD 0 0) (win k (tb h hρ r q) + 1280) pv rm p u K) = t2 (fN k d h hρ r q N) (win k (tb h hρ r q) + 1280) pv rm p u (cap (eb h hρ r q) (wd (blk h hρ r) 128) N K) := by
  have hne : (eb h hρ r q).bytes (.sp .shared) 4 4 (win k (tb h hρ r q) + 1280 + 256) ≠ some (wd (blk h hρ r) 128) := by
    rw [byt h hρ (o := 256) (by omega) (by omega) (by omega)]
    intro e; have := wd_inj (Option.some.inj e); omega
  have e2 (y : List Nat) : bendA (eb h hρ r q) (wd (blk h hρ r) 128) N (.atom (.alu (.add 32)) (win k (tb h hρ r q) + 1280 + 256) 1) y = y := by
    unfold bendA; exact ite_eq_right fun h => hne h.1
  unfold t2
  simp only [cap_br, cap_act (a := .atom _ _ _) rfl, cap_act (a := .st _ _ _ _) rfl, e2]
  try rfl

/-- The turn's run. -/
theorem Lw.t2 {N pv rm p u n : Nat} {C T : Nat → Prop} [DecidablePred C] [DecidablePred T] {es : List Eff} {Y : Tree} (hr : r < 8) (hN : N ≤ 2080) (hrm : rm ≤ 2048) (hp : p < 65536) (hu : u < 65536) (hC : C p ↔ pv < ek u) (hT : T p ↔ ek u = pv) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0)
    (hY : ∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ g2 (blk h hρ r) N rm C T p y) Y) :
    Lw (eb h hρ r) M rd q Q (n + 2) es (TopK.t2 (fN k d h hρ r q N) (win k (tb h hρ r q) + 1280) pv rm p u Y) := by
  unfold TopK.t2
  rw [k16_eq hu]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    refine Lw.atomR h hρ (n := n + 1) (o := 128) (by omega) (by omega) (by omega) ⟨0, by decide, h1⟩ fun y hy => ?_
    have hff : ff N y < 2080 := by unfold ff; split <;> omega
    beta_reduce
    rw [fN_eq, (t2_adr h hρ hr (by omega)).1]
    refine Lw.stR h hρ (n := n) (o := 148096 + 4 * ff N y) rfl (by simp only [List.length_cons, List.length_nil]; omega) (by simp) (by simp only [List.length_cons, List.length_nil]; omega) ?_
    have := hY y hy
    rw [g2, ite_eq_left (hC.2 (by omega))] at this
    simpa [show List.range 1 = [0] from rfl, Nat.mod_eq_of_lt (show p < 4294967296 by omega)] using this
  · have hc := ind_ne.1 hc
    have hnC : ¬C p := fun h' => by have := hC.1 h'; omega
    refine Lw.br' (fun hc2 => ?_) fun hc2 => ?_
    · have hc2 := not_not.1 (ind_eq.1 hc2)
      refine Lw.atomR h hρ (n := n + 1) (o := 256) (by omega) (by omega) (by omega) ⟨0, by decide, h2⟩ fun y hy => ?_
      have := hY y hy
      rw [g2, ite_eq_right hnC, ite_eq_left (hT.2 hc2)] at this
      beta_reduce
      rw [List.getD_cons_zero, a_geu, Nat.mod_eq_of_lt (show rm < 2 ^ 32 by omega), Nat.mod_eq_of_lt hy]
      refine Lw.br' (fun hy2 => ?_) fun hy2 => ?_
      · have hy2 := ind_eq.1 hy2
        rw [(t2_adr h hρ hr (by omega)).2]
        refine Lw.stR h hρ (n := n) (o := 528 + 4 * y) rfl (by simp only [List.length_cons, List.length_nil]; omega) (by simp) (by simp only [List.length_cons, List.length_nil]; omega) ?_
        rw [ite_eq_left (by omega)] at this
        simpa [show List.range 1 = [0] from rfl, Nat.mod_eq_of_lt (show p < 4294967296 by omega)] using this
      · rw [ite_eq_right (by have := ind_ne.1 hy2; omega)] at this
        exact this.mono (by omega)
    · have := hY 0 (by decide)
      rw [g2, ite_eq_right hnC, ite_eq_right (fun h' => ind_ne.1 hc2 (hT.1 h')), List.append_nil] at this
      exact this.mono (by omega)

/-- And whatever it is told. -/
theorem Free.t2 {M1 : Mem} {I1 R A : Loc → Prop} {B r' pv rm p u : Nat} {X : Tree} (hr : r < 8) (hB : ∀ y, y < B → y < 65536) (hrm : rm ≤ 2048) (hR : ∀ l, Rs (blk h hρ r) l → R l) (hA : ∀ l ∈ wd (blk h hρ r) 256, A l)
    (h1 : pv < k16 u → 0 < r' ∧ Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) B (r' - 1) X) (h2 : ¬pv < k16 u → Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) B r' X) :
    Free (eb h hρ r q) M1 I1 R A (wd (blk h hρ r) 128) B r' (TopK.t2 (·.getD 0 0) (win k (tb h hρ r q) + 1280) pv rm p u X) := by
  unfold TopK.t2
  generalize k16 u = u' at *
  refine Free.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    obtain ⟨g1, g2⟩ := h1 (by omega)
    refine .inr (.inr ⟨_, rfl, byt h hρ (o := 128) (by omega) (by omega) (by omega), g1, fun y hy => .inr (.inl ⟨?_, fun _ _ => g2⟩)⟩)
    have hy := hB y hy
    beta_reduce
    rw [List.getD_cons_zero, (t2_adr h hρ hr (show y < 2 ^ 21 by omega)).1]
    exact st_any h hρ (o := 148096 + 4 * y) (by omega) (by omega) fun ho l hl => hR l (by obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact ⟨148096 + 4 * y + j, by omega, rfl⟩)
  · have hc := ind_ne.1 hc
    have g := h2 (by omega)
    refine Free.br' (fun _ => .inr (.inl ⟨atom_intoR h hρ (o := 256) (by omega) (by omega) (by omega) fun l hl => ⟨hA l hl, wd_disj (by omega) l hl⟩, fun y _ => Free.br' (fun hy => .inr (.inl ⟨?_, fun _ _ => g⟩)) fun _ => g⟩)) fun _ => g
    generalize y.getD 0 0 = y0 at *
    rw [a_geu, Nat.mod_eq_of_lt (show rm < 2 ^ 32 by omega)] at hy
    have hy := ind_eq.1 hy
    have e : (AluOp.shl 32).apply [y0, 2] = (AluOp.shl 32).apply [y0 % 2 ^ 32, 2] := by rw [a_shl, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
    rw [e, (t2_adr h hρ hr (show y0 % 2 ^ 32 < 2 ^ 21 by omega)).2]
    generalize y0 % 2 ^ 32 = y1 at *
    exact st_any h hρ (o := 528 + 4 * y1) (by omega) (by omega) fun ho l hl => hR l (by obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl; exact ⟨528 + 4 * y1 + j, by omega, rfl⟩)

/-- What such a phase leaves: how many are above the pivot and how many at it, and their places by their tickets. -/
structure Pk (k : KLaunch) (d : KDecoded) (c n rm : Nat) (C T : Nat → Prop) [DecidablePred C] [DecidablePred T] (M : Mem) : Prop where
  na : Holds4 M c 128 (num n C)
  ne : Holds4 M c 256 (num n T)
  chosen : Listed M c 148096 (num n C) n C
  tied : Listed M c 528 (min (num n T) rm) n T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
/-- **The phase**, for a loop `lp` over the stages with this turn, to its bar or arrive `Z`. -/
theorem Cta.pick2 {L pv rm F B N b : Nat} (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hrm : rm ≤ 2048) (hF : 4 ≤ F) (hM : S3 k d h hρ L r M) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0)
    (hN : num (ln L r) (fun p => pv < ek (val k d ρ L (TopK.st L r + p))) ≤ 2080)
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ o, 32 ≤ o → O (sr (blk h hρ r) o) ∧ rdU (sr (blk h hρ r) o))
    {lp : Nat → Nat → Nat → Tree} {Z : Nat → Tree} (hZ : ∀ q, (∃ s K, Z q = .act (.bar s) K) ∨ ∃ s K, Z q = .act (.arr s) K) (h0 : ∀ q i, lp q 0 i = .more)
    (hlp : ∀ q < 1024, ∀ m, ∀ i < sg L r, lp q (m + 1) i = .tau (TopK.vT (fun j u K => TopK.t2 (·.getD 0 0) (win k (tb h hρ r q) + 1280) pv rm (16384 * i + 1024 * j + q) u K) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) (if i + 1 = sg L r then Z q else lp q m (i + 1)) 16 0))
    (hT : ∀ q < 1024, Ts q = lp q F 0)
    (next : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ o, (32 ≤ o ∧ o < 17024 ∨ 148096 ≤ o ∧ o < 156416) → l ≠ sr (blk h hρ r) o) → M' l = M l) →
      (∀ o v, 260 ≤ o → o + 4 ≤ 528 → Holds4 M (blk h hρ r) o v → Holds4 M' (blk h hρ r) o v) → Pk k d (blk h hρ r) (ln L r) rm (fun p => pv < ek (val k d ρ L (TopK.st L r + p))) (fun p => ek (val k d ρ L (TopK.st L r + p)) = pv) M' → (∀ q < 1024, Ts' q = Z q) →
      (Halt Ts' ∧ Fin M' Ts') ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 348) Fin N (b + 1) M' Ts'') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 348) Fin (N + 1) b M Ts := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hpos := (sg_pos hr hL2.1).1
  have hV : Cover (ln L r) (vz (sg L r) (ln L r)) := vz_cover (by omega)
  let C (p : Nat) : Prop := pv < ek (val k d ρ L (TopK.st L r + p))
  let T (p : Nat) : Prop := ek (val k d ρ L (TopK.st L r + p)) = pv
  have hCT : ∀ p, C p → ¬T p := fun p h1 h2 => by simp only [C, T] at h1 h2; omega
  generalize hNe : num (ln L r) C = N0 at hN
  have hff (y : Nat) : ff N0 y < 2080 := by unfold ff; split <;> omega
  have hrz (q : Nat) : (Z q).rests ∧ (Z q).halts ∧ cap (eb h hρ r q) (wd (blk h hρ r) 128) N0 (Z q) = Z q := by
    rcases hZ q with ⟨s, K, e⟩ | ⟨s, K, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩
  have hzf {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r0 q : Nat} : Free (eb h hρ r q) M1 I1 R A x B r0 (Z q) := by
    rcases hZ q with ⟨s, K, e⟩ | ⟨s, K, e⟩ <;> rw [e] <;> exact .inl rfl
  let P (q : Nat) (es : List Eff) (T' : Tree) : Prop := (q < 1024 ∧ Vs (g2 (blk h hρ r) N0 rm C T) (vz (sg L r) (ln L r) q) es) ∧ T' = Z q
  have hoff {p j o : Nat} (hp : p < 8 * ((ln L r + 7) / 8)) (hj : j < 2) (ho : o + 4 ≤ 17024 ∨ 148096 ≤ o) : sr (blk h hρ r) (17024 + 2 * p + j) ∉ wd (blk h hρ r) o := fun hl => by
    obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
  have hix {l : Loc} (hl : Ixs k d h hρ L r l) : rdU l ∧ (∃ y, M l = .num y) ∧ (∀ o, (o + 4 ≤ 17024 ∨ 148096 ≤ o) → l ∉ wd (blk h hρ r) o) ∧ ¬Rs (blk h hρ r) l := by
    obtain ⟨p, hp, j, hj, rfl⟩ := hl
    exact ⟨(hOw _ (by omega)).2, ⟨_, hM.score p hp j hj⟩, fun o ho => hoff hp hj ho, fun ⟨o, ho, e⟩ => by have := sr_inj e; omega⟩
  have hO4 {o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : O l ∧ rdU l := by obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact hOw _ (by omega)
  have hRs {l : Loc} {o : Nat} (ho : o + 4 ≤ 528) (hl : l ∈ wd (blk h hρ r) o) : ¬Rs (blk h hρ r) l := fun ⟨o', ho', e⟩ => by
    obtain ⟨j, hj, e'⟩ := wd_mem.1 hl; rw [e] at e'; have := sr_inj e'; omega
  -- a log's places
  have hpl2 {q : Nat} {es : List Eff} {T' : Tree} (hP : P q es T') {x : Eff} (hx : x ∈ es) : ∃ o, x.locs = wd (blk h hρ r) o ∧ Wordy x ∧ (o = 128 ∨ o = 256 ∨ 528 ≤ o ∧ o + 4 ≤ 17024 ∨ 148096 ≤ o ∧ o + 4 ≤ 156416) := by
    obtain ⟨⟨hq, y, _, rfl⟩, _⟩ := hP
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    have := hff (y p)
    rcases g2_mem hx with ⟨_, rfl | rfl⟩ | ⟨_, _, rfl | ⟨_, rfl⟩⟩ <;> exact ⟨_, rfl, wd_nodup, by omega⟩
  have hw' {q : Nat} (_ : q < 1024) : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  -- how much a thread adds to the first counter
  let w (p : Nat) : Nat := if C p then 1 else 0
  have hsumw : ((List.range 1024).map fun q => ((vz (sg L r) (ln L r) q).map w).sum).sum = N0 := by
    rw [← hNe, ← hV.num C]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    induction vz (sg L r) (ln L r) q with
    | nil => rfl
    | cons p l ih => by_cases h : C p <;> simp [w, h, ih]; omega
  -- both counters' tickets are the first numbers, each once
  have tix (fin : Fp → Nat) (es : Nat → List Eff) (hes : ∀ q < 1024, Vs (g2 (blk h hρ r) N0 rm C T) (vz (sg L r) (ln L r) q) (es q)) (hf : Linear M es fin) : ∃ Y : Nat → Nat → Nat, (∀ q < 1024, es q = (vz (sg L r) (ln L r) q).flatMap fun p => g2 (blk h hρ r) N0 rm C T p (Y q p)) ∧
      ((∀ a ∈ cV (vz (sg L r) (ln L r)) (ln L r) C, Y a.1 a.2 < (cV (vz (sg L r) (ln L r)) (ln L r) C).card) ∧ (∀ a ∈ cV (vz (sg L r) (ln L r)) (ln L r) C, ∀ a' ∈ cV (vz (sg L r) (ln L r)) (ln L r) C, Y a.1 a.2 = Y a'.1 a'.2 → a = a') ∧
        ∀ j < (cV (vz (sg L r) (ln L r)) (ln L r) C).card, ∃ a ∈ cV (vz (sg L r) (ln L r)) (ln L r) C, Y a.1 a.2 = j) ∧
      (∀ a ∈ cV (vz (sg L r) (ln L r)) (ln L r) T, Y a.1 a.2 < (cV (vz (sg L r) (ln L r)) (ln L r) T).card) ∧ (∀ a ∈ cV (vz (sg L r) (ln L r)) (ln L r) T, ∀ a' ∈ cV (vz (sg L r) (ln L r)) (ln L r) T, Y a.1 a.2 = Y a'.1 a'.2 → a = a') ∧
        ∀ j < (cV (vz (sg L r) (ln L r)) (ln L r) T).card, ∃ a ∈ cV (vz (sg L r) (ln L r)) (ln L r) T, Y a.1 a.2 = j := by
    have : ∀ q, ∃ y : Nat → Nat, q < 1024 → es q = (vz (sg L r) (ln L r) q).flatMap fun p => g2 (blk h hρ r) N0 rm C T p (y p) := fun q => by
      by_cases hq : q < 1024
      · obtain ⟨y, _, e⟩ := hes q hq; exact ⟨y, fun _ => e⟩
      · exact ⟨fun _ => 0, fun h => absurd h hq⟩
    choose Y hY using this
    have hnd (P : Nat → Prop) [DecidablePred P] (q : Nat) : ((fun q => if q < 1024 then (vz (sg L r) (ln L r) q).filter fun p => P p else []) q).Nodup := by
      beta_reduce; split
      · exact (hV.nodup _ ‹_›).filter _
      · exact .nil
    have hC (P : Nat → Prop) [DecidablePred P] (q p : Nat) : (q, p) ∈ cV (vz (sg L r) (ln L r)) (ln L r) P ↔ q < 1024 ∧ p ∈ (fun q => if q < 1024 then (vz (sg L r) (ln L r) q).filter fun p => P p else []) q := by
      rw [cV_mem hV]; beta_reduce
      refine and_congr_right fun hq => ?_
      rw [ite_eq_left hq]; simp
    have hc (P : Nat → Prop) [DecidablePred P] : (cV (vz (sg L r) (ln L r)) (ln L r) P).card < 2 ^ 32 := by rw [cV_card hV]; have := num_le (ln L r) P; omega
    refine ⟨Y, hY, ?_, ?_⟩
    · exact tickets hf h1 _ Y (fun q => if q < 1024 then (vz (sg L r) (ln L r) q).filter fun p => C p else []) (fun q hq => by rw [hY q hq, (ticks_g2 hCT).1, ite_eq_left hq]) (hnd _) (hC _) (hc _)
    · exact tickets hf h2 _ Y (fun q => if q < 1024 then (vz (sg L r) (ln L r) q).filter fun p => T p else []) (fun q hq => by rw [hY q hq, (ticks_g2 hCT).2, ite_eq_left hq]) (hnd _) (hC _) (hc _)
  refine Cta.phaseX (B := B + 348) (R := fun _ l => Rs (blk h hρ r) l) (A := fun l => l ∈ wd (blk h hρ r) 256) (x := wd (blk h hρ r) 128) (v0 := 0) (r0 := 64) (bd := fun fp y => fp = wd (blk h hρ r) 128 → y < N0) (cp := fun q => cap (eb h hρ r q) (wd (blk h hρ r) 128) N0) P
    hO (fun l _ => hD l) (.inr ⟨h1.word (by decide), by decide⟩) (fun l hl => ?_) (.inl ⟨rfl, rfl⟩) (fun q hq => ?_) (fun q _ => cap_bend) (.inr ⟨N0, Ixs k d h hρ L r, fun q => ((vz (sg L r) (ln L r) q).map w).sum, h1.word (by decide), by omega, fun fp y g1 g2 => by have := g1 g2; omega, fun l hl => ?_, fun q hq => ?_, hsumw.le⟩)
    (fun w hw => ?_) (fun q hq es T' hP x hx => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hpl hs hO' hput htick => ?_
  · rcases hl with hl | hl
    · exact ⟨(hO4 (by omega) hl).2, hD l, fun _ _ => hRs (by omega) hl⟩
    · exact ⟨(hO4 (by omega) hl).2, hD l, fun _ _ => hRs (by omega) hl⟩
  · rw [hT q hq]
    refine (Free.vloop h hρ (c1 := 1) (r0 := 0) (fun m i hi => hlp q hq m i hi) (h0 q) (fun i j u r' X hX => ?_) hzf F 0 hpos).up (by omega)
    have g0 : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => Rs (blk h hρ r) l) (fun l => l ∈ wd (blk h hρ r) 256) (wd (blk h hρ r) 128) (0 + 1024 * 64) (r' + 1 - 1) X := by rw [Nat.add_sub_cancel]; exact hX
    exact Free.t2 h hρ (r' := r' + 1) hr (fun y hy => by omega) hrm (fun _ h => h) (fun _ h => h) (fun _ => ⟨Nat.succ_pos _, g0⟩) fun _ => hX.up (Nat.le_succ _)
  · obtain ⟨g1, g2, g3, g4⟩ := hix hl
    exact ⟨g1, hD l, g3 256 (by omega), g3 128 (by omega), fun _ _ => g4, g2⟩
  · rw [hT q hq, Nat.zero_add]
    have := Free.vloopK h hρ (I1 := Ixs k d h hρ L r) (R := fun _ => True) (A := fun _ => True) (x := wd (blk h hρ r) 128) (B := N0) (w := w) (r0 := 0) hq hL2 (fun m i hi => hlp q hq m i hi) (h0 q) hM (fun _ h => h) (fun i hi j hj r' X hp1 hX => ?_) hzf F 0 hpos
    · rwa [vzR_zero, Nat.zero_add] at this
    · have hv := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := TopK.st L r + (16384 * i + 1024 * j + q))
      have hw1 : w (16384 * i + 1024 * j + q) = if pv < k16 (val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q))) then 1 else 0 := by rw [k16_eq hv]
      rw [hw1]
      generalize val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q)) = u at *
      by_cases hc : pv < k16 u
      · rw [ite_eq_left hc]
        exact Free.t2 h hρ (r' := r' + 1) hr (fun y hy => by omega) hrm (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => ⟨Nat.succ_pos _, by rw [Nat.add_sub_cancel]; exact hX⟩) fun h' => absurd hc h'
      · rw [ite_eq_right hc]
        exact Free.t2 h hρ (r' := r') hr (fun y hy => by omega) hrm (fun _ _ => trivial) (fun _ _ => trivial) (fun h' => absurd h' hc) fun _ => hX
  · refine Ww.lanes (P := P) (n := B + 347) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (hrz q).2.1
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1]
    have := Lw.vloop h hρ (M := M) (rd := fun t l => rdU l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬l ∈ wd (blk h hρ r) 256 ∧ l ∉ wd (blk h hρ r) 128 ∧ ∀ t' < 1024, t' ≠ t → ¬Rs (blk h hρ r) l) (Q := P q') (lp := fun m i => cap (eb h hρ r q') (wd (blk h hρ r) 128) N0 (lp q' m i)) (Z := Z q') (E := fun i j u K => TopK.t2 (fN k d h hρ r q' N0) (win k (tb h hρ r q') + 1280) pv rm (16384 * i + 1024 * j + q') u K)
      (g := g2 (blk h hρ r) N0 rm C T) (Pd := fun es => ∀ x ∈ es, ∀ l ∈ x.locs, ¬Ixs k d h hρ L r l) (c0 := 2) (n0 := 0) hq1 hL2 (fun m i hi => ?_) hM (fun es p x _ hP y hy => (List.mem_append.1 hy).elim (hP y) fun hy l hl hl' => ?_)
      (fun l hl => ⟨?_, fun es hP x hx hl' => hP x hx l hl' hl⟩) (fun i hi j hj hlt n' es X _ hX => Lw.t2 h hρ hr hN hrm (by omega) val_lt Iff.rfl Iff.rfl h1 h2 hX) (fun es _ hs => .stop ⟨⟨hq1, hs⟩, rfl⟩ (hrz q').1) (sg L r - 1) 0 [] [] F (by omega) (by omega) (by simp) Vs.nil rfl
    · exact this.mono (by omega)
    · beta_reduce
      rw [hlp q' hq1 m i hi]
      refine congrArg Tree.tau ?_
      rw [cap_vT (E' := fun j u K => TopK.t2 (fN k d h hρ r q' N0) (win k (tb h hρ r q') + 1280) pv rm (16384 * i + 1024 * j + q') u K) (fun j u K => cap_t2 h hρ)]
      split
      · rw [(hrz q').2.2]
      · rfl
    · have := hff x
      obtain ⟨_, _, g3, _⟩ := hix hl'
      rcases g2_mem hy with ⟨_, rfl | rfl⟩ | ⟨_, _, rfl | ⟨_, rfl⟩⟩ <;> exact g3 _ (by omega) hl
    · obtain ⟨g1, g2, g3, g4⟩ := hix hl
      exact ⟨g1, hD l, g3 256 (by omega), g3 128 (by omega), fun _ _ _ => g4⟩
  · obtain ⟨o, e, g1, g2⟩ := hpl2 hP hx
    exact ⟨g1, fun l hl => (hO4 (by omega) (e ▸ hl)).1⟩
  · obtain ⟨Y, hY, ⟨a1, a2, _⟩, b1, b2, _⟩ := tix fin es (fun q hq => (hP q hq).1.2) hf
    rw [cV_card hV, hNe] at a1
    have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y : Eff} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [hY q hq] at hx; rw [hY q' hq'] at hy
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨p', hp', hy⟩ := List.mem_flatMap.1 hy
      have m1 (hb : C p) : (q, p) ∈ cV (vz (sg L r) (ln L r)) (ln L r) C := (cV_mem hV).2 ⟨hq, hp, hb⟩
      have m2 (hb : C p') : (q', p') ∈ cV (vz (sg L r) (ln L r)) (ln L r) C := (cV_mem hV).2 ⟨hq', hp', hb⟩
      have m3 (hb : T p) : (q, p) ∈ cV (vz (sg L r) (ln L r)) (ln L r) T := (cV_mem hV).2 ⟨hq, hp, hb⟩
      have m5 (hb : T p') : (q', p') ∈ cV (vz (sg L r) (ln L r)) (ln L r) T := (cV_mem hV).2 ⟨hq', hp', hb⟩
      have f1 (hb : C p) : ff N0 (Y q p) = Y q p := ite_eq_left (a1 _ (m1 hb))
      have f2 (hb : C p') : ff N0 (Y q' p') = Y q' p' := ite_eq_left (a1 _ (m2 hb))
      have u1 := hff (Y q p); have u2 := hff (Y q' p')
      rcases g2_mem hx with ⟨hb, rfl | rfl⟩ | ⟨_, hb, rfl | ⟨hy1, rfl⟩⟩ <;> rcases g2_mem hy with ⟨hb', rfl | rfl⟩ | ⟨_, hb', rfl | ⟨hy2, rfl⟩⟩
      · exact .inl rfl
      · exact wd_disj (by omega)
      · exact .inr (wd_disj (by omega))
      · exact wd_disj (by omega)
      · exact wd_disj (by omega)
      · rw [f1 hb, f2 hb']
        by_cases he : Y q p = Y q' p'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a2 _ (m1 hb) _ (m2 hb') he); exact .inr ⟨rfl, rfl⟩
        · exact .inl (wd_disj (by omega))
      · exact wd_disj (by omega)
      · exact .inl (wd_disj (by omega))
      · exact .inr (wd_disj (by omega))
      · exact wd_disj (by omega)
      · exact .inl rfl
      · exact wd_disj (by omega)
      · exact wd_disj (by omega)
      · exact .inl (wd_disj (by omega))
      · exact wd_disj (by omega)
      · by_cases he : Y q p = Y q' p'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (b2 _ (m3 hb) _ (m5 hb') he); exact .inr ⟨rfl, rfl⟩
        · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · obtain ⟨Y, hY, t1, t3⟩ := tix fin es (fun q hq => (hP q hq).1.2) hf
    have at1 {q p : Nat} (hq : q < 1024) (hp : p ∈ vz (sg L r) (ln L r) q) {e : Eff} (he : e ∈ g2 (blk h hρ r) N0 rm C T p (Y q p)) : e ∈ es q := by rw [hY q hq]; exact List.mem_flatMap.2 ⟨p, hp, he⟩
    have put {q : Nat} (hq : q < 1024) {o v : Nat} (he : .put (wd (blk h hρ r) o) v ∈ es q) : Holds4 M' (blk h hρ r) o v := fun j hj => hput q hq _ _ he j _ (by simp [wd, hj])
    have sep {o : Nat} (ho : o = 128 ∨ o = 256) : ∀ q < 1024, ∀ x ∈ es q, (∃ op a v, x = .tick (wd (blk h hρ r) o) op a v) ∨ ∀ l ∈ wd (blk h hρ r) o, l ∉ x.locs := fun q hq x hx => by
      rw [hY q hq] at hx
      obtain ⟨p, _, he⟩ := List.mem_flatMap.1 hx
      have hne {o o' : Nat} (h' : o + 4 ≤ o' ∨ o' + 4 ≤ o) : ∀ l ∈ wd (blk h hρ r) o, l ∉ wd (blk h hρ r) o' := wd_disj h'
      rcases g2_mem he with ⟨_, rfl | rfl⟩ | ⟨_, _, rfl | ⟨_, rfl⟩⟩
      · rcases ho with rfl | rfl
        · exact .inl ⟨_, _, _, rfl⟩
        · exact .inr (hne (by omega))
      · exact .inr (hne (by omega))
      · rcases ho with rfl | rfl
        · exact .inr (hne (by omega))
        · exact .inl ⟨_, _, _, rfl⟩
      · exact .inr (hne (by omega))
    have cnt {o : Nat} (P' : Nat → Prop) [DecidablePred P'] (hv : Holds4 M (blk h hρ r) o 0) (ho : ∀ q < 1024, ticksAt (wd (blk h hρ r) o) (es q) = ((vz (sg L r) (ln L r) q).filter fun p => P' p).map fun p => (.alu (.add 32), 1, Y q p))
        (hsep : ∀ q < 1024, ∀ x ∈ es q, (∃ op a v, x = .tick (wd (blk h hρ r) o) op a v) ∨ ∀ l ∈ wd (blk h hρ r) o, l ∉ x.locs) : Holds4 M' (blk h hρ r) o (num (ln L r) P') := by
      have := settled_ones (M' := M') (n := fun q => ((vz (sg L r) (ln L r) q).filter fun p => P' p).length) hf hv (fun q hq => by
        rw [ho q hq]; refine ⟨by simp, fun x hx => ?_⟩; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, rfl⟩) (by rw [hV.num]; have := num_le (ln L r) P'; omega) hsep hs htick
      rwa [hV.num, Nat.zero_add] at this
    have hsame {l : Loc} (hl : ∀ o, (o = 128 ∨ o = 256 ∨ 528 ≤ o ∧ o + 4 ≤ 17024 ∨ 148096 ≤ o ∧ o + 4 ≤ 156416) → l ∉ wd (blk h hρ r) o) : M' l = M l := hs l fun ⟨q, hq, x, hx, hl'⟩ => by
      obtain ⟨o, e, _, g2⟩ := hpl2 (hP q hq) hx; exact hl o g2 (e ▸ hl')
    refine next M' Ts' hpl (fun l hl => hsame fun o ho hl' => ?_) (fun o v g1 g2 hv => fun j hj => ?_) ⟨?_, ?_, ?_, ?_⟩ fun q hq => (hP q hq).2
    · obtain ⟨j, hj, e⟩ := wd_mem.1 hl'; exact hl _ (by omega) e
    · rw [hsame fun o' ho' hl' => ?_]
      · exact hv j hj
      · obtain ⟨_, _, e⟩ := wd_mem.1 hl'; have := sr_inj e; omega
    · exact cnt _ h1 (fun q hq => by rw [hY q hq]; exact (ticks_g2 hCT).1) (sep (.inl rfl))
    · exact cnt _ h2 (fun q hq => by rw [hY q hq]; exact (ticks_g2 hCT).2) (sep (.inr rfl))
    · choose! f hc e using t1.2.2
      rw [cV_card hV] at hc e
      refine ⟨fun y => (f y).2, fun y hy => ?_, fun y hy y' hy' e' => ?_⟩
      swap
      · rw [← e y hy, ← e y' hy', cV_inj hV (hc y hy) (hc y' hy') e']
      obtain ⟨hq, hp1, hp2⟩ := (cV_mem hV).1 (hc y hy)
      have e := e y hy
      refine ⟨hV.lt hq hp1, hp2, put hq (at1 hq hp1 ?_)⟩
      rw [g2, ite_eq_left hp2, e, ff, ite_eq_left (show y < N0 from hNe ▸ hy)]; simp
    · choose! f hc e using t3.2.2
      rw [cV_card hV] at hc e
      have hm {y : Nat} (hy : y < min (num (ln L r) T) rm) : y < num (ln L r) T := lt_of_lt_of_le hy (Nat.min_le_left _ _)
      refine ⟨fun y => (f y).2, fun y hy => ?_, fun y hy y' hy' e' => ?_⟩
      swap
      · rw [← e y (hm hy), ← e y' (hm hy'), cV_inj hV (hc y (hm hy)) (hc y' (hm hy')) e']
      obtain ⟨hq, hp1, hp2⟩ := (cV_mem hV).1 (hc y (hm hy))
      have e := e y (hm hy)
      refine ⟨hV.lt hq hp1, hp2, put hq (at1 hq hp1 ?_)⟩
      rw [g2, ite_eq_right (fun h' => hCT _ h' hp2), ite_eq_left hp2, e, ite_eq_left (lt_of_lt_of_le hy (Nat.min_le_right _ _))]; simp
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.pick2
#print axioms Lachesis.TopK.Lw.t2
#print axioms Lachesis.TopK.cV_card
