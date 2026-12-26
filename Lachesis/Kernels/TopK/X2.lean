import Kernels.TopK.X1

/-! # A thread's way over the row's scores -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The scores that lie in whole fours. -/
notation "m4 " L:max => 4 * (L / 4)
/-- The vectors of thread `q`, from its `j`-th on; what it visits. -/
def vecs (L q j : Nat) : List Nat := ((List.range (4 - j)).filter fun e => 4 * q + 4096 * (j + e) < m4 L).flatMap fun e => (List.range 4).map fun r => 4 * q + 4096 * (j + e) + r
def vis (L q : Nat) : List Nat := vecs L q 0 ++ if m4 L + q < L then [m4 L + q] else []

theorem vecs_mem {L q j i : Nat} : i ∈ vecs L q j ↔ ∃ e < 4 - j, 4 * q + 4096 * (j + e) < m4 L ∧ ∃ r < 4, i = 4 * q + 4096 * (j + e) + r := by
  unfold vecs; simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨e, ⟨he, h1⟩, r, hr, rfl⟩; exact ⟨e, he, h1, r, hr, rfl⟩
  · rintro ⟨e, he, h1, r, hr, rfl⟩; exact ⟨e, ⟨he, h1⟩, r, hr, rfl⟩
theorem vis_mem {L q i : Nat} (hL : L ≤ 16384) (hq : q < 1024) : i ∈ vis L q ↔ i < L ∧ (if i < m4 L then i / 4 % 1024 = q else i - m4 L = q) := by
  unfold vis
  rw [List.mem_append, vecs_mem]
  constructor
  · rintro (⟨e, he, h1, r, hr, rfl⟩ | h)
    · refine ⟨by omega, ?_⟩; rw [ite_eq_left (by omega)]; omega
    · split at h
      · rw [List.mem_singleton.1 h]; refine ⟨by omega, ?_⟩; rw [ite_eq_right (by omega)]; omega
      · cases h
  · rintro ⟨h1, h2⟩
    split at h2
    · exact .inl ⟨i / 4096, by omega, by omega, i % 4, by omega, by omega⟩
    · right; rw [ite_eq_left (by omega), List.mem_singleton]; omega
theorem vecs_nodup (L q j : Nat) : (vecs L q j).Nodup := by
  unfold vecs
  refine List.nodup_flatMap.2 ⟨fun e _ => List.Nodup.map (fun a b h => by simpa using h) List.nodup_range, ?_⟩
  refine (List.nodup_range.filter _).imp fun {a b} hab x h1 h2 => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
  obtain ⟨r', hr', h3⟩ := List.mem_map.1 h2
  have := List.mem_range.1 hr; have := List.mem_range.1 hr'; omega
theorem vis_nodup (L q : Nat) : (vis L q).Nodup := by
  unfold vis
  refine List.nodup_append.2 ⟨vecs_nodup L q 0, by split <;> simp, fun a h1 b h2 e => ?_⟩
  obtain ⟨e', he, h3, r, hr, rfl⟩ := vecs_mem.1 h1
  split at h2
  · rw [List.mem_singleton.1 h2] at e; omega
  · cases h2
/-- All threads together visit every score once. -/
theorem vis_perm {L : Nat} (hL : L ≤ 16384) : ((List.range 1024).flatMap (vis L)).Perm (List.range L) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun i => ?_
  · refine List.nodup_flatMap.2 ⟨fun q _ => vis_nodup L q, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab x h1 h2 => ?_) (List.nodup_range (n := 1024))
    have h1 := (vis_mem hL (List.mem_range.1 ha)).1 h1; have h2 := (vis_mem hL (List.mem_range.1 hb)).1 h2
    by_cases h : x < m4 L <;> simp only [h, ↓reduceIte] at h1 h2 <;> omega
  · rw [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨q, hq, h⟩; exact ((vis_mem hL (List.mem_range.1 hq)).1 h).1
    · intro h
      by_cases h' : i < m4 L
      · exact ⟨i / 4 % 1024, List.mem_range.2 (by omega), (vis_mem hL (by omega)).2 ⟨h, by rw [ite_eq_left h']⟩⟩
      · exact ⟨i - m4 L, List.mem_range.2 (by omega), (vis_mem hL (by omega)).2 ⟨h, by rw [ite_eq_right h']⟩⟩

/-- How many of the row's scores have `P`. -/
def num (L : Nat) (P : Nat → Prop) [DecidablePred P] : Nat := ((List.range L).filter fun i => P i).length
theorem num_vis {L : Nat} (hL : L ≤ 16384) (P : Nat → Prop) [DecidablePred P] : ((List.range 1024).map fun q => ((vis L q).filter fun i => P i).length).sum = num L P := by
  unfold num
  rw [← ((vis_perm hL).filter _).length_eq, List.filter_flatMap, List.length_flatMap]
theorem num_le (L : Nat) (P : Nat → Prop) [DecidablePred P] : num L P ≤ L := (List.length_filter_le _ _).trans (by simp)
theorem num_add {L : Nat} {P P' P'' : Nat → Prop} [DecidablePred P] [DecidablePred P'] [DecidablePred P''] (h : ∀ i, P i ↔ P' i ∨ P'' i) (h' : ∀ i, ¬(P' i ∧ P'' i)) : num L P = num L P' + num L P'' := by
  unfold num
  induction List.range L with
  | nil => rfl
  | cons i l ih =>
    have := h i; have := h' i
    by_cases h1 : P' i <;> by_cases h2 : P'' i <;> simp_all [List.filter_cons] <;> omega
theorem num_congr {L : Nat} {P P' : Nat → Prop} [DecidablePred P] [DecidablePred P'] (h : ∀ i < L, P i ↔ P' i) : num L P = num L P' := by
  unfold num; congr 1; exact List.filter_congr fun i hi => by simp [h i (List.mem_range.1 hi)]

/-! ## The log over a list of scores -/

/-- The log of the turns of the scores `l`, each told a number. -/
def Vs (g : Nat → Nat → List Eff) (l : List Nat) (es : List Eff) : Prop := ∃ x : Nat → Nat, (∀ i, x i < 2 ^ 32) ∧ es = l.flatMap fun i => g i (x i)
theorem Vs.nil {g : Nat → Nat → List Eff} : Vs g [] [] := ⟨fun _ => 0, fun _ => Nat.two_pow_pos 32, rfl⟩
theorem Vs.step {g : Nat → Nat → List Eff} {l : List Nat} {es : List Eff} (h : Vs g l es) {i x : Nat} (hi : i ∉ l) (hx : x < 2 ^ 32) : Vs g (l ++ [i]) (es ++ g i x) := by
  obtain ⟨y, h1, rfl⟩ := h
  refine ⟨fun j => if j = i then x else y j, fun j => by beta_reduce; split; exacts [hx, h1 j], ?_⟩
  rw [List.flatMap_append]
  congr 1
  · exact List.flatMap_congr fun j hj => by beta_reduce; rw [ite_eq_right fun (he : j = i) => hi (he ▸ hj)]
  · simp

/-- One vector's way: a load, four turns. -/
def quadT (E : Nat → Nat → Tree → Tree) (a i : Nat) (X : Tree) : Tree := .act (.ld (.sp .global) 4 2 (dis 64 a 0)) fun v =>
  E i (tk (AluOp.apply (.shl 32) [v.getD 0 0, 16])) (E (i + 1) (tk (AluOp.apply (.and 32) [v.getD 0 0, 4294901760])) (E (i + 2) (tk (AluOp.apply (.shl 32) [v.getD 1 0, 16])) (E (i + 3) (tk (AluOp.apply (.and 32) [v.getD 1 0, 4294901760])) X)))

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ
variable {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q L : Nat} {E : Nat → Nat → Tree → Tree} {g : Nat → Nat → List Eff}

/-- The turns' logs keep off what the host gave. -/
def Off (k : KLaunch) (g : Nat → Nat → List Eff) : Prop := ∀ i x, ∀ e ∈ g i x, ∀ l ∈ e.locs, ¬Given k l
theorem Vs.off {l : List Nat} {es : List Eff} (hg : Off k g) (hs : Vs g l es) : ∀ e ∈ es, ∀ l ∈ e.locs, ¬Given k l := by
  obtain ⟨x, -, rfl⟩ := hs
  intro e he
  obtain ⟨i, -, he⟩ := List.mem_flatMap.1 he
  exact hg _ _ e he

omit h hρ in
theorem vecs_end {L q j : Nat} (h1 : ¬4 * q + 4096 * j < m4 L) : vecs L q j = [] := by
  unfold vecs
  rw [List.filter_eq_nil_iff.2 fun e _ => by simp; omega]; rfl
omit h hρ in
theorem vecs_step {L q j : Nat} (hj : j < 4) (h1 : 4 * q + 4096 * j < m4 L) : vecs L q j = [4 * q + 4096 * j, 4 * q + 4096 * j + 1, 4 * q + 4096 * j + 2, 4 * q + 4096 * j + 3] ++ vecs L q (j + 1) := by
  unfold vecs
  obtain ⟨m, hm⟩ : ∃ m, 4 - j = m + 1 := ⟨3 - j, by omega⟩
  rw [hm, show 4 - (j + 1) = m by omega, List.range_succ_eq_map (n := m), List.filter_cons_of_pos (by simpa using h1), List.flatMap_cons, List.filter_map, List.flatMap_map]
  congr 1
  have key (e : Nat) : 4 * q + 4096 * (j + Nat.succ e) = 4 * q + 4096 * (j + 1 + e) := by rw [Nat.succ_eq_add_one]; omega
  have e1 : ((fun e => decide (4 * q + 4096 * (j + e) < m4 L)) ∘ Nat.succ) = fun e => decide (4 * q + 4096 * (j + 1 + e) < m4 L) := funext fun e => by simp only [Function.comp, key]
  have e2 : (fun a => (List.range 4).map fun r => 4 * q + 4096 * (j + Nat.succ a) + r) = fun e => (List.range 4).map fun r => 4 * q + 4096 * (j + 1 + e) + r := funext fun e => by simp only [key]
  rw [e1, e2]

/-- **A thread's loop over its vectors**, from the `j`-th on. -/
theorem Lw.quads {c n0 : Nat} (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hoff : Off k g) (hL : L = len k ρ) (hL2 : L ≤ 16384)
    (hE : ∀ i < L, ∀ n es X, (∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ g i x) X) → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + c) es (E i (ske k d ρ i) X))
    {R : Nat → Nat → Nat → Tree} {X : Tree} (hR : ∀ m a i, i < 2 ^ 30 → R (m + 1) a i = .tau (quadT E a i (br (AluOp.apply (.setp .lt 32 false) [ad i 4096, m4 L]) X (R m (AluOp.apply (.add 64) [a, 8192]) (ad i 4096))))) :
    ∀ (r j m : Nat) (l : List Nat) (es : List Eff), r + j = 4 → r ≤ m → 4 * q + 4096 * j < m4 L → Vs g l es → (∀ i ∈ l, i < 4 * q + 4096 * j) → (∀ es, Vs g (l ++ vecs L q j) es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n0 es X) →
      Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n0 + (4 * c + 2) * r) es (R m ((sbase k ρ + 2 * (4 * q + 4096 * j)) % 2 ^ 64) (4 * q + 4096 * j))
  | 0, j, _, _, _, h1, _, h2, _, _, _ => by omega
  | r + 1, j, m, l, es, h1, h3, h2, hs, hl, hX => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hR _ _ _ (by omega), show n0 + (4 * c + 2) * (r + 1) = n0 + (4 * c + 2) * r + c + c + c + c + 1 + 1 by ring]
    rw [vecs_step (by omega) h2] at hX
    generalize hi : 4 * q + 4096 * j = i at *
    have hb := (h.row57 (th h (blk h hρ 0) q)).1
    rw [show rw_ k (th h (blk h hρ 0) q).1 = ρ from blk_row h hρ 0] at hb
    have hst := (len_le h hρ).1
    refine .tau (Lw.sco4 h hρ (n := n0 + (4 * c + 2) * r + c + c + c + c) hM (fun l' hl' => ⟨hrd l' hl', fun e he hc => hs.off h hρ hoff e he l' hc hl'⟩) (i := i) (by omega) (by omega) ?_ ?_)
    · rw [Nat.mod_eq_of_lt (by omega), dis0 (by omega)]
    have s0 := sco_lt k d ρ i; have s1 := sco_lt k d ρ (i + 1); have s2 := sco_lt k d ρ (i + 2); have s3 := sco_lt k d ρ (i + 3)
    simp only [List.getD_cons_zero, List.getD_cons_succ, (halves s0 s1).1, (halves s0 s1).2, (halves s2 s3).1, (halves s2 s3).2]
    change Lw _ _ _ _ _ _ _ (E i (ske k d ρ i) (E (i + 1) (ske k d ρ (i + 1)) (E (i + 2) (ske k d ρ (i + 2)) (E (i + 3) (ske k d ρ (i + 3)) _))))
    have fr {i' : Nat} (h' : i ≤ i') : i' ∉ l := fun hc => by have := hl i' hc; omega
    refine hE i (by omega) _ _ _ fun x0 hx0 => hE (i + 1) (by omega) _ _ _ fun x1 hx1 => hE (i + 2) (by omega) _ _ _ fun x2 hx2 => hE (i + 3) (by omega) _ _ _ fun x3 hx3 => ?_
    have t0 := hs.step (fr le_rfl) hx0
    have t1 := t0.step (i := i + 1) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fr (by omega), by omega⟩) hx1
    have t2 := t1.step (i := i + 2) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨fr (by omega), by omega⟩, by omega⟩) hx2
    have t3 := t2.step (i := i + 3) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨⟨fr (by omega), by omega⟩, by omega⟩, by omega⟩) hx3
    simp only [List.append_assoc, List.cons_append, List.nil_append] at t3
    have hnx : ad i 4096 = 4 * q + 4096 * (j + 1) := (ad_eq (by omega)).trans (by omega)
    have hptr : AluOp.apply (.add 64) [(sbase k ρ + 2 * i) % 2 ^ 64, 8192] = (sbase k ρ + 2 * (4 * q + 4096 * (j + 1))) % 2 ^ 64 := by rw [a_add64]; omega
    rw [hnx, hptr, a_ltu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [List.append_assoc]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      rw [vecs_end (by omega), List.append_nil] at hX
      exact (hX _ t3).mono (by omega)
    · have hc := ind_ne.1 hc
      refine Lw.quads hM hrd hoff hL hL2 hE hR r (j + 1) m _ _ (by omega) (by omega) hc t3 (fun i' hi' => ?_) fun es' hs' => hX es' (by simpa using hs')
      rcases List.mem_append.1 hi' with h' | h'
      · have := hl i' h'; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'; omega

omit h hρ in
theorem ind_lt {x L : Nat} (hL : L ≤ 16384) : (AluOp.apply (.setp .lt 32 false) [ad x 4096, m4 L] ≠ 0) = (ad x 4096 < m4 L) := by
  rw [a_ltu, ind_ne]; unfold ad; rw [a_add, Nat.mod_mod, Nat.mod_eq_of_lt (show m4 L < 2 ^ 32 by omega)]

/-- Whatever a thread is told on its way. -/
theorem Free.quads {R' A : Loc → Prop} (hE : ∀ i K X, Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' A [] (0 + 1024 * 0) 0 X → Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' A [] (0 + 1024 * 0) 0 (E i K X))
    {R : Nat → Nat → Nat → Tree} {X : Tree} (h0 : ∀ a i, R 0 a i = .more) (hR : ∀ m a i, i < 2 ^ 30 → R (m + 1) a i = .tau (quadT E a i (br (AluOp.apply (.setp .lt 32 false) [ad i 4096, m4 L]) X (R m (AluOp.apply (.add 64) [a, 8192]) (ad i 4096))))) (hL2 : L ≤ 16384)
    (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' A [] (0 + 1024 * 0) 0 X) : ∀ m a i, i < 2 ^ 30 → Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' A [] (0 + 1024 * 0) 0 (R m a i)
  | 0, a, i, _ => by rw [h0]; trivial
  | m + 1, a, i, hi => by
    rw [hR _ _ _ hi]
    exact .inr (.inl ⟨trivial, fun _ _ => hE _ _ _ (hE _ _ _ (hE _ _ _ (hE _ _ _ (Free.br' (fun _ => hX) fun hc => Free.quads hE h0 hR hL2 hX m _ _ (by
      rw [ind_lt hL2] at hc; omega)))))⟩)
end
end Lachesis.TopK
