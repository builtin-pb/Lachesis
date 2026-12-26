import Kernels.TopK.X8

/-! # The exact emission -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A score's turn: above the pivot it takes the next place, at the pivot a place after all those above. -/
def emT (ob z P up i K : Nat) (X : Tree) : Tree :=
  br (leU K P) (.act (.atom (.alu (.add 32)) (z + 9608) 1) fun a => outS ob i (a.getD 0 0) X) (br (neU K P) (.act (.atom (.alu (.add 32)) (z + 1280) 1) fun a => outS ob i (ad (a.getD 0 0) up) X) X)

section
variable {t : Thread k}
noncomputable def r22348 (t : Thread k) (F : Nat) : Tree := T22348 (t := t) F
noncomputable def r22200 (t : Thread k) (c : Ck) (P up : Nat) : Tree := T22200 (t := t) c.F c.L c.L c.tl 1023 1 P up
noncomputable def r22094 (t : Thread k) (c : Ck) (P up n a i : Nat) : Tree := T22094 (t := t) c.F n c.L c.L c.mm c.tl 1023 1 P up (i + 1) a
noncomputable def r22085 (t : Thread k) (c : Ck) (P : Nat) : Tree := T22085 (t := t) c.F c.L c.L c.mm c.tl 1023 1 P

theorem r22079_next (c : Ck) : (r22079 t c).next [] = .act (.ld (.sp .shared) 4 1 (win k t + 9600)) fun a => br (v52 k t) (.act (.st (.sp .shared) 4 (win k t + 9608) [0]) fun _ => .act (.st (.sp .shared) 4 (win k t + 1280) [0]) fun _ => r22085 t c (a.getD 0 0)) (r22085 t c (a.getD 0 0)) := by
  unfold r22079 T22079; rfl
theorem r22085_next (c : Ck) (P : Nat) : (r22085 t c P).next [] = .act (.ld (.sp .shared) 4 1 (win k t + 9604)) fun a => br (AluOp.apply (.setp .ge 32 false) [v54 k t, c.mm]) (T22094 (t := t) c.F c.F c.L c.L c.mm c.tl 1023 1 P (sb 2048 (a.getD 0 0)) (ad (v54 k t) 1) (AluOp.apply (.add 64) [v9 k t, v71851 k t])) (r22200 t c P (sb 2048 (a.getD 0 0))) := by
  unfold r22085 T22085; rfl
set_option maxRecDepth 100000 in
theorem r22094_step (c : Ck) (P up n a i : Nat) (hi : i < 2 ^ 30) : r22094 t c P up (n + 1) a i = .tau (quadT (emT (v41 k t) (win k t) P up) a i (br (AluOp.apply (.setp .lt 32 false) [ad i 4096, c.mm]) (r22200 t c P up) (r22094 t c P up n (AluOp.apply (.add 64) [a, 8192]) (ad i 4096)))) := by
  have e : r22094 t c P up (n + 1) a i = .tau (.act (.ld (.sp .global) 4 2 (dis 64 a 0)) fun v =>
      emT (v41 k t) (win k t) P up (ad (i + 1) 4294967295) (tk (AluOp.apply (.shl 32) [v.getD 0 0, 16])) (emT (v41 k t) (win k t) P up (i + 1) (tk (AluOp.apply (.and 32) [v.getD 0 0, 4294901760])) (emT (v41 k t) (win k t) P up (ad (i + 1) 1) (tk (AluOp.apply (.shl 32) [v.getD 1 0, 16])) (emT (v41 k t) (win k t) P up (ad (i + 1) 2) (tk (AluOp.apply (.and 32) [v.getD 1 0, 4294901760]))
        (br (AluOp.apply (.setp .lt 32 false) [ad (i + 1) 4095, c.mm]) (r22200 t c P up) (T22094 (t := t) c.F n c.L c.L c.mm c.tl 1023 1 P up (ad (i + 1) 4096) (AluOp.apply (.add 64) [a, 8192]))))))) := rfl
  rw [e]
  have e1 : ad (i + 1) 4294967295 = i := by unfold ad; rw [a_add]; omega
  have e2 : ad (i + 1) 1 = i + 2 := ad_eq (by omega)
  have e3 : ad (i + 1) 2 = i + 3 := ad_eq (by omega)
  have e4 : ad (i + 1) 4095 = ad i 4096 := by rw [ad_eq (by omega), ad_eq (by omega)]
  have e5 : ad (i + 1) 4096 = ad i 4096 + 1 := by rw [ad_eq (by omega), ad_eq (by omega)] <;> omega
  rw [e1, e2, e3, e4, e5]
  rfl
set_option maxRecDepth 100000 in
theorem r22200_eq (c : Ck) (P up s : Nat) (hs : v43 k t = s) (hF : 1 ≤ c.F) (h1 : c.tl < 2 ^ 31) (h2 : c.L < 2 ^ 31) (hb : c.tl < c.L → s + 2 * c.tl < 2 ^ 64) :
    r22200 t c P up = if c.tl < c.L then .tau (.act (.ld (.sp .global) 2 1 (s + 2 * c.tl)) fun a => emT (v41 k t) (win k t) P up c.tl (tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])) (r22348 t c.F)) else r22348 t c.F := by
  unfold r22200 T22200
  rw [c_le h2 h1, br_ind]
  by_cases h : c.tl < c.L
  · have e2 : dis 64 (AluOp.apply (.add 64) [v9 k t, AluOp.apply (.add 64) [v42 k t, AluOp.apply (.mulWide 32 false) [c.tl, 2]]]) 0 = s + 2 * c.tl := by
      have := hb h
      rw [v43, a_add64] at hs
      rw [a_add64, a_add64, a_mulWide, Nat.mod_eq_of_lt (show c.tl < 2 ^ 32 by omega), dis0 (Nat.mod_lt _ (by decide))]; omega
    rw [ite_eq_right (by omega), ite_eq_left h, br_zero (w := AluOp.apply (.setp .eq 32 false) [1, 0]) (by decide)]
    generalize hF' : c.F = F' at hF
    obtain ⟨n, rfl⟩ : ∃ n, F' = n + 1 := ⟨F' - 1, by omega⟩
    generalize AluOp.apply (.add 64) [v9 k t, AluOp.apply (.add 64) [v42 k t, AluOp.apply (.mulWide 32 false) [c.tl, 2]]] = b at e2 ⊢
    have e : T22208 (t := t) (n + 1) (n + 1) c.L c.tl 1023 P up b (AluOp.apply (.neg 32) [1]) = .tau (.act (.ld (.sp .global) 2 1 (dis 64 b 0)) fun a =>
        let K := tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])
        let X := br (neU (ad (AluOp.apply (.neg 32) [1]) 1) 0) (T22238 (t := t) (n + 1) c.L (ad c.tl 1024) 1023 P up) (T22208 (t := t) (n + 1) n c.L (ad c.tl 1024) 1023 P up (AluOp.apply (.add 64) [b, 2048]) (ad (AluOp.apply (.neg 32) [1]) 1))
        br (gtU K P) (br (neU K P) (.act (.atom (.alu (.add 32)) (win k t + 1280) 1) fun a => outS (v41 k t) c.tl (ad (a.getD 0 0) up) X) X) (.act (.atom (.alu (.add 32)) (win k t + 9608) 1) fun a => outS (v41 k t) c.tl (a.getD 0 0) X)) := rfl
    have e3 (Y : Tree) : br (neU (ad (AluOp.apply (.neg 32) [1]) 1) 0) (T22238 (t := t) (n + 1) c.L (ad c.tl 1024) 1023 P up) Y = r22348 t (n + 1) := by
      rw [br_zero (by decide)]; unfold T22238; exact br_pos (by decide) _ _
    rw [e, e2]; simp only [e3, ← br_flip]; rfl
  · rw [ite_eq_left (by omega), ite_eq_right h]; rfl
theorem r22348_next (F : Nat) : (∃ K, r22348 t F = .act (.bar 2296) K) ∧ (r22348 t F).next [] = .done := ⟨⟨_, rfl⟩, rfl⟩
end

/-- The log of a score's turn. -/
def gem (k : KLaunch) (ρ c : Nat) (K : Nat → Nat) (P up i x : Nat) : List Eff :=
  if P < K i then .tick (wd c 8328) (.alu (.add 32)) 1 x :: if x < 2048 then [.put (outw k ρ x) i] else []
  else if K i = P then .tick (wd c 0) (.alu (.add 32)) 1 x :: if (x + up) % 2 ^ 32 < 2048 then [.put (outw k ρ ((x + up) % 2 ^ 32)) i] else [] else []

theorem ticks_em {ρ c P up x o : Nat} {K : Nat → Nat} (ho : o = 0 ∨ o = 8328) : ∀ {l : List Nat} {y : Nat → Nat}, ticksAt (wd c o) (l.flatMap fun i => gem k ρ c K P up i (y i)) = (l.filter fun i => decide (if o = 0 then K i = P else P < K i)).map fun i => (.alu (.add 32), 1, y i)
  | [], _ => rfl
  | i :: l, y => by
    classical
    have hne : wd c 8328 ≠ wd c 0 := fun h => by have := wd_inj h; omega
    have e : ticksAt (wd c o) ((i :: l).flatMap fun i => gem k ρ c K P up i (y i)) = ticksAt (wd c o) (gem k ρ c K P up i (y i)) ++ ticksAt (wd c o) (l.flatMap fun i => gem k ρ c K P up i (y i)) := by
      rw [List.flatMap_cons]; unfold ticksAt; exact List.filterMap_append ..
    rw [e, ticks_em (x := x) ho]
    have e2 : ticksAt (wd c o) (gem k ρ c K P up i (y i)) = if (if o = 0 then K i = P else P < K i) then [(.alu (.add 32), 1, y i)] else [] := by
      unfold gem ticksAt
      rcases ho with rfl | rfl
      · by_cases h1 : P < K i
        · rw [ite_eq_left h1]; simp only [↓reduceIte, show ¬K i = P by omega]; split <;> simp [hne]
        · rw [ite_eq_right h1]
          by_cases h2 : K i = P
          · rw [ite_eq_left h2]; simp only [↓reduceIte, h2]; split <;> simp
          · rw [ite_eq_right h2]; simp [h2]
      · by_cases h1 : P < K i
        · rw [ite_eq_left h1]; simp only [show ¬(8328 : Nat) = 0 by omega, ↓reduceIte, h1]; split <;> simp
        · rw [ite_eq_right h1]
          by_cases h2 : K i = P
          · rw [ite_eq_left h2]; simp only [show ¬(8328 : Nat) = 0 by omega, ↓reduceIte, h1]; split <;> simp [hne.symm]
          · rw [ite_eq_right h2]; simp [h1]
    rw [e2]
    by_cases hb : (if o = 0 then K i = P else P < K i)
    · rw [ite_eq_left hb, List.filter_cons_of_pos (by simpa using hb)]; rfl
    · rw [ite_eq_right hb, List.filter_cons_of_neg (by simpa using hb)]; rfl

/-- The scores of a list for each thread, as pairs. -/
def prs (S : Nat → List Nat) : Finset (Nat × Nat) := ((List.range 1024).flatMap fun q => (S q).map fun i => (q, i)).toFinset
theorem mem_prs {S : Nat → List Nat} {q i : Nat} : (q, i) ∈ prs S ↔ q < 1024 ∧ i ∈ S q := by
  unfold prs; rw [List.mem_toFinset]; simp
theorem prs_card {S : Nat → List Nat} (hS : ∀ q, (S q).Nodup) : (prs S).card = ((List.range 1024).map fun q => (S q).length).sum := by
  unfold prs
  rw [List.toFinset_card_of_nodup, List.length_flatMap]
  · simp only [List.length_map]
  · refine List.nodup_flatMap.2 ⟨fun q _ => (hS q).map fun a b h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp fun {a b} hab p h1 h2 => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, h3⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj h3).1.symm
attribute [irreducible] prs

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem gem_mem {K : Nat → Nat} {P up i x : Nat} {e : Eff} (he : e ∈ gem k ρ (blk h hρ 0) K P up i x) :
    (P < K i ∧ (e = .tick (wd (blk h hρ 0) 8328) (.alu (.add 32)) 1 x ∨ x < 2048 ∧ e = .put (outw k ρ x) i)) ∨ K i = P ∧ (e = .tick (wd (blk h hρ 0) 0) (.alu (.add 32)) 1 x ∨ (x + up) % 2 ^ 32 < 2048 ∧ e = .put (outw k ρ ((x + up) % 2 ^ 32)) i) := by
  unfold gem at he
  split at he
  · refine .inl ⟨‹_›, ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl rfl
    · split at he
      · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
      · cases he
  · split at he
    · refine .inr ⟨‹_›, ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact .inl rfl
      · split at he
        · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
        · cases he
    · cases he
theorem gem_own {K : Nat → Nat} {P up i x : Nat} {e : Eff} (he : e ∈ gem k ρ (blk h hρ 0) K P up i x) : Wordy e ∧ ∀ l ∈ e.locs, Own0 k ρ (blk h hρ 0) l := by
  rcases gem_mem h hρ he with ⟨-, rfl | ⟨hx, rfl⟩⟩ | ⟨-, rfl | ⟨hx, rfl⟩⟩
  · exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · exact ⟨outw_nodup h hρ hx, fun l hl => .inr (outw_mine h hρ hx l hl)⟩
  · exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · exact ⟨outw_nodup h hρ hx, fun l hl => .inr (outw_mine h hρ hx l hl)⟩

/-- **The emission's stores go together**: places by tickets, those at the pivot after all those above it. -/
theorem emitted {L P up : Nat} {K : Nat → Nat} {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} (hL2 : L ≤ 16384) (hf : Linear M es fin) (h1 : Holds4 M (blk h hρ 0) 8328 0) (h0 : Holds4 M (blk h hρ 0) 0 0) (hup : (num L fun i => P < K i) = up)
    (hes : ∀ q < 1024, Vs (gem k ρ (blk h hρ 0) K P up) (vis L q) (es q)) : (∀ q < 1024, ∀ q' < 1024, ∀ e ∈ es q, ∀ e' ∈ es q', Agree e e') ∧
    ∃ f : Nat → Nat, (∀ j < 2048, j < up + (num L fun i => K i = P) → f j < L ∧ (∃ q < 1024, .put (outw k ρ j) (f j) ∈ es q) ∧ if j < up then P < K (f j) else K (f j) = P) ∧
      ∀ j < up + (num L fun i => K i = P), ∀ j' < up + (num L fun i => K i = P), f j = f j' → j = j' := by
  classical
  have : ∀ q, ∃ x : Nat → Nat, q < 1024 → es q = (vis L q).flatMap fun i => gem k ρ (blk h hρ 0) K P up i (x i) := fun q => by
    by_cases hq : q < 1024
    · obtain ⟨x, _, h⟩ := hes q hq; exact ⟨x, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hq⟩
  choose x hx using this
  have cd (o : Nat) : (prs fun q => (vis L q).filter fun i => decide (if o = 0 then K i = P else P < K i)).card = num L fun i => if o = 0 then K i = P else P < K i := by
    rw [prs_card fun q => (vis_nodup L q).filter _, ← num_vis hL2]
  have cd8 : (num L fun i => if (8328 : Nat) = 0 then K i = P else P < K i) = up := (num_congr fun i _ => by rw [ite_eq_right (show ¬(8328 : Nat) = 0 by decide)]).trans hup
  have c0 := num_le L fun i => if (0 : Nat) = 0 then K i = P else P < K i
  have hupl : up ≤ 16384 := by rw [← hup]; exact (num_le _ _).trans hL2
  obtain ⟨a1, b1, d1⟩ := tickets hf h1 (prs fun q => (vis L q).filter fun i => decide (if (8328 : Nat) = 0 then K i = P else P < K i)) x (fun q => (vis L q).filter fun i => decide (if (8328 : Nat) = 0 then K i = P else P < K i))
    (fun q hq => by rw [hx q hq]; exact ticks_em (x := 0) (.inr rfl)) (fun q => (vis_nodup L q).filter _) (fun q i => mem_prs) (by rw [cd, cd8]; omega)
  obtain ⟨a0, b0, d0⟩ := tickets hf h0 (prs fun q => (vis L q).filter fun i => decide (if (0 : Nat) = 0 then K i = P else P < K i)) x (fun q => (vis L q).filter fun i => decide (if (0 : Nat) = 0 then K i = P else P < K i))
    (fun q hq => by rw [hx q hq]; exact ticks_em (x := 0) (.inl rfl)) (fun q => (vis_nodup L q).filter _) (fun q i => mem_prs) (by rw [cd]; omega)
  rw [cd, cd8] at a1 d1
  rw [cd] at a0 d0
  have mem {q : Nat} (hq : q < 1024) {e : Eff} (he : e ∈ es q) : ∃ i, ((q, i) ∈ (prs fun q => (vis L q).filter fun i => decide (if (8328 : Nat) = 0 then K i = P else P < K i)) ∧ x q i < up ∧ (e = .tick (wd (blk h hρ 0) 8328) (.alu (.add 32)) 1 (x q i) ∨ x q i < 2048 ∧ e = .put (outw k ρ (x q i)) i)) ∨
      (q, i) ∈ (prs fun q => (vis L q).filter fun i => decide (if (0 : Nat) = 0 then K i = P else P < K i)) ∧ (e = .tick (wd (blk h hρ 0) 0) (.alu (.add 32)) 1 (x q i) ∨ x q i + up < 2048 ∧ e = .put (outw k ρ (x q i + up)) i) := by
    rw [hx q hq] at he
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    rcases gem_mem h hρ he with ⟨hK, he⟩ | ⟨hK, he⟩
    · have hC := (mem_prs (S := fun q => (vis L q).filter fun i => decide (if (8328 : Nat) = 0 then K i = P else P < K i))).2 ⟨hq, List.mem_filter.2 ⟨hi, by simp [hK]⟩⟩
      exact ⟨i, .inl ⟨hC, a1 _ hC, he⟩⟩
    · have hC := (mem_prs (S := fun q => (vis L q).filter fun i => decide (if (0 : Nat) = 0 then K i = P else P < K i))).2 ⟨hq, List.mem_filter.2 ⟨hi, by simp [hK]⟩⟩
      have := a0 _ hC
      change x q i < _ at this
      rw [Nat.mod_eq_of_lt (by omega)] at he
      exact ⟨i, .inr ⟨hC, he⟩⟩
  have oo {g g' c c' : Nat} (hg : g < 2048) (hg' : g' < 2048) (hc : g = g' → c = c') : Agree (.put (outw k ρ g) c) (.put (outw k ρ g') c') := by
    by_cases he : g = g'
    · exact .inr ⟨by rw [he], hc he⟩
    · exact .inl (outw_disj h hρ hg hg' he)
  have ow {g o : Nat} {op a v c} (hg : g < 2048) : Agree (.put (outw k ρ g) c) (.tick (wd (blk h hρ 0) o) op a v) := outw_wd h hρ hg
  have tt {o : Nat} {op a v op' a' v'} : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o) op' a' v') := .inl rfl
  have tt' {o o' : Nat} {op a v op' a' v'} (ho : o + 4 ≤ o' ∨ o' + 4 ≤ o) : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o') op' a' v') := .inr (wd_disj ho)
  refine ⟨fun q hq q' hq' e he e' he' => ?_, ?_⟩
  swap
  · -- each place has a ticket's holder
    have hold : ∀ j, ∃ p : Nat × Nat, j < up + (num L fun i => K i = P) → p.1 < 1024 ∧ p.2 ∈ vis L p.1 ∧ if j < up then x p.1 p.2 = j ∧ P < K p.2 else x p.1 p.2 + up = j ∧ K p.2 = P := fun j => by
      by_cases h1 : j < up
      · obtain ⟨p, hp, hx⟩ := d1 j h1
        obtain ⟨h2, h3⟩ := mem_prs.1 (show (p.1, p.2) ∈ _ from hp)
        obtain ⟨h3, h4⟩ := List.mem_filter.1 h3
        exact ⟨p, fun _ => ⟨h2, h3, by rw [ite_eq_left h1]; exact ⟨hx, by simpa using h4⟩⟩⟩
      · by_cases h1' : j < up + num L fun i => K i = P
        · obtain ⟨p, hp, hx⟩ := d0 (j - up) (by simp only [↓reduceIte]; omega)
          obtain ⟨h2, h3⟩ := mem_prs.1 (show (p.1, p.2) ∈ _ from hp)
          obtain ⟨h3, h4⟩ := List.mem_filter.1 h3
          exact ⟨p, fun _ => ⟨h2, h3, by rw [ite_eq_right h1]; exact ⟨by omega, by simpa using h4⟩⟩⟩
        · exact ⟨(0, 0), fun h => absurd h h1'⟩
    choose p hp using hold
    refine ⟨fun j => (p j).2, fun j hj hj' => ?_, fun j hj j' hj' e => ?_⟩
    · obtain ⟨g1, g2, g3⟩ := hp j hj'
      refine ⟨((vis_mem hL2 g1).1 g2).1, ⟨_, g1, ?_⟩, by beta_reduce; split at g3 <;> [rw [ite_eq_left ‹_›]; rw [ite_eq_right ‹_›]] <;> exact g3.2⟩
      rw [hx _ g1]
      refine List.mem_flatMap.2 ⟨_, g2, ?_⟩
      unfold gem
      split at g3
      · rw [ite_eq_left g3.2, g3.1, ite_eq_left hj]; exact .tail _ (.head _)
      · rw [ite_eq_right (by omega), ite_eq_left g3.2, g3.1, Nat.mod_eq_of_lt (by omega), ite_eq_left hj]; exact .tail _ (.head _)
    · obtain ⟨g1, g2, g3⟩ := hp j hj
      obtain ⟨g1', g2', g3'⟩ := hp j' hj'
      have e' : (p j).1 = (p j').1 := by
        have g2 := ((vis_mem hL2 g1).1 g2).2; have g2' := ((vis_mem hL2 g1').1 g2').2
        rw [show (p j).2 = (p j').2 from e] at g2
        split at g2 <;> split at g2' <;> omega
      rw [e', show (p j).2 = (p j').2 from e] at g3
      split at g3 <;> split at g3' <;> omega
  obtain ⟨i, hi⟩ := mem hq he
  obtain ⟨i', hi'⟩ := mem hq' he'
  rcases hi with ⟨hC, hl, hi⟩ | ⟨hC, hi⟩ <;> rcases hi' with ⟨hC', hl', hi'⟩ | ⟨hC', hi'⟩ <;> rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
  · exact tt
  · exact (ow h2').symm
  · exact ow h2
  · exact oo h2 h2' fun e => by cases b1 _ hC _ hC' e; rfl
  · exact tt' (by omega)
  · exact (ow h2').symm
  · exact ow h2
  · exact oo h2 h2' fun e => by omega
  · exact tt' (by omega)
  · exact (ow h2').symm
  · exact ow h2
  · exact oo h2 h2' fun e => by omega
  · exact tt
  · exact (ow h2').symm
  · exact ow h2
  · exact oo h2 h2' fun e => by cases b0 _ hC _ hC' (by simp only; omega); rfl
end
end Lachesis.TopK
