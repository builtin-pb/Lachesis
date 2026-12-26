import Kernels.TopK.M6

/-! # At most 64 ties -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable {t : Thread k}
abbrev pc (x : Nat) : Nat := AluOp.apply (.popc 32) [x]
abbrev votes (v y : Nat) (X : Nat → Tree) (i j : Nat) : Tree := br (gtF v y) (br (neF v y) (X (AluOp.apply (.setp .lt 32 false) [i, j])) (X 0)) (X 1)
/-- Lane 0's store of `i` at place `x`. -/
noncomputable def lst (t : Thread k) (c x i : Nat) (X : Tree) : Tree := br (AluOp.apply (.or 1) [c, gtU x 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k t, AluOp.apply (.mulWide 32 false) [x, 4]]) 0) [i]) fun _ => X) X

theorem T1435_eq (F ab i x p : Nat) : T1435 (t := t) F ab i x p = .act (.coll 3137 (voteArg p) (voteF .ballot)) fun a => lst t (v1009 k t) (ad (ad (pc x) ab) (pc (a.getD 0 0))) i .done := by
  unfold T1435; rfl
theorem T1426_eq (F ab v i j y p : Nat) : T1426 (t := t) F ab v i j y p = .act (.coll 3127 (voteArg p) (voteF .ballot)) fun a => votes v y (fun p => T1435 (t := t) F ab j (a.getD 0 0) p) i j := by
  unfold T1426; rfl
theorem T1413_eq (F ab n i0 v0 v1 i1 : Nat) : T1413 (t := t) F ab n i0 v0 v1 i1 = br (AluOp.apply (.setp .ge 32 false) [v1057 k t, n]) (.act (.ld (.sp .shared) 8 1 (dis 32 (v1000 k t) 544)) fun a =>
    votes v0 (bits (a.getD 0 0) (1 * 32) 32) (fun p => T1426 (t := t) F ab v1 i1 (bits (a.getD 0 0) (0 * 32) 32) (bits (a.getD 0 0) (1 * 32) 32) p) i0 (bits (a.getD 0 0) (0 * 32) 32)) .done := by
  unfold T1413; rfl
theorem T1400_eq (F ab n i0 v0 v1 i1 j x p : Nat) : T1400 (t := t) F ab n i0 v0 v1 i1 j x p = .act (.coll 3102 (voteArg p) (voteF .ballot)) fun a => lst t (v1009 k t) (ad (ad (pc x) ab) (pc (a.getD 0 0))) j (T1413 (t := t) F ab n i0 v0 v1 i1) := by
  unfold T1400; rfl
theorem T1391_eq (F ab n i0 v0 v1 i1 j y p : Nat) : T1391 (t := t) F ab n i0 v0 v1 i1 j y p = .act (.coll 3092 (voteArg p) (voteF .ballot)) fun a => votes v1 y (fun p => T1400 (t := t) F ab n i0 v0 v1 i1 j (a.getD 0 0) p) i1 j := by
  unfold T1391; rfl
theorem T1380_eq (F ab n i0 v0 v1 i1 : Nat) : T1380 (t := t) F ab n i0 v0 v1 i1 = .act (.ld (.sp .shared) 8 1 (dis 32 (v1000 k t) 288)) fun a =>
    votes v0 (bits (a.getD 0 0) (1 * 32) 32) (fun p => T1391 (t := t) F ab n i0 v0 v1 i1 (bits (a.getD 0 0) (0 * 32) 32) (bits (a.getD 0 0) (1 * 32) 32) p) i0 (bits (a.getD 0 0) (0 * 32) 32) := by
  unfold T1380; rfl
end

/-- What lane `t % 32` votes on target `w` with its tie of number `o + t % 32`. -/
noncomputable def ag (hb : Nat) (V I : Nat → Nat) (o w t : Nat) : Nat := by
  classical exact voteArg (ind (Bef (Vv hb V (o + t % 32)) (Ii hb I (o + t % 32)) (V w) (I w)))
open Classical in
noncomputable def ct (hb : Nat) (V I : Nat → Nat) (o w : Nat) : Nat := ((List.range 32).filter fun q => Bef (Vv hb V (o + q)) (Ii hb I (o + q)) (V w) (I w)).length
theorem rank_64 {hb : Nat} {V I : Nat → Nat} (w : Nat) : rank 64 hb V I w = ct hb V I 0 w + ct hb V I 32 w ∧ ct hb V I 0 w ≤ 32 ∧ ct hb V I 32 w ≤ 32 := by
  classical
  refine ⟨?_, (List.length_filter_le _ _).trans (by simp), (List.length_filter_le _ _).trans (by simp)⟩
  unfold rank ct
  rw [show (64 : Nat) = 32 + 32 from rfl, List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  simp only [Nat.zero_add]; rfl
theorem ag_ballot {s w hb o tgt : Nat} {V I : Nat → Nat} : ∃ x, voteF .ballot (offers s w (ag hb V I o tgt)) = some x ∧ pc x = ct hb V I o tgt := by
  classical
  obtain ⟨x, h1, -, h3⟩ := ballot_count (s := s) (w := w) (arg := ag hb V I o tgt)
  refine ⟨x, h1, h3.trans ?_⟩
  unfold ct
  congr 1
  refine List.filter_congr fun q hq => ?_
  have hq := List.mem_range.1 hq
  simp only [ag, voteArg, show (32 * w + q) % 32 = q by omega]
  by_cases hB : Bef (Vv hb V (o + q)) (Ii hb I (o + q)) (V tgt) (I tgt) <;> simp [ind, hB]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

noncomputable def lg7 (k : KLaunch) (ρ ab hb : Nat) (V I : Nat → Nat) (q : Nat) : List Eff :=
  (if q % 32 = 0 ∧ rank 64 hb V I (q / 32) + ab < 2048 then [.put (outw k ρ (rank 64 hb V I (q / 32) + ab)) (I (q / 32))] else []) ++
    if q % 32 = 0 ∧ q / 32 + 32 < hb ∧ rank 64 hb V I (q / 32 + 32) + ab < 2048 then [.put (outw k ρ (rank 64 hb V I (q / 32 + 32) + ab)) (I (q / 32 + 32))] else []

theorem lg7_mem {ab hb q : Nat} {V I : Nat → Nat} {e : Eff} (hq : q < 1024) (hhb : 32 < hb) (he : e ∈ lg7 k ρ ab hb V I q) : ∃ w < hb, rank 64 hb V I w + ab < 2048 ∧ e = .put (outw k ρ (rank 64 hb V I w + ab)) (I w) := by
  unfold lg7 at he
  rcases List.mem_append.1 he with he | he <;> split at he
  · rename_i hc; exact ⟨_, by omega, hc.2, List.mem_singleton.1 he⟩
  · cases he
  · rename_i hc; exact ⟨_, hc.2.1, hc.2.2, List.mem_singleton.1 he⟩
  · cases he

theorem adr1032 {q : Nat} (hq : q < 1024) : dis 32 (v1000 k (th h (blk h hρ 0) q)) 288 = 1280 + (288 + 8 * (q / 32)) ∧ dis 32 (v1000 k (th h (blk h hρ 0) q)) 544 = 1280 + (288 + 8 * (q / 32 + 32)) := by
  simp only [v1000, v418, v50, v417, warp48 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show ((0 + 1280 + q / 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + q / 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 8 * (q / 32) by omega]
  exact ⟨(disp (j := 288) (by omega)).trans (by omega), (disp (j := 544) (by omega)).trans (by omega)⟩
theorem adr1020 {q : Nat} (hq : q < 1024) : dis 32 (v996 k (th h (blk h hρ 0) q)) 288 = 1280 + (288 + 8 * (q % 32)) ∧ dis 32 (v996 k (th h (blk h hρ 0) q)) 544 = 1280 + (288 + 8 * (32 + q % 32)) := by
  simp only [v996, v421, v50, v419, lane47 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show ((0 + 1280 + q % 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + q % 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 8 * (q % 32) by omega]
  exact ⟨(disp (j := 288) (by omega)).trans (by omega), (disp (j := 544) (by omega)).trans (by omega)⟩
omit h hρ in
theorem or32 {x : Nat} (hx : x < 32) : AluOp.apply (.or 32) [x, 32] = x + 32 := by
  revert x; decide +kernel
theorem s1019 {q : Nat} (hq : q < 1024) : v1019 k (th h (blk h hρ 0) q) = q % 32 + 32 ∧ v1057 k (th h (blk h hρ 0) q) = q / 32 + 32 := by
  rw [v1019, v1057, lane47 h hρ hq, warp48 h hρ hq]; exact ⟨or32 (by omega), or32 (by omega)⟩

set_option maxRecDepth 10000 in
/-- **At most 64 ties**: every warp counts for two. -/
theorem mid6_64 {n F B ab hb : Nat} {M : Mem} {Ts : Nat → Tree} {I V : Nat → Nat} (hlo : 32 < hb) (hhb : hb ≤ 64) (hab : ab ≤ 2047) (htot : 2048 ≤ ab + hb) (hlen : 2048 ≤ len k ρ) (hM : Tied k d ρ (blk h hρ 0) ab hb I V M) (hT : ∀ q < 1024, Ts q = few64 (t := th h (blk h hρ 0) q) F ab hb) : Solo h hρ (B + 46) (n + 1) 5 M Ts := by
  classical
  obtain ⟨f, hL, hT'⟩ := hM.lead
  refine Solo.phase h hρ (R := fun _ l => ∃ g < 2048, l ∈ outw k ρ g) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg7 k ρ ab hb V I q ∧ T = .done) hM.toMid (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => .inl ⟨fun q hq => (hP q hq).2, ?_⟩
  · rw [hT q hq]
    have hR : ∀ g < 2048, ∀ l ∈ outw k ρ g, ∃ g < 2048, l ∈ outw k ρ g := fun g hg l hl => ⟨g, hg, hl⟩
    have fv {v y i j : Nat} {X : Nat → Tree} (hX : ∀ p, Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun _ => False) [] (0 + 1024 * 0) 0 (X p)) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun _ => False) [] (0 + 1024 * 0) 0 (votes v y X i j) :=
      Free.br' (fun _ => Free.br' (fun _ => hX _) fun _ => hX _) fun _ => hX _
    have f1413 (n i0 v0 v1 i1 : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun _ => False) [] (0 + 1024 * 0) 0 (T1413 (t := th h (blk h hρ 0) q) F ab n i0 v0 v1 i1) := by
      rw [T1413_eq]
      refine Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => fv fun p => ?_⟩)) fun _ => trivial
      rw [T1426_eq]
      refine .inr (.inl ⟨trivial, fun _ _ => fv fun p => ?_⟩)
      rw [T1435_eq]
      exact .inr (.inl ⟨trivial, fun _ _ => Free.last h hρ hR trivial⟩)
    have f1380 (n i0 v0 v1 i1 : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ g < 2048, l ∈ outw k ρ g) (fun _ => False) [] (0 + 1024 * 0) 0 (T1380 (t := th h (blk h hρ 0) q) F ab n i0 v0 v1 i1) := by
      rw [T1380_eq]
      refine .inr (.inl ⟨trivial, fun _ _ => fv fun p => ?_⟩)
      rw [T1391_eq]
      refine .inr (.inl ⟨trivial, fun _ _ => fv fun p => ?_⟩)
      rw [T1400_eq]
      exact .inr (.inl ⟨trivial, fun _ _ => Free.last h hρ hR (f1413 _ _ _ _ _)⟩)
    exact .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => f1380 _ _ _ _ _⟩)) fun _ => f1380 _ _ _ _ _⟩)
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hmin : AluOp.apply (.min 32 false) [hb, 2048] = hb := by rw [min_eq h hρ (by omega) (by omega)]; omega
    have hw' : w < hb := by omega
    let rd' : Nat → Loc → Prop := fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 5 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ g < 2048, l ∈ outw k ρ g
    have rd_ {q' : Nat} {es : List Eff} (hes : ∀ y ∈ es, ∃ g < 2048, ∃ v, y = .put (outw k ρ g) v) {j : Nat} (l : Loc) (hl : l ∈ wd (blk h hρ 0) (288 + 8 * j) ∨ l ∈ wd (blk h hρ 0) (288 + 8 * j + 4)) : rd' q' l ∧ ∀ y ∈ es, l ∉ y.locs := by
      have hl' : ∃ o, l ∈ wd (blk h hρ 0) o := hl.elim (⟨_, ·⟩) (⟨_, ·⟩)
      obtain ⟨o, hl'⟩ := hl'
      exact ⟨⟨rd0_own h (wd_own hl'), fun _ _ => id, id, by simp, fun _ _ _ ⟨g, hg, hl2⟩ => outw_wd h hρ hg l hl2 hl'⟩, fun y hy hl2 => by obtain ⟨g, hg, v, rfl⟩ := hes y hy; exact outw_wd h hρ hg l hl2 hl'⟩
    have hVv (q : Nat) : Num (Vv hb V q) ∧ Ii hb I q < 2 ^ 32 := by
      unfold Vv Ii; split
      · exact ⟨hM.num q ‹_›, by have := (hM.small q ‹_›).1; omega⟩
      · exact ⟨num_pad, by decide⟩
    have hvote {q' o tgt : Nat} (ht : tgt < hb) (X : Nat → Tree) : votes (Vv hb V (o + q' % 32)) (V tgt) X (Ii hb I (o + q' % 32)) (I tgt) = X (ind (Bef (Vv hb V (o + q' % 32)) (Ii hb I (o + q' % 32)) (V tgt) (I tgt))) :=
      vote_tree X (hVv _).1 (hM.num _ ht) (hVv _).2 (by have := (hM.small _ ht).1; omega)
    have hag {q' o tgt : Nat} : voteArg (ind (Bef (Vv hb V (o + q' % 32)) (Ii hb I (o + q' % 32)) (V tgt) (I tgt))) = ag hb V I o tgt q' := rfl
    let N (q' : Nat) : Tree := T1413 (t := th h (blk h hρ 0) q') F ab hb (Ii hb I (0 + q' % 32)) (Vv hb V (0 + q' % 32)) (Vv hb V (32 + q' % 32)) (Ii hb I (32 + q' % 32))
    let K1 (q' : Nat) (a : List Nat) : Tree := votes (Vv hb V (32 + q' % 32)) (V w) (fun p => T1400 (t := th h (blk h hρ 0) q') F ab hb (Ii hb I (0 + q' % 32)) (Vv hb V (0 + q' % 32)) (Vv hb V (32 + q' % 32)) (Ii hb I (32 + q' % 32)) (I w) (a.getD 0 0) p) (Ii hb I (32 + q' % 32)) (I w)
    have hdiv {q : Nat} (hq : q < 32) : (32 * w + q) / 32 = w := by omega
    have hpc {tgt x1 x2 : Nat} (h1 : pc x1 = ct hb V I 0 tgt) (h2 : pc x2 = ct hb V I 32 tgt) : ad (ad (pc x1) ab) (pc x2) = rank 64 hb V I tgt + ab := by
      obtain ⟨r1, r2, r3⟩ := rank_64 (hb := hb) (V := V) (I := I) tgt
      rw [h1, h2, ad_eq (x := ct hb V I 0 tgt) (by omega), ad_eq (by omega)]; omega
    have hr64 (tgt : Nat) : rank 64 hb V I tgt ≤ 64 := by have := rank_64 (hb := hb) (V := V) (I := I) tgt; omega
    have h1046 {q' : Nat} (hq' : q' < 1024) : v1009 k (th h (blk h hρ 0) q') = ind (¬q' % 32 = 0) ∧ v1009 k (th h (blk h hρ 0) q') = ind (¬q' % 32 = 0) := by
      rw [v1009, lane47 h hρ hq', a_ne]; unfold ind; constructor <;> congr 1 <;> simp <;> omega
    let l1 (q' : Nat) : List Eff := if q' % 32 = 0 ∧ rank 64 hb V I w + ab < 2048 then [.put (outw k ρ (rank 64 hb V I w + ab)) (I w)] else []
    have hl1 (q' : Nat) : ∀ y ∈ l1 q', ∃ g < 2048, ∃ v, y = .put (outw k ρ g) v := by
      intro y hy
      simp only [l1] at hy
      split at hy
      · rename_i hc; exact ⟨_, hc.2, _, List.mem_singleton.1 hy⟩
      · cases hy
    obtain ⟨x1, b1, c1⟩ := ag_ballot (s := 3092) (w := w) (hb := hb) (o := 0) (tgt := w) (V := V) (I := I)
    obtain ⟨x2, b2, c2⟩ := ag_ballot (s := 3102) (w := w) (hb := hb) (o := 32) (tgt := w) (V := V) (I := I)
    have hsm := (hM.small w hw')
    refine .run (n := B + 45) (fun q es T => es = [] ∧ T = .act (.coll 3092 (ag hb V I 0 w (32 * w + q)) (voteF .ballot)) (K1 (32 * w + q))) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq)]; unfold few64
      have hq1 := hq0 hq
      have hqw := hdiv hq
      generalize 32 * w + q = q' at *
      have hj : q' % 32 < hb := by omega
      have hs := hM.small _ hj
      have e0 : Vv hb V (0 + q' % 32) = V (q' % 32) ∧ Ii hb I (0 + q' % 32) = I (q' % 32) := by unfold Vv Ii; rw [Nat.zero_add, ite_eq_left hj, ite_eq_left hj]; exact ⟨rfl, rfl⟩
      refine Lw.ldS8 h hρ (n := B + 44) (adr1020 h hρ hq1).1 (by omega) (by omega) (hM.idx _ hj).1 (hM.idx _ hj).2 (by omega) hs.2 (rd_ (by simp)) fun a e1 e2 => ?_
      rw [e1, e2, hmin, (s1019 h hρ hq1).1, c_geu h hρ (by omega) (by omega), ← e0.1, ← e0.2]
      have go : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' (fun es T => es = [] ∧ T = .act (.coll 3092 (ag hb V I 0 w q') (voteF .ballot)) (K1 q')) (B + 43) [] (T1380 (t := th h (blk h hρ 0) q') F ab hb (Ii hb I (0 + q' % 32)) (Vv hb V (0 + q' % 32)) (Vv hb V (32 + q' % 32)) (Ii hb I (32 + q' % 32))) := by
        rw [T1380_eq]
        refine Lw.ldS8 h hρ (n := B + 42) (adr1032 h hρ hq1).1 (by omega) (by omega) (by rw [hqw]; exact (hM.idx w hw').1) (by rw [hqw]; exact (hM.idx w hw').2) (by omega) hsm.2 (rd_ (by simp)) fun a e1 e2 => ?_
        rw [e1, e2, hvote hw', T1391_eq, hag]
        exact .stop ⟨rfl, rfl⟩ rfl
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · replace hc := ind_eq.1 hc
        have hj2 : 32 + q' % 32 < hb := by omega
        have hs2 := hM.small _ hj2
        refine Lw.ldS8 h hρ (n := B + 43) (adr1020 h hρ hq1).2 (by omega) (by omega) (hM.idx _ hj2).1 (hM.idx _ hj2).2 (by omega) hs2.2 (rd_ (by simp)) fun a e1 e2 => ?_
        have e3 : Vv hb V (32 + q' % 32) = V (32 + q' % 32) ∧ Ii hb I (32 + q' % 32) = I (32 + q' % 32) := by unfold Vv Ii; rw [ite_eq_left hj2, ite_eq_left hj2]; exact ⟨rfl, rfl⟩
        rw [e1, e2, ← e3.1, ← e3.2]; exact go
      · replace hc := ind_ne.1 hc
        have hj2 : ¬32 + q' % 32 < hb := by omega
        have e3 : Vv hb V (32 + q' % 32) = 4286578688 ∧ Ii hb I (32 + q' % 32) = 4294967295 := by unfold Vv Ii; rw [ite_eq_right hj2, ite_eq_right hj2]; exact ⟨rfl, rfl⟩
        rw [← e3.1, ← e3.2]; exact go.mono (by omega)
    refine .coll (n := B + 44) (s := 3092) (arg := ag hb V I 0 w) (f := fun _ => voteF .ballot) (K := K1) (x := fun _ => x1) (fun q hq => (hP q hq).2) (fun q hq => b1) fun T1 h1 => ?_
    let K2 (q' : Nat) (a : List Nat) : Tree := lst (th h (blk h hρ 0) q') (v1009 k (th h (blk h hρ 0) q')) (ad (ad (pc x1) ab) (pc (a.getD 0 0))) (I w) (N q')
    refine .coll (n := B + 43) (s := 3102) (arg := ag hb V I 32 w) (f := fun _ => voteF .ballot) (K := K2) (x := fun _ => x2) (fun q hq => ?_) (fun q hq => b2) fun T2 h2 => ?_
    · rw [h1 q hq]; simp only [K1]
      rw [hvote hw', T1400_eq, hag]; rfl
    -- the first store
    have store {q' n : Nat} {Q : List Eff → Tree → Prop} (hq1 : q' < 1024) (hX : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' Q n (l1 q') (N q')) :
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' Q (n + 1) [] (K2 q' [x2]) := by
      simp only [K2, List.getD_cons_zero, hpc c1 c2]
      have := hr64 w
      exact Lw.last h hρ (n := n) (es := []) hq1 (h1046 hq1).1 (by omega) (by omega) hX
    by_cases h32 : w + 32 < hb
    · obtain ⟨x3, b3, c3⟩ := ag_ballot (s := 3127) (w := w) (hb := hb) (o := 0) (tgt := w + 32) (V := V) (I := I)
      obtain ⟨x4, b4, c4⟩ := ag_ballot (s := 3137) (w := w) (hb := hb) (o := 32) (tgt := w + 32) (V := V) (I := I)
      have hsm2 := (hM.small _ h32)
      let K3 (q' : Nat) (a : List Nat) : Tree := votes (Vv hb V (32 + q' % 32)) (V (w + 32)) (fun p => T1435 (t := th h (blk h hρ 0) q') F ab (I (w + 32)) (a.getD 0 0) p) (Ii hb I (32 + q' % 32)) (I (w + 32))
      refine .run (n := B + 42) (fun q es T => es = l1 (32 * w + q) ∧ T = .act (.coll 3127 (ag hb V I 0 (w + 32) (32 * w + q)) (voteF .ballot)) (K3 (32 * w + q))) (fun q hq => ?_) fun es2 T3 hP3 => ?_
      · rw [h2 q hq, (hP q hq).1]
        have hq1 := hq0 hq
        have hqw := hdiv hq
        generalize 32 * w + q = q' at *
        refine store (n := B + 41) hq1 ?_
        simp only [N]
        rw [T1413_eq, (s1019 h hρ hq1).2, hqw, c_geu h hρ (by omega) (by omega), br_zero (ind_eq.2 (by omega))]
        refine Lw.ldS8 h hρ (n := B + 40) (adr1032 h hρ hq1).2 (by omega) (by omega) (by rw [hqw]; exact (hM.idx _ h32).1) (by rw [hqw]; exact (hM.idx _ h32).2) (by omega) hsm2.2 (rd_ (hl1 q')) fun a e1 e2 => ?_
        rw [e1, e2, hvote h32, T1426_eq, hag]
        exact .stop ⟨rfl, rfl⟩ rfl
      refine .coll (n := B + 41) (s := 3127) (arg := ag hb V I 0 (w + 32)) (f := fun _ => voteF .ballot) (K := K3) (x := fun _ => x3) (fun q hq => (hP3 q hq).2) (fun q hq => b3) fun T4 h4 => ?_
      let K4 (q' : Nat) (a : List Nat) : Tree := lst (th h (blk h hρ 0) q') (v1009 k (th h (blk h hρ 0) q')) (ad (ad (pc x3) ab) (pc (a.getD 0 0))) (I (w + 32)) .done
      refine .coll (n := B + 40) (s := 3137) (arg := ag hb V I 32 (w + 32)) (f := fun _ => voteF .ballot) (K := K4) (x := fun _ => x4) (fun q hq => ?_) (fun q hq => b4) fun T5 h5 => ?_
      · rw [h4 q hq]; simp only [K3]
        rw [hvote h32, T1435_eq, hag]; rfl
      refine Ww.lanes (P := fun q es T => es = lg7 k ρ ab hb V I q ∧ T = .done) (n := B + 39) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; trivial
      rw [h5 q hq, (hP3 q hq).1]
      have hq1 := hq0 hq
      have hqw := hdiv hq
      generalize 32 * w + q = q' at *
      have := hr64 (w + 32)
      simp only [K4, List.getD_cons_zero, hpc c3 c4]
      refine (Lw.last h hρ (n := 0) hq1 (h1046 hq1).2 (by omega) (by omega) (.stop (T := .done) ⟨?_, rfl⟩ trivial)).mono (by omega)
      unfold lg7; rw [hqw]; simp only [l1, h32, true_and]
    · refine Ww.lanes (P := fun q es T => es = lg7 k ρ ab hb V I q ∧ T = .done) (n := B + 42) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; trivial
      rw [h2 q hq, (hP q hq).1]
      have hq1 := hq0 hq
      have hqw := hdiv hq
      generalize 32 * w + q = q' at *
      refine store (n := B + 41) hq1 ?_
      simp only [N]
      rw [T1413_eq, (s1019 h hρ hq1).2, hqw, c_geu h hρ (by omega) (by omega), br_pos (ind_ne.2 (by omega))]
      refine .stop (T := .done) ⟨?_, rfl⟩ trivial
      unfold lg7; rw [hqw]; simp [l1, h32]
  · rw [hP.1]
    intro e he
    obtain ⟨w, _, hw2, rfl⟩ := lg7_mem h hρ hq hlo he
    exact ⟨outw_nodup h hρ hw2, fun l hl => .inr (outw_mine h hρ hw2 l hl)⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨w, hw, hw2, rfl⟩ := lg7_mem h hρ hq hlo hx
      obtain ⟨w', hw', hw2', rfl⟩ := lg7_mem h hρ hq' hlo hy
      by_cases e : w = w'
      · subst e; exact .inr ⟨rfl, rfl⟩
      · exact .inl (outw_disj h hρ hw2 hw2' fun e' => e (rank_inj (V := V) hhb hT'.inj hw hw' (by omega)))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine hL.ranked hhb (by omega) htot hlen (by have := (len_le h hρ).2.1; omega) hT' hM.num (fun i hi j hj => (hM.sign i hi j hj).1) (fun i hi l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) fun w hw h2 j l hl => ?_
    · rw [(hP q hq).1] at hx
      obtain ⟨w, _, hw2, rfl⟩ := lg7_mem h hρ hq hlo hx
      exact outw_disj h hρ (by omega) hw2 (by omega) l hl hl'
    · have at_ (w1 : Nat) (h1 : w1 < 32) (h3 : .put (outw k ρ (rank 64 hb V I w + ab)) (I w) ∈ lg7 k ρ ab hb V I (32 * w1)) : M' l = .num (I w / 256 ^ j % 256) := hput (32 * w1) (by omega) _ _ (by rw [(hP _ (by omega)).1]; exact h3) j l hl
      rcases Nat.lt_or_ge w 32 with h3 | h3
      · refine at_ w h3 (List.mem_append_left _ ?_)
        rw [show 32 * w / 32 = w by omega, ite_eq_left ⟨by omega, h2⟩]; exact .head _
      · refine at_ (w - 32) (by omega) (List.mem_append_right _ ?_)
        rw [show 32 * (w - 32) / 32 + 32 = w by omega, ite_eq_left ⟨by omega, hw, h2⟩]; exact .head _
end
end Lachesis.TopK
