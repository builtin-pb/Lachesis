import Kernels.TopK.M5d
import Kernels.TopK.Order

/-! # A few ties, ranked by ballots -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- Tie `q`'s value and index; beyond the last, one that comes before none. -/
def Vv (n : Nat) (V : Nat → Nat) (q : Nat) : Nat := if q < n then V q else 4286578688
def Ii (n : Nat) (I : Nat → Nat) (q : Nat) : Nat := if q < n then I q else 4294967295
open Classical in
/-- How many of the first `N` come before tie `w`. -/
noncomputable def rank (N n : Nat) (V I : Nat → Nat) (w : Nat) : Nat := ((List.range N).filter fun q => Bef (Vv n V q) (Ii n I q) (V w) (I w)).length

theorem rank_lt {N n : Nat} {V I : Nat → Nat} (hn : n ≤ N) {w w' : Nat} (hw : w < n) (hw' : w' < n) (hb : Bef (V w) (I w) (V w') (I w')) : rank N n V I w < rank N n V I w' := by
  classical
  unfold rank
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2 ⟨w, ?_, ?_⟩)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq ⊢
    exact ⟨hq.1, hq.2.trans hb⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, by unfold Vv Ii; rw [ite_eq_left hw, ite_eq_left hw]; exact hb⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, not_and]
    intro _; unfold Vv Ii; rw [ite_eq_left hw, ite_eq_left hw]; exact Bef.irrefl
theorem rank_inj {N n : Nat} {V I : Nat → Nat} (hn : n ≤ N) (hI : ∀ j < n, ∀ j' < n, I j = I j' → j = j') {w w' : Nat} (hw : w < n) (hw' : w' < n) (h : rank N n V I w = rank N n V I w') : w = w' := by
  by_contra hne
  rcases Bef.total (x := V w) (y := V w') (fun e => hne (hI w hw w' hw' e)) with hb | hb
  · have := rank_lt hn hw hw' hb; omega
  · have := rank_lt hn hw' hw hb; omega

/-- A tie comes before fewer than all: the numbers behind the last come before none. -/
theorem rank_max {N n : Nat} {V I : Nat → Nat} (hI : ∀ j < n, I j < 2 ^ 32 - 1) {w : Nat} (hw : w < n) : rank N n V I w < n := by
  classical
  have hp : pl 4286578688 = ⊥ := by
    rw [show 4286578688 = 65408 * 65536 from rfl, num32 (by decide) (by decide), wt, ite_eq_left (by decide), ite_eq_left (by decide)]
  unfold rank
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine (Finset.card_lt_card (t := Finset.range n) ⟨fun q hq => ?_, fun h => ?_⟩).trans_eq (Finset.card_range n)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    refine Finset.mem_range.2 (Classical.byContradiction fun hn => ?_)
    have := hq.2
    unfold Vv Ii at this; rw [ite_eq_right hn, ite_eq_right hn, Bef, hp] at this
    rcases this with h | ⟨_, h⟩
    · exact not_lt_bot h
    · have := hI w hw; omega
  · have := h (Finset.mem_range.2 hw)
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at this
    have := this.2; unfold Vv Ii at this; rw [ite_eq_left hw, ite_eq_left hw] at this; exact Bef.irrefl this

/-- **Ties stored at their ranks** fill the places that are left, as many as there are, with the best of them. -/
theorem Lead.ranked {ρ N ab hb : Nat} {f I V : Nat → Nat} {M M' : Mem} (hN : hb ≤ N) (hab : ab ≤ 2048) (htot : 2048 ≤ ab + hb) (hlen : 2048 ≤ len k ρ) (hs : len k ρ < 2 ^ 32) (hL : Lead k d ρ ab f M) (hT : Ties k d ρ ab hb f I V)
    (num : ∀ j < hb, Num (V j)) (sgn : ∀ j < hb, ∀ j' < hb, sco k d ρ (I j) < 32768 → sco k d ρ (I j') < 32768) (keep : ∀ i < ab, ∀ l ∈ outw k ρ i, M' l = M l)
    (word : ∀ w < hb, rank N hb V I w + ab < 2048 → M'.Has (outw k ρ (rank N hb V I w + ab)) (I w)) : Won k d ρ M' := by
  have hI1 : ∀ j < hb, I j < 2 ^ 32 - 1 := fun j hj => by have := hT.lt j hj; omega
  have hmax {w : Nat} (hw : w < hb) := rank_max (N := N) (V := V) hI1 hw
  have hall : (Finset.range hb).image (rank N hb V I) = Finset.range hb := Finset.eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 (hmax (Finset.mem_range.1 hw))) (by
    rw [Finset.card_image_of_injOn fun a ha b hb e => rank_inj hN hT.inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e])
  have : ∀ r < hb, ∃ w < hb, rank N hb V I w = r := fun r hr => by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (hall ▸ Finset.mem_range.2 hr); exact ⟨w, Finset.mem_range.1 hw, e⟩
  choose! P hP hR using this
  have key := hL.extend (m := 2048 - ab) (P := P) hT keep (fun j hj => hP j (by omega)) (fun i hi j hj e => by rw [← hR i (by omega), ← hR j (by omega), e])
    (fun j hj => by have := word (P j) (hP j (by omega)); rw [hR j (by omega)] at this; rw [Nat.add_comm]; exact this (by omega)) fun j hj j' hj' hn => ?_
  · rw [show ab + (2048 - ab) = 2048 by omega] at key; exact key.won hlen
  -- one left out has a greater rank
  have hpj := hP j (by omega)
  have h1 : rank N hb V I (P j) < rank N hb V I j' := by
    rw [hR j (by omega)]
    by_contra h; exact hn (rank N hb V I j') (by omega) (rank_inj hN hT.inj (hP _ (hmax hj')) hj' (hR _ (hmax hj')))
  have hb' : Bef (V (P j)) (I (P j)) (V j') (I j') := (Bef.total (x := V (P j)) (y := V j') fun e => by rw [hT.inj _ hpj _ hj' e] at h1; omega).resolve_right fun h => by have := rank_lt hN hj' hpj h; omega
  have n1 := num _ hpj; have n2 := num _ hj'
  rw [hT.val _ hpj] at hb' n1; rw [hT.val _ hj'] at hb' n2
  rcases hb' with h | ⟨h, -⟩
  · exact (ek_lt_of_pl (sco_lt _ _ _ _) (sco_lt _ _ _ _) n1 n2 h).le
  · exact (ek_eq_of_pl (sco_lt _ _ _ _) (sco_lt _ _ _ _) n1 n2 h ⟨sgn _ hpj _ hj', sgn _ hj' _ hpj⟩).ge

theorem num_pad : Num 4286578688 := ⟨by decide, by decide⟩

/-- The vote of one tie against another. -/
theorem vote_tree {v i y j : Nat} (X : Nat → Tree) (hv : Num v) (hy : Num y) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) [Decidable (Bef v i y j)] :
    br (gtF v y) (br (neF v y) (X (AluOp.apply (.setp .lt 32 false) [i, j])) (X 0)) (X 1) = X (ind (Bef v i y j)) := by
  rw [gtF_eq hv hy, neF_eq hv hy, a_ltu, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, br_ind, br_ind]
  by_cases h1 : pl y < pl v
  · rw [ite_eq_left h1]; unfold ind; rw [ite_eq_left (.inl h1)]
  · rw [ite_eq_right h1]
    by_cases h2 : pl v = pl y
    · rw [ite_eq_right (not_not.2 h2)]; congr 1; unfold ind; congr 1; simp only [Bef, h2, lt_irrefl, true_and, false_or]
    · rw [ite_eq_left h2]; unfold ind; rw [ite_eq_right fun h => h.elim h1 fun h => h2 h.1]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff}
include h hρ

/-- A pair of words is loaded as one. -/
theorem Lw.ldS8 {a o x y : Nat} {K : List Nat → Tree} (ha : a = 1280 + o) (h2 : o + 8 ≤ 156416) (h4 : o % 8 = 0) (hx : Holds4 M (blk h hρ 0) o x) (hy : Holds4 M (blk h hρ 0) (o + 4) y) (hx' : x < 2 ^ 32) (hy' : y < 2 ^ 32)
    (hr : ∀ l, l ∈ wd (blk h hρ 0) o ∨ l ∈ wd (blk h hρ 0) (o + 4) → rd q l ∧ ∀ y ∈ es, l ∉ y.locs) (hK : ∀ a : List Nat, bits (a.getD 0 0) (0 * 32) 32 = x → bits (a.getD 0 0) (1 * 32) 32 = y → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (K a)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.ld (.sp .shared) 8 1 a) K) := by
  have he := h.elems_sr (th h (blk h hρ 0) q) (w := 8) (m := 1) (a := a) (o := o) (by rw [win0 h _ (rk0 h hρ), ha]; omega) (by omega) (by decide) (by omega) (by decide)
  refine .ld he (vs := [x + 2 ^ 32 * y]) ?_ (fun fp hf l hl => ?_) (hK _ ?_ ?_)
  · have e0 := hx 0 (by omega); have e1 := hx 1 (by omega); have e2 := hx 2 (by omega); have e3 := hx 3 (by omega)
    have f0 := hy 0 (by omega); have f1 := hy 1 (by omega); have f2 := hy 2 (by omega); have f3 := hy 3 (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at e0 e1 e2 e3 f0 f1 f2 f3
    simp only [show List.range 1 = [0] from rfl, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Mem.word, Nat.zero_mul, Nat.add_zero,
      show ((th h (blk h hρ 0) q).1 : Nat) = blk h hρ 0 from rfl, e0, e1, e2, e3, f0, f1, f2, f3, Cell.get]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.foldr_cons, List.foldr_nil, Option.some.injEq, List.cons.injEq, and_true]
    norm_num; omega
  · simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have hj := List.mem_range.1 hj
    refine hr _ ?_
    by_cases h' : j < 4
    · exact .inl (wd_mem.2 ⟨j, h', by rw [show o + 0 * 8 + j = o + j by omega]; rfl⟩)
    · exact .inr (wd_mem.2 ⟨j - 4, by omega, by rw [show o + 0 * 8 + j = o + 4 + (j - 4) by omega]; rfl⟩)
  · simp only [List.getD_cons_zero, bits]; omega
  · simp only [List.getD_cons_zero, bits]; omega

/-! ## The trees -/

omit h hρ in
theorem T1354_eq {t : Thread k} (F ab i p : Nat) : T1354 (t := t) F ab i p = .act (.coll 3056 (voteArg p) (voteF .ballot)) fun a =>
    br (AluOp.apply (.or 1) [v1009 k t, gtU (ad (AluOp.apply (.popc 32) [a.getD 0 0]) ab) 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k t, AluOp.apply (.mulWide 32 false) [ad (AluOp.apply (.popc 32) [a.getD 0 0]) ab, 4]]) 0) [i]) fun _ => .done) .done := by
  unfold T1354; rfl
omit h hρ in
theorem T1343_eq {t : Thread k} (F ab v i : Nat) : T1343 (t := t) F ab v i = .act (.ld (.sp .shared) 8 1 (dis 32 (v1000 k t) 288)) fun a =>
    br (gtF v (bits (a.getD 0 0) (1 * 32) 32)) (br (neF v (bits (a.getD 0 0) (1 * 32) 32)) (T1354 (t := t) F ab (bits (a.getD 0 0) (0 * 32) 32) (AluOp.apply (.setp .lt 32 false) [i, bits (a.getD 0 0) (0 * 32) 32])) (T1354 (t := t) F ab (bits (a.getD 0 0) (0 * 32) 32) 0)) (T1354 (t := t) F ab (bits (a.getD 0 0) (0 * 32) 32) 1) := by
  unfold T1343; rfl

theorem adr996 {q : Nat} (hq : q < 1024) : dis 32 (v996 k (th h (blk h hρ 0) q)) 288 = 1280 + (288 + 8 * (q % 32)) := by
  simp only [v996, v421, v50, v419, lane47 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show ((0 + 1280 + q % 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + q % 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 8 * (q % 32) by omega]
  exact (disp (j := 288) (by omega)).trans (by omega)
theorem adr1000 {q : Nat} (hq : q < 1024) : dis 32 (v1000 k (th h (blk h hρ 0) q)) 288 = 1280 + (288 + 8 * (q / 32)) := by
  simp only [v1000, v418, v50, v417, warp48 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show ((0 + 1280 + q / 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + q / 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 8 * (q / 32) by omega]
  exact (disp (j := 288) (by omega)).trans (by omega)

/-- What a thread of warp `w` stores: lane 0 its tie's index, at its rank. -/
noncomputable def lg6 (k : KLaunch) (ρ N ab n : Nat) (V I : Nat → Nat) (q : Nat) : List Eff :=
  if q % 32 = 0 ∧ q / 32 < n ∧ rank N n V I (q / 32) + ab < 2048 then [.put (outw k ρ (rank N n V I (q / 32) + ab)) (I (q / 32))] else []

theorem lg6_ok {N ab hb : Nat} {V I : Nat → Nat} {es : Nat → List Eff} (hN : hb ≤ N) (hI : ∀ j < hb, ∀ j' < hb, I j = I j' → j = j') (hes : ∀ q < 1024, es q = lg6 k ρ N ab hb V I q) :
    (∀ q < 1024, ∀ e ∈ es q, Wordy e ∧ ∀ l ∈ e.locs, Own0 k ρ (blk h hρ 0) l) ∧ ∀ q < 1024, ∀ q' < 1024, ∀ e ∈ es q, ∀ e' ∈ es q', Agree e e' := by
  refine ⟨fun q hq e he => ?_, fun q hq q' hq' e he e' he' => ?_⟩
  · rw [hes q hq, lg6] at he
    split at he
    · rename_i hc
      rw [List.mem_singleton.1 he]
      exact ⟨outw_nodup h hρ hc.2.2, fun l hl => .inr (outw_mine h hρ hc.2.2 l hl)⟩
    · cases he
  · rw [hes q hq, lg6] at he
    rw [hes q' hq', lg6] at he'
    split at he
    · split at he'
      · rename_i hc hc'
        rw [List.mem_singleton.1 he, List.mem_singleton.1 he']
        by_cases e : q / 32 = q' / 32
        · rw [e]; exact .inr ⟨rfl, rfl⟩
        · refine .inl (outw_disj h hρ hc.2.2 hc'.2.2 fun e' => e (rank_inj (V := V) hN hI hc.2.1 hc'.2.1 (by omega)))
      · cases he'
    · cases he

/-- The way for at most 32 ties; for at most 64. -/
noncomputable def few32 {t : Thread k} (F ab hb : Nat) : Tree := by
  exact br (AluOp.apply (.setp .ge 32 false) [v48 k t, AluOp.apply (.min 32 false) [hb, 2048]])
    (br (leU hb (v47 k t)) (.act (.ld (.sp .shared) 8 1 (dis 32 (v996 k t) 288)) fun a => T1343 (t := t) F ab (bits (a.getD 0 0) (1 * 32) 32) (bits (a.getD 0 0) (0 * 32) 32)) (T1343 (t := t) F ab 4286578688 4294967295)) .done
noncomputable def few64 {t : Thread k} (F ab hb : Nat) : Tree := by
  exact .act (.ld (.sp .shared) 8 1 (dis 32 (v996 k t) 288)) fun a => br (AluOp.apply (.setp .ge 32 false) [v1019 k t, AluOp.apply (.min 32 false) [hb, 2048]])
    (.act (.ld (.sp .shared) 8 1 (dis 32 (v996 k t) 544)) fun a_1 => T1380 (t := t) F ab (AluOp.apply (.min 32 false) [hb, 2048]) (bits (a.getD 0 0) (0 * 32) 32) (bits (a.getD 0 0) (1 * 32) 32) (bits (a_1.getD 0 0) (1 * 32) 32) (bits (a_1.getD 0 0) (0 * 32) 32))
    (T1380 (t := t) F ab (AluOp.apply (.min 32 false) [hb, 2048]) (bits (a.getD 0 0) (0 * 32) 32) (bits (a.getD 0 0) (1 * 32) 32) 4286578688 4294967295)
/-- The key of a tie: its order as a number. -/
noncomputable def many {t : Thread k} (F ab hb : Nat) : Tree := by
  exact .act (.ld (.sp .shared) 4 1 (win k t + 1572)) fun a => br (leU hb (v2 k t))
    (.act (.ld (.sp .shared) 8 1 (dis 32 (v1091 k t) 288)) fun a_1 => T1473 (t := t) F ab (AluOp.apply (.min 32 false) [hb, 2048]) (tk (a.getD 0 0)) 1 (bits (a_1.getD 0 0) (0 * 32) 32) (tk (bits (a_1.getD 0 0) (1 * 32) 32)) (AluOp.apply (.xor 32) [tk (bits (a_1.getD 0 0) (1 * 32) 32), tk (a.getD 0 0)]))
    (T1473 (t := t) F ab (AluOp.apply (.min 32 false) [hb, 2048]) (tk (a.getD 0 0)) 0 0 0 0)

omit h hρ in
theorem T1327_next {t : Thread k} (F ab hb : Nat) {tot : Nat} (ht : tot < 2 ^ 32) (h' : 2048 < tot) : (T1327 (t := t) F ab hb tot).next [] =
    br (gtU hb 32) (few32 (t := t) F ab hb) (br (gtU hb 64) (few64 (t := t) F ab hb) (many (t := t) F ab hb)) := by
  have e : AluOp.apply (.setp .lt 32 false) [tot, 2049] = 0 := by rw [a_ltu, Nat.mod_eq_of_lt ht, show 2049 % 2 ^ 32 = 2049 from rfl, ind_eq]; omega
  unfold T1327
  rw [br_zero e]; rfl

theorem c_geu {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.setp .ge 32 false) [x, y] = ind (y ≤ x) := by
  rw [a_geu, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem c_leu {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.setp .le 32 false) [x, y] = ind (x ≤ y) := by
  rw [a_leu, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- Lane 0's store at the end of a ballot. -/
theorem Free.last {q c x i : Nat} {X : Tree} {R A : Loc → Prop} (hR : ∀ g < 2048, ∀ l ∈ outw k ρ g, R l) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 X) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (br (AluOp.apply (.or 1) [c, gtU x 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k (th h (blk h hρ 0) q), AluOp.apply (.mulWide 32 false) [x, 4]]) 0) [i]) fun _ => X) X) := by
  refine Free.br' (fun hg => Free.st' ?_ fun _ => hX) fun _ => hX
  replace hg := (or1_zero.1 hg).2
  rw [gtU, a_gtu, show 2047 % 2 ^ 32 = 2047 from rfl, ind_mod] at hg
  have e : AluOp.apply (.mulWide 32 false) [x, 4] = AluOp.apply (.mulWide 32 false) [x % 2 ^ 32, 4] := by rw [a_mulWide, a_mulWide, Nat.mod_mod]
  intro fps he fp hf l hl
  rw [e, out_adr h hρ rfl (by omega), show [i].length = 1 from rfl, out_elems h _ hρ (show x % 2 ^ 32 < 2048 by omega) rfl] at he
  cases he
  rw [List.mem_singleton.1 hf] at hl
  exact hR _ (by omega) l hl

theorem Free.f1354 {q F ab i p : Nat} {R A : Loc → Prop} (hR : ∀ g < 2048, ∀ l ∈ outw k ρ g, R l) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (T1354 (t := th h (blk h hρ 0) q) F ab i p) := by
  rw [T1354_eq]
  exact .inr (.inl ⟨trivial, fun _ _ => Free.last h hρ hR trivial⟩)
theorem Free.f1343 {q F ab i p : Nat} {R A : Loc → Prop} (hR : ∀ g < 2048, ∀ l ∈ outw k ρ g, R l) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (T1343 (t := th h (blk h hρ 0) q) F ab i p) := by
  rw [T1343_eq]
  exact .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => Free.br' (fun _ => Free.f1354 h hρ hR) fun _ => Free.f1354 h hρ hR) fun _ => Free.f1354 h hρ hR⟩)

/-- Lane 0's store, with the count in hand. -/
theorem Lw.last {q n c x i : Nat} {es : List Eff} {X : Tree} {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} (hq : q < 1024) (hc : c = ind (¬q % 32 = 0)) (hx : x < 2 ^ 32) (hi : i < 2 ^ 32)
    (hX : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ if q % 32 = 0 ∧ x < 2048 then [.put (outw k ρ x) i] else []) X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (br (AluOp.apply (.or 1) [c, gtU x 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k (th h (blk h hρ 0) q), AluOp.apply (.mulWide 32 false) [x, 4]]) 0) [i]) fun _ => X) X) := by
  have hg : gtU x 2047 = ind (2047 < x) := by rw [gtU, a_gtu, Nat.mod_eq_of_lt hx, show 2047 % 2 ^ 32 = 2047 from rfl]
  rw [hc, hg, c_or1]
  refine Lw.br' (fun hb => ?_) fun hb => ?_
  · replace hb := ind_eq.1 hb
    rw [ite_eq_left (by omega)] at hX
    refine .st (n := n) (fps := [outw k ρ x]) ?_ (by simp) ?_
    · rw [out_adr h hρ rfl (by omega)]; exact out_elems h _ hρ (by omega) rfl
    · change Lw _ _ _ _ _ _ (es ++ [.put (outw k ρ x) (i % 2 ^ (8 * 4))]) _
      rw [show (2 : Nat) ^ (8 * 4) = 2 ^ 32 from rfl, Nat.mod_eq_of_lt hi]; exact hX
  · replace hb := ind_ne.1 hb
    rw [ite_eq_right (by omega), List.append_nil] at hX
    exact hX.mono (by omega)

/-- **At most 32 ties**: every tie's warp counts those before it. -/
theorem mid6_32 {n F B ab hb : Nat} {M : Mem} {Ts : Nat → Tree} {I V : Nat → Nat} (hhb : hb ≤ 32) (hab : ab ≤ 2047) (htot : 2048 ≤ ab + hb) (hlen : 2048 ≤ len k ρ) (hM : Tied k d ρ (blk h hρ 0) ab hb I V M) (hT : ∀ q < 1024, Ts q = few32 (t := th h (blk h hρ 0) q) F ab hb) : Solo h hρ (B + 46) (n + 1) 5 M Ts := by
  classical
  obtain ⟨f, hL, hT'⟩ := hM.lead
  refine Solo.phase h hρ (R := fun _ l => ∃ g < 2048, l ∈ outw k ρ g) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg6 k ρ 32 ab hb V I q ∧ T = .done) hM.toMid (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => .inl ⟨fun q hq => (hP q hq).2, ?_⟩
  · rw [hT q hq]
    unfold few32
    exact Free.br' (fun _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => Free.f1343 h hρ fun g hg l hl => ⟨g, hg, hl⟩⟩)) fun _ => Free.f1343 h hρ fun g hg l hl => ⟨g, hg, hl⟩) fun _ => trivial
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hmin : AluOp.apply (.min 32 false) [hb, 2048] = hb := by rw [min_eq h hρ (by omega) (by omega)]; omega
    have hge {q : Nat} (hq : q < 32) : AluOp.apply (.setp .ge 32 false) [v48 k (th h (blk h hρ 0) (32 * w + q)), AluOp.apply (.min 32 false) [hb, 2048]] = ind (hb ≤ w) := by
      rw [hmin, warp48 h hρ (hq0 hq), c_geu h hρ (by omega) (by omega), show (32 * w + q) / 32 = w by omega]
    by_cases hw' : hb ≤ w
    · refine Ww.lanes (P := fun q es T => es = lg6 k ρ 32 ab hb V I q ∧ T = .done) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; trivial
      rw [hT _ (hq0 hq)]; unfold few32
      rw [hge hq, br_pos (ind_ne.2 hw')]
      exact .stop ⟨by unfold lg6; rw [ite_eq_right (by omega)], rfl⟩ trivial
    · replace hw' : w < hb := by omega
      let K (q : Nat) (a : List Nat) : Tree := br (AluOp.apply (.or 1) [v1009 k (th h (blk h hρ 0) q), gtU (ad (AluOp.apply (.popc 32) [a.getD 0 0]) ab) 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k (th h (blk h hρ 0) q), AluOp.apply (.mulWide 32 false) [ad (AluOp.apply (.popc 32) [a.getD 0 0]) ab, 4]]) 0) [I w]) fun _ => .done) .done
      let arg (t : Nat) := voteArg (ind (Bef (Vv hb V (t % 32)) (Ii hb I (t % 32)) (V w) (I w)))
      refine .run (n := B + 45) (fun q es T => es = [] ∧ T = .act (.coll 3056 (arg (32 * w + q)) (voteF .ballot)) (K (32 * w + q))) (fun q hq => ?_) fun es Ts' hP => ?_
      · rw [hT _ (hq0 hq)]; unfold few32
        rw [hge hq, br_zero (ind_eq.2 (by omega))]
        have hq1 := hq0 hq
        have hqw : (32 * w + q) / 32 = w := by omega
        generalize 32 * w + q = q' at *
        have rd_ {j : Nat} (hj : j < 32) (l : Loc) (hl : l ∈ wd (blk h hρ 0) (288 + 8 * j) ∨ l ∈ wd (blk h hρ 0) (288 + 8 * j + 4)) :
            (Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 5 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q' → ¬∃ g < 2048, l ∈ outw k ρ g) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs := by
          have hl' : ∃ o, l ∈ wd (blk h hρ 0) o := hl.elim (⟨_, ·⟩) (⟨_, ·⟩)
          obtain ⟨o, hl'⟩ := hl'
          exact ⟨⟨rd0_own h (wd_own hl'), fun _ _ => id, id, by simp, fun _ _ _ ⟨g, hg, hl2⟩ => outw_wd h hρ hg l hl2 hl'⟩, by simp⟩
        -- the target's load and the vote
        have vote {v i : Nat} (hv : Num v) (hi : i < 2 ^ 32) (hvi : v = Vv hb V (q' % 32) ∧ i = Ii hb I (q' % 32)) :
            Lw (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 5 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ g < 2048, l ∈ outw k ρ g) q' (fun es T => es = [] ∧ T = .act (.coll 3056 (arg q') (voteF .ballot)) (K q')) (B + 44) [] (T1343 (t := th h (blk h hρ 0) q') F ab v i) := by
          rw [T1343_eq]
          have hs := hM.small w hw'
          refine Lw.ldS8 h hρ (n := B + 43) (adr1000 h hρ hq1) (by omega) (by omega) (by rw [hqw]; exact (hM.idx w hw').1) (by rw [hqw]; exact (hM.idx w hw').2) (by omega) hs.2 (rd_ (by omega)) fun a e1 e2 => ?_
          rw [e1, e2, vote_tree (fun p => T1354 (t := th h (blk h hρ 0) q') F ab (I w) p) hv (hM.num w hw') hi (by omega)]
          refine .stop ⟨rfl, ?_⟩ rfl
          rw [T1354_eq, hvi.1, hvi.2]
        have hle : leU hb (v47 k (th h (blk h hρ 0) q')) = ind (hb ≤ q' % 32) := by rw [leU, lane47 h hρ hq1, c_leu h hρ (by omega) (by omega)]
        rw [hle]
        refine Lw.br' (fun hc => ?_) fun hc => ?_
        · replace hc := ind_eq.1 hc
          have hj : q' % 32 < hb := by omega
          have hs := hM.small _ hj
          refine Lw.ldS8 h hρ (n := B + 44) (adr996 h hρ hq1) (by omega) (by omega) (hM.idx _ hj).1 (hM.idx _ hj).2 (by omega) hs.2 (rd_ (by omega)) fun a e1 e2 => ?_
          rw [e1, e2]
          exact vote (hM.num _ hj) (by omega) ⟨by unfold Vv; rw [ite_eq_left hj], by unfold Ii; rw [ite_eq_left hj]⟩
        · replace hc := ind_ne.1 hc
          exact (vote num_pad (by decide) ⟨by unfold Vv; rw [ite_eq_right (by omega)], by unfold Ii; rw [ite_eq_right (by omega)]⟩).mono (by omega)
      · obtain ⟨x, hx1, hx2, hx3⟩ := ballot_count (s := 3056) (w := w) (arg := arg)
        have hrank : ((List.range 32).filter fun q => arg (32 * w + q) ≠ 0).length = rank 32 hb V I w := by
          unfold rank
          congr 1
          refine List.filter_congr fun q hq => ?_
          have hq := List.mem_range.1 hq
          simp only [arg, voteArg, show (32 * w + q) % 32 = q by omega]
          by_cases hB : Bef (Vv hb V q) (Ii hb I q) (V w) (I w) <;> simp [ind, hB]
        have hr32 : rank 32 hb V I w ≤ 32 := by rw [← hrank]; exact (List.length_filter_le _ _).trans (by simp)
        refine .coll (n := B + 44) (s := 3056) (arg := arg) (f := fun _ => voteF .ballot) (K := K) (x := fun _ => x) (fun q hq => (hP q hq).2) (fun q hq => hx1) fun T1 h1 => ?_
        refine Ww.lanes (P := fun q es T => es = lg6 k ρ 32 ab hb V I q ∧ T = .done) (n := B + 43) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; trivial
        rw [h1 q hq, (hP q hq).1]
        have hq1 := hq0 hq
        have hqw : (32 * w + q) / 32 = w := by omega
        generalize 32 * w + q = q' at *
        have hs := hM.small w hw'
        have had : ad (AluOp.apply (.popc 32) [[x].getD 0 0]) ab = rank 32 hb V I w + ab := by
          rw [List.getD_cons_zero, hx3, hrank]; exact ad_eq (by omega)
        simp only [K, had]
        refine (Lw.last h hρ (n := 0) hq1 ?_ (by omega) (by omega) (.stop (T := .done) ⟨?_, rfl⟩ trivial)).mono (by omega)
        · rw [v1009, lane47 h hρ hq1, a_ne]; unfold ind; congr 1; simp; omega
        · unfold lg6; rw [hqw, List.nil_append]; congr 1; simp [hw']
  · exact (lg6_ok h hρ (N := 32) (ab := ab) (V := V) (es := fun q => lg6 k ρ 32 ab hb V I q) (by omega) hT'.inj fun _ _ => rfl).1 q hq |> fun g => by rw [hP.1]; exact g
  · have := (lg6_ok h hρ (N := 32) (by omega) hT'.inj fun q hq => (hP q hq).1).2
    exact ⟨fun q hq q' hq' _ x hx y hy => this q hq q' hq' x hx y hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => this q hq q hq x hx y hy⟩
  · refine hL.ranked (N := 32) (by omega) (by omega) htot hlen (by have := (len_le h hρ).2.1; omega) hT' hM.num (fun i hi j hj => (hM.sign i hi j hj).1) (fun i hi l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) fun w hw h2 j l hl => ?_
    · rw [(hP q hq).1, lg6] at hx
      split at hx
      · rw [List.mem_singleton.1 hx] at hl'; exact outw_disj h hρ (by omega) ‹_ ∧ _ ∧ _›.2.2 (by omega) l hl hl'
      · cases hx
    · refine hput (32 * w) (by omega) _ _ ?_ j l hl
      rw [(hP _ (by omega)).1, lg6, show 32 * w / 32 = w by omega, ite_eq_left ⟨by omega, hw, h2⟩]; exact .head _
end
end Lachesis.TopK
