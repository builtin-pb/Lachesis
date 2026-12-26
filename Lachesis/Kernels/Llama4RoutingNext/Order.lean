import Kernels.Llama4RoutingNext.Places

/-! # No place is two threads' at one time -/

namespace Lachesis.Llama4RoutingNext
open Front

section
variable {k : KLaunch} {runs : Thread k → List (StepOut Loc)} {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {t : Thread k} {i c j : Nat} {x : Arr} {fp : Fp} {o : Op Empty .thread}

/-- The elected thread, by its record `i`. -/
def Chosen (A : Thread k → Nat → List Nat) (ts : Thread k → List Tag) (t : Thread k) (i : Nat) : Prop :=
  t.1.val = 0 ∧ ans (A t) 0 % 2 ^ 32 = 3 ∧ k.leader t.1 (t.2 / 32) full % 32 = t.2 % 32 ∧ (ts t)[i]? = some (.free 13)

theorem at_size (hu : Use k runs A ts t i (.gl .size j) fp o) : j = 0 ∧ Chosen A ts t i ∧ o = .write .weak (tot (A t) * tile k % 2 ^ 32) := by
  who (.gl .size j)
  exact ⟨by simp only [Spot.gl.injEq, true_and] at hs; exact hs, ⟨by assumption, by assumption, by assumption, by assumption⟩, rfl⟩
theorem at_tiles (hu : Use k runs A ts t i (.gl .tiles j) fp o) : j = 0 ∧ Chosen A ts t i ∧ o = .write .weak (tot (A t)) := by
  who (.gl .tiles j)
  exact ⟨by simp only [Spot.gl.injEq, true_and] at hs; exact hs, ⟨by assumption, by assumption, by assumption, by assumption⟩, rfl⟩

/-- Tile `z` is thread `t`'s, by its record `i`. -/
def Mine (k : KLaunch) (A : Thread k → Nat → List Nat) (ts : Thread k → List Tag) (t : Thread k) (i z : Nat) : Prop :=
  t.2.val < experts k ∧ (ts t)[i]? = some (.free 14) ∧ ∃ b, Tile k t.1 (cnt k t.2 (A t)) (off k t.2 (A t)) b z

/-- Token `n` is the thread's, and `p` its place, as the thread has reckoned it or has stored it. -/
def Puts (k : KLaunch) (A : Thread k → Nat → List Nat) (ts : Thread k → List Tag) (t : Thread k) (p n : Nat) : Prop :=
  ∃ it q, blk k t.1 it < blocks (active k) ∧ q < 8 ∧ tk k t it q < (active k) ∧ Local k (ex k A t it q) ∧
    (∃ i : Nat, (ts t)[i]? = some (.did (base it + 25 + 2 * q)) ∨ (ts t)[i]? = some (.free (base it + 26 + 2 * q))) ∧ p = pl k A t it q ∧ n = tk k t it q

theorem at_batch (hu : Use k runs A ts t i (.gl .batch j) fp o) : Mine k A ts t i j ∧ o = .write .weak (batchOf k t.2) := by
  who (.gl .batch j)
  cases hs
  exact ⟨⟨by assumption, by assumption, _, by assumption⟩, rfl⟩
theorem at_limit (hu : Use k runs A ts t i (.gl .limit j) fp o) : Mine k A ts t i j ∧ o = .write .weak (limitOf k (cnt k t.2 (A t)) (off k t.2 (A t)) j) := by
  who (.gl .limit j)
  cases hs
  exact ⟨⟨by assumption, by assumption, _, by assumption⟩, rfl⟩

theorem at_indexAt (hu : Use k runs A ts t i (.gl .indexAt j) fp o) : ∃ n, Puts k A ts t j n ∧ o = .write .weak n := by
  who (.gl .indexAt j)
  simp only [Spot.gl.injEq] at hs
  exact ⟨_, ⟨_, _, by assumption, by assumption, by assumption, by assumption, ⟨_, .inr (by assumption)⟩, hs.2, rfl⟩, rfl⟩

theorem at_tokenAt (hu : Use k runs A ts t i (.gl .tokenAt j) fp o) : (∃ n, Puts k A ts t j n ∧ o = .write .weak n) ∨
    ∃ z, Mine k A ts t i z ∧ padFrom k (cnt k t.2 (A t)) (off k t.2 (A t)) z ≤ j ∧ j < (z + 1) * tile k ∧ o = .write .weak (2 ^ 32 - 1) := by
  who (.gl .tokenAt j)
  · rename_i z p b ht r g hm h5 h6
    simp only [Spot.gl.injEq, true_and] at hs
    subst hs
    exact .inr ⟨z, ⟨ht, g, b, hm⟩, h5, h6, rfl⟩
  · simp only [Spot.gl.injEq] at hs
    exact .inl ⟨_, ⟨_, _, by assumption, by assumption, by assumption, by assumption, ⟨_, .inr (by assumption)⟩, hs.2, rfl⟩, rfl⟩

theorem at_placeOf (hu : Use k runs A ts t i (.gl .placeOf j) fp o) : ∃ it q, blk k t.1 it < blocks (active k) ∧ q < 8 ∧ tk k t it q < (active k) ∧ (ts t)[i]? = some (.free (base it + 26 + 2 * q)) ∧ j = tk k t it q ∧
    o = .write .weak (if Local k (ex k A t it q) then pl k A t it q else 2 ^ 32 - 1) := by
  who (.gl .placeOf j)
  cases hs
  exact ⟨_, _, by assumption, by assumption, by assumption, by assumption, rfl, rfl⟩

/-- The word of a place that is written. -/
def Spot.bytes (k : KLaunch) : Spot → Fp | .par => [] | .sh v c i => Llama4RoutingNext.sh v.var c i | .gl x i => word k x i
theorem Use.fp_eq {s : Spot} (hu : Use k runs A ts t i s fp o) : (s = .par ∧ o.writes = false) ∨ (∃ j, s = .gl .packed j ∧ o.writes = false) ∨ fp = s.bytes k := by
  cases hu
  case par => exact .inl ⟨rfl, rfl⟩
  case half => exact .inr (.inl ⟨_, rfl, rfl⟩)
  all_goals exact .inr (.inr rfl)
end

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

/-- The tiles' places tell the expert. -/
theorem Contract.same_expert (h : Contract k) {e e' r r' : Nat} (hr : r < (upTo k (e + 1) - upTo k e) * tile k) (hr' : r' < (upTo k (e' + 1) - upTo k e') * tile k)
    (he : upTo k e * tile k + r = upTo k e' * tile k + r') : e = e' := by
  have key : ∀ {e e' r r' : Nat}, r < (upTo k (e + 1) - upTo k e) * tile k → upTo k e * tile k + r = upTo k e' * tile k + r' → ¬e < e' := by
    intro e e' r r' hr he hlt
    have h1 := Nat.mul_le_mul_right (tile k) (upTo_mono (k := k) (show e + 1 ≤ e' from hlt))
    have h2 := Nat.mul_le_mul_right (tile k) (upTo_mono (k := k) (Nat.le_succ e))
    rw [Nat.sub_mul] at hr
    omega
  exact Nat.le_antisymm (Nat.not_lt.1 (key hr' he.symm)) (Nat.not_lt.1 (key hr he))

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' it it' c e q q' p z j n n' : Nat} {s : Spot} {fp fp' : Fp} {o o' : Op Empty .thread}
include W

theorem blk_inj (h : blk k t.1 it = blk k t'.1 it') : t.1 = t'.1 ∧ it = it' := by
  have c1 := W.set.cta t; have c2 := W.set.cta t'
  have e1 : (blk k t.1 it) % k.grid.1 = t.1 ∧ (blk k t.1 it) / k.grid.1 = it := by unfold blk; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c1, Nat.add_mul_div_right _ _ W.grid_pos, Nat.div_eq_of_lt c1, Nat.zero_add]; exact ⟨rfl, rfl⟩
  have e2 : (blk k t'.1 it') % k.grid.1 = t'.1 ∧ (blk k t'.1 it') / k.grid.1 = it' := by unfold blk; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c2, Nat.add_mul_div_right _ _ W.grid_pos, Nat.div_eq_of_lt c2, Nat.zero_add]; exact ⟨rfl, rfl⟩
  rw [h] at e1
  exact ⟨Fin.ext (e1.1.symm.trans e2.1), e1.2.symm.trans e2.2⟩

theorem tk_inj (hq : q < 8) (hq' : q' < 8) (h : tk k t it q = tk k t' it' q') : t = t' ∧ it = it' ∧ q = q' := by
  have ht := W.set.tid t; have ht' := W.set.tid t'
  unfold tk tok at h
  obtain ⟨h1, h2⟩ := W.blk_inj (t := t) (t' := t') (it := it) (it' := it') (by omega)
  exact ⟨Prod.ext h1 (Fin.ext (by omega)), h2, by omega⟩

/-- The tokens of an expert lie in its tiles. -/
theorem tokens_in (hr : c < tokensOf k e) : c < (upTo k (e + 1) - upTo k e) * tile k := by
  have := W.set.host.tiles_hold e
  rw [Nat.sub_mul]; omega

theorem seek_did (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) (hk : tk k t it q < (active k)) (hL : Local k (ex k A t it q))
    (h : ∃ i : Nat, (ts t)[i]? = some (.did (base it + 25 + 2 * q)) ∨ (ts t)[i]? = some (.free (base it + 26 + 2 * q))) : ∃ i : Nat, (ts t)[i]? = some (.did (base it + 25 + 2 * q)) := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, h⟩
  · obtain ⟨m, hx⟩ := seek_in W.set (A t) hb hq hk hL
    obtain ⟨j, -, hj⟩ := (W.path t).past trace_up h rfl hx rfl (by simp only; omega)
    exact ⟨j, hj⟩

open Classical in
/-- **Each token has a place of its own**, among its expert's. -/
theorem puts_one (h : Puts k A ts t p n) : ∃ e r, Local k e ∧ r < tokensOf k e ∧ p = upTo k e * tile k + r := by
  obtain ⟨it, q, hb, hq, hk, hL, hg, rfl, -⟩ := h
  obtain ⟨i, hg⟩ := W.seek_did hb hq hk hL hg
  obtain ⟨S', hS'⟩ := W.fin_of (Q := IsAdd runs G A ts (ex k A t it q)) fun a ⟨t, i, it, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
  obtain ⟨a, -, S, -, -, -, b, -, -, h1, h2, h3⟩ := W.place_eq hS' hb hq hk rfl hL hg
  exact ⟨ex k A t it q, Tally.sum G S' (amount G) a + Tally.sum G S (fun _ => 1) b, hL, by omega, by rw [h3, Nat.add_assoc]⟩

open Classical in
theorem puts_inj (h : Puts k A ts t p n) (h' : Puts k A ts t' p n') : t = t' ∧ n = n' := by
  obtain ⟨e, r, -, hr, hp⟩ := W.puts_one h
  obtain ⟨it, q, hb, hq, hk, hL, hg, he, hn⟩ := h
  obtain ⟨i, hg⟩ := W.seek_did hb hq hk hL hg
  obtain ⟨it', q', hb', hq', hk', hL', hg', he', hn'⟩ := h'
  obtain ⟨i', hg'⟩ := W.seek_did hb' hq' hk' hL' hg'
  obtain ⟨S1, hS1⟩ := W.fin_of (Q := IsAdd runs G A ts (ex k A t it q)) fun a ⟨t, i, it, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
  obtain ⟨S2, hS2⟩ := W.fin_of (Q := IsAdd runs G A ts (ex k A t' it' q')) fun a ⟨t, i, it, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
  obtain ⟨a, ha, S, hS, a1, a2, b, hbS, b1, a3, a4, a5⟩ := W.place_eq hS1 hb hq hk rfl hL hg
  obtain ⟨a', ha', T, hT, a1', a2', b', hbT, b1', a3', a4', a5'⟩ := W.place_eq hS2 hb' hq' hk' rfl hL' hg'
  have hee : ex k A t it q = ex k A t' it' q' := by
    refine W.set.host.same_expert (r := Tally.sum G S1 (amount G) a + Tally.sum G S (fun _ => 1) b) (r' := Tally.sum G S2 (amount G) a' + Tally.sum G T (fun _ => 1) b') (W.tokens_in (by omega)) (W.tokens_in (by omega)) (by omega)
  rw [← hee] at a5'
  obtain rfl : S1 = S2 := Finset.ext fun x => by rw [hS1, hS2, hee]
  have hE : ex k A t it q < experts k := by have := W.set.host.locals_; have := hL.2; omega
  have TA := W.add_tally hS1 hE
  by_cases haa : a = a'
  · subst haa
    obtain ⟨h1, h2⟩ := W.blk_inj (a1.symm.trans a1')
    subst h2
    obtain rfl : S = T := Finset.ext fun x => by rw [hS, hT, hee, h1]
    have TT := W.tick_tally hS hb
    by_cases hbb : b = b'
    · subst hbb
      exact ⟨(W.tk_inj hq hq' (b1.symm.trans b1')).1, hn.trans ((b1.symm.trans b1').trans hn'.symm)⟩
    · rcases TT.total W.ha hbS hbT hbb with h | h
      · have := TT.sum_le W.ha hbS hbT h; omega
      · have := TT.sum_le W.ha hbT hbS h; omega
  · rcases TA.total W.ha ha ha' haa with h | h
    · have := TA.sum_le W.ha ha ha' h; omega
    · have := TA.sum_le W.ha ha' ha h; omega

/-- A thread's tile is one of its expert's. -/
theorem mine_eq (h : Mine k A ts t i z) : ∃ x, z = upTo k t.2 + x ∧ x < tilesOf k t.2 ∧ x % k.grid.1 = t.1 ∧ off k t.2 (A t) = upTo k t.2 ∧ cnt k t.2 (A t) = tokensOf k t.2 := by
  obtain ⟨hE, hg, b, hm⟩ := h
  have h4 := hm.mine b le_rfl; have h2 := hm.far; have hz := hm.most
  have hx : (⟨9, 1, 7, .act (.ld 4 [sh tempVar t.1 0, sh tempVar t.1 1, sh tempVar t.1 2, sh tempVar t.1 3]) (A t 9)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE])
  obtain ⟨j, -, hj⟩ := (W.path t).past trace_up hg rfl hx rfl (by norm_num)
  have ho := W.off_eq hj
  have hc := W.cnt_eq (t := t) (W.heard_past hj (s := 5) (by simp) le_rfl).1
  rw [hc, W.set.host.up_tokensOf] at h4
  rw [ho] at h2
  have l1 := W.set.host.upTo_lt t.2
  have l2 := W.set.host.upTo_lt (t.2 + 1)
  have l3 := W.set.host.tilesMost_le.trans_lt W.set.host.places_lt
  rw [upTo_succ] at l2
  have c1 := W.set.cta t
  have c2 : k.grid.1 ≤ 1024 := by rw [W.set.host.grid1]; omega
  clear hm
  have hm : (t.1.val + b * k.grid.1) % k.grid.1 = t.1 := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c1]
  generalize b * k.grid.1 = y at *
  refine ⟨t.1 + y, by omega, ?_, hm, ho, hc⟩
  rw [toInt_small (show t.1.val + y < 2 ^ 31 by omega), toInt_small (show tilesOf k t.2 < 2 ^ 31 by omega)] at h4
  omega

theorem mine_inj (h : Mine k A ts t i z) (h' : Mine k A ts t' i' z) : t = t' := by
  obtain ⟨x, h1, h2, h3, -⟩ := W.mine_eq h
  obtain ⟨x', h1', h2', h3', -⟩ := W.mine_eq h'
  have key : ∀ {e e' x x' : Nat}, x < tilesOf k e → upTo k e + x = upTo k e' + x' → ¬e < e' := by
    intro e e' x x' hx he hlt
    have := upTo_mono (k := k) (show e + 1 ≤ e' from hlt)
    rw [upTo_succ] at this; omega
  have he : t.2.val = t'.2.val := Nat.le_antisymm (Nat.not_lt.1 (key h2' (h1'.symm.trans h1))) (Nat.not_lt.1 (key h2 (h1.symm.trans h1')))
  rw [he] at h1
  obtain rfl : x = x' := by omega
  exact Prod.ext (Fin.ext (h3.symm.trans h3')) (Fin.ext he)

theorem last_warp (h : Chosen A ts t i) : t.2.val / 32 = 3 := by
  obtain ⟨-, h2, -, h4⟩ := h
  have h0 : (⟨0, 0, 0, .act (.shfl 3 (t.2.val / 32) 0) (A t 0)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE])
  obtain ⟨j, -, hj⟩ := (W.path t).past trace_up h4 rfl h0 rfl (by norm_num)
  have ht := W.set.tid t
  rw [ans, W.told t j hj, List.headD_cons] at h2
  omega

theorem chosen_one (h : Chosen A ts t i) (h' : Chosen A ts t' i') : t = t' := by
  have g := W.last_warp h
  have g' := W.last_warp h'
  obtain ⟨h1, -, h3, -⟩ := h
  obtain ⟨h1', -, h3', -⟩ := h'
  rw [h1, g] at h3
  rw [h1', g'] at h3'
  exact Prod.ext (Fin.ext (h1.trans h1'.symm)) (Fin.ext (by omega))

omit W in
theorem min_small {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : AluOp.apply (.min 32 true) [x, y] = min x y := by
  have : AluOp.apply (.min 32 true) [x, y] = if toInt 32 y < toInt 32 x then y % 2 ^ 32 else x % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  rw [this, toInt_small hx, toInt_small hy]; split <;> omega
omit W in
theorem max_small {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : AluOp.apply (.max 32 true) [x, y] = max x y := by
  have : AluOp.apply (.max 32 true) [x, y] = if toInt 32 x < toInt 32 y then y % 2 ^ 32 else x % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  rw [this, toInt_small hx, toInt_small hy]; split <;> omega

/-- A tile's limit, and where its places without a token begin. -/
theorem mine_limit (h : Mine k A ts t i z) : limitOf k (cnt k t.2 (A t)) (off k t.2 (A t)) z = min ((z + 1) * tile k) (stop k t.2) ∧
    padFrom k (cnt k t.2 (A t)) (off k t.2 (A t)) z = max (min ((z + 1) * tile k) (stop k t.2)) (z * tile k) := by
  obtain ⟨x, h1, h2, -, h4, h5⟩ := W.mine_eq h
  have p1 := W.set.host.tiles_hold t.2
  have p2 := W.set.host.upTo_places (t.2 + 1)
  have p3 := W.set.host.places_lt
  have m1 := Nat.mul_le_mul_right (tile k) (show z + 1 ≤ upTo k (t.2 + 1) by rw [upTo_succ]; omega)
  have m2 := Nat.mul_le_mul_right (tile k) (show z ≤ z + 1 by omega)
  have e : limitOf k (cnt k t.2 (A t)) (off k t.2 (A t)) z = min ((z + 1) * tile k) (stop k t.2) := by
    rw [limitOf, h4, h5, Nat.mod_eq_of_lt (a := upTo k t.2 * tile k) (by omega), Nat.mod_eq_of_lt (by omega), min_small (by omega) (by omega)]; rfl
  exact ⟨e, by rw [padFrom, e, max_small (by omega) (by omega)]⟩

/-- No token's place is without one. -/
theorem apart (h : Puts k A ts t j n) (hm : Mine k A ts t' i' z) (h2 : padFrom k (cnt k t'.2 (A t')) (off k t'.2 (A t')) z ≤ j) (h3 : j < (z + 1) * tile k) : False := by
  obtain ⟨e, r, -, hr, hj⟩ := W.puts_one h
  rw [(W.mine_limit hm).2] at h2
  obtain ⟨x, g1, g2, -⟩ := W.mine_eq hm
  have m1 := Nat.mul_le_mul_right (tile k) (show z + 1 ≤ upTo k (t'.2 + 1) by rw [upTo_succ]; omega)
  have h4 : upTo k t'.2 * tile k + tokensOf k t'.2 ≤ j := by have : stop k t'.2 = upTo k t'.2 * tile k + tokensOf k t'.2 := rfl; omega
  have he : t'.2.val = e := by
    refine W.set.host.same_expert (r := j - upTo k t'.2 * tile k) (r' := r) ?_ (W.tokens_in hr) (by omega)
    rw [Nat.sub_mul]; omega
  rw [he] at h4; omega

/-- **Two threads are at a place that one writes only in different rounds of one CTA, or both to add.** -/
theorem use_order (hu : Use k runs A ts t i s fp o) (hu' : Use k runs A ts t' i' s fp' o') (hw : o.writes = true) :
    t = t' ∨ (t.1 = t'.1 ∧ rnd (runs t) i ≠ rnd (runs t') i') ∨ ∃ n v n' v', fp = fp' ∧ o = plusOp n v ∧ o' = plusOp n' v' := by
  rcases s with _ | ⟨v, c, j⟩ | ⟨x, j⟩
  · rcases hu.fp_eq with ⟨-, h⟩ | ⟨_, h, -⟩ | h
    · rw [hw] at h; cases h
    · cases h
    · cases hu; simp [Op.writes] at hw
  · cases v
    · obtain ⟨h1, h2, -⟩ := at_offset hu
      obtain ⟨h1', h2', -⟩ := at_offset hu'
      exact .inl (Prod.ext (Fin.ext (h1.symm.trans h1')) (Fin.ext (h2.symm.trans h2')))
    · obtain ⟨h1, hf, it, hb, h⟩ := at_count hu
      obtain ⟨h1', hf', it', hb', h'⟩ := at_count hu'
      have hc : t.1 = t'.1 := Fin.ext (h1.symm.trans h1')
      rcases h with ⟨h2, h3, -⟩ | ⟨q, -, v, -, -, -, h3, -, -, ho⟩ | ⟨-, -, h⟩
      · rcases h' with ⟨h2', -⟩ | ⟨q', -, v', -, -, -, h3', -⟩ | ⟨h2', -⟩
        · exact .inl (Prod.ext hc (Fin.ext (h2.symm.trans h2')))
        · exact .inr (.inl ⟨hc, by rw [h3, h3']; exact Z_inj.2.1⟩)
        · exact .inl (Prod.ext hc (Fin.ext (h2.symm.trans h2')))
      · rcases h' with ⟨h2', h3', -⟩ | ⟨q', -, v', -, -, -, h3', -, -, ho'⟩ | ⟨h2', h3', -⟩
        · exact .inr (.inl ⟨hc, by rw [h3, h3']; exact Z_inj.2.1.symm⟩)
        · exact .inr (.inr ⟨_, _, _, _, hf.trans hf'.symm, ho, ho'⟩)
        · exact .inr (.inl ⟨hc, by rw [h3, h3']; unfold Z; split <;> omega⟩)
      · rw [hw] at h; cases h
    · obtain ⟨h1, it, hb, h⟩ := at_tile hu
      obtain ⟨h1', it', hb', h'⟩ := at_tile hu'
      have hc : t.1 = t'.1 := Fin.ext (h1.symm.trans h1')
      rcases h with ⟨h2, h3, -⟩ | ⟨-, h⟩
      · rcases h' with ⟨h2', -⟩ | ⟨h3', -⟩
        · exact .inl (Prod.ext hc (Fin.ext (h2.symm.trans h2')))
        · exact .inr (.inl ⟨hc, by rw [h3, h3']; unfold Z; split <;> omega⟩)
      · rw [hw] at h; cases h
    · rcases at_temp hu with ⟨h1, h2, h3, h4, -⟩ | ⟨-, -, h⟩
      · rcases at_temp hu' with ⟨h1', h2', h3', -⟩ | ⟨h1', h4', -⟩
        · exact .inl (Prod.ext (Fin.ext (h1.symm.trans h1')) (Fin.ext (by omega)))
        · exact .inr (.inl ⟨Fin.ext (h1.symm.trans h1'), by omega⟩)
      · rw [hw] at h; cases h
  · cases x
    · exact (at_live hu).elim
    · rw [at_packed hu] at hw; cases hw
    · rcases at_counts hu with ⟨-, -, h⟩ | ⟨it, v, -, h1, h2, -, -, -, hf, ho⟩
      · rw [hw] at h; cases h
      · rcases at_counts hu' with ⟨h1', h2', -⟩ | ⟨it', v', -, h1', h2', -, -, -, hf', ho'⟩
        · omega
        · exact .inr (.inr ⟨_, _, _, _, by rw [hf, hf', ← h2, ← h2'], ho, ho'⟩)
    · exact .inl (W.chosen_one (at_size hu).2.1 (at_size hu').2.1)
    · obtain ⟨it, q, hb, hq, -, -, h, -⟩ := at_placeOf hu
      obtain ⟨it', q', hb', hq', -, -, h', -⟩ := at_placeOf hu'
      exact .inl (W.tk_inj hq hq' (h.symm.trans h')).1
    · obtain ⟨_, h, -⟩ := at_indexAt hu; obtain ⟨_, h', -⟩ := at_indexAt hu'
      exact .inl (W.puts_inj h h').1
    · rcases at_tokenAt hu with ⟨_, h, -⟩ | ⟨z, h1, h2, h3, -⟩ <;> rcases at_tokenAt hu' with ⟨_, h', -⟩ | ⟨z', h1', h2', h3', -⟩
      · exact .inl (W.puts_inj h h').1
      · exact (W.apart h h1' h2' h3').elim
      · exact (W.apart h' h1 h2 h3).elim
      · rw [(W.mine_limit h1).2] at h2; rw [(W.mine_limit h1').2] at h2'
        have e : z = j / tile k := (Nat.div_eq_of_lt_le (by omega) h3).symm
        have e' : z' = j / tile k := (Nat.div_eq_of_lt_le (by omega) h3').symm
        rw [e] at h1; rw [e'] at h1'
        exact .inl (W.mine_inj h1 h1')
    · exact .inl (W.mine_inj (at_batch hu).1 (at_batch hu').1)
    · exact .inl (W.mine_inj (at_limit hu).1 (at_limit hu').1)
    · exact .inl (W.chosen_one (at_tiles hu).2.1 (at_tiles hu').2.1)
end World
#print axioms World.use_order
end Lachesis.Llama4RoutingNext
