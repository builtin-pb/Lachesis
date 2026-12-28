import Kernels.Llama4RoutingNext.Block

/-! # Every token has a place of its own -/

namespace Lachesis.Llama4RoutingNext
open Front Classical

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

/-- The block of an addition. -/
def blockOf (G : Exec (ids (Thread k) Nat Nat Loc) E) (ts : Thread k → List Tag) (a : E) : Nat := match G.ev a with | .own t r _ _ => blk k t.1 ((labelOf ts t r.2 - 41) / 100) | _ => 0

theorem ans_getD (B : Nat → List Nat) (σ : Nat) : (B σ).getD 0 0 = ans B σ := by rw [ans, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD]

theorem card_tokens {e : Nat} (hL : Local k e) : ((Finset.range ((active k))).filter fun i => id_ k i = e).card = tokensOf k e := by
  have hL' : start k ≤ e ∧ e < start k + locals k := hL
  unfold tokensOf; rw [ite_eq_left hL', Nat.count_eq_card_filter_range]

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' it it' c e q q' : Nat} {a b w : E} {l : Loc}
include W

theorem fact_add (ha : IsAdd runs G A ts e a) (hL : Local k e) : ∃ (t : Thread k) (i it : Nat) (v : Val), t.2.val = e ∧ blk k t.1 it < blocks (active k) ∧ (ts t)[i]? = some (.did (base it + 21)) ∧
    G.ev a = .own t (t, i) 0 (.acc ⟨word k .counts (experts k + e), plusOp (ans (A t) (base it + 20) % 2 ^ 32) v⟩) ∧ blockOf G ts a = blk k t.1 it ∧ amount G a = (inBlock k (blk k t.1 it) e).card := by
  obtain ⟨t, i, it, rfl, hE, hb, hg, hr, v, hev, -⟩ := ha
  refine ⟨t, i, it, v, rfl, hb, hg, hev, ?_, ?_⟩
  · simp only [blockOf, hev, labelOf, hg]; congr 1; unfold base; omega
  obtain ⟨S, hS⟩ := W.fin_of (Q := IsTick runs G A ts t.1 it t.2) fun a ⟨t, i, q, _, _, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
  obtain ⟨m, hx, -⟩ := tally_in (t := t) W.set (A t) hb hE
  obtain ⟨j, -, hj⟩ := (W.path t).past trace_up hg rfl hx rfl (by simp only; omega)
  have h1 := W.sum_told hS hb rfl rfl hE hj
  have h2 := (W.ticks_card hS hb).2 ⟨t, i, rfl, by omega⟩ hL
  have h3 : (inBlock k (blk k t.1 it) t.2).card ≤ (active k) := (Finset.card_filter_le _ _).trans (by simp)
  have h4 := W.set.host.active_lt
  rw [← h2] at h3 ⊢
  have : amount G a = ans (A t) (base it + 20) % 2 ^ 32 := by simp [amount, hev, plusOp]
  rw [this, h1]; omega

section
variable {S' : Finset E} (hS' : ∀ a, a ∈ S' ↔ IsAdd runs G A ts e a)
include hS'

theorem add_inj (hL : Local k e) (ha : a ∈ S') (hb : b ∈ S') (h : blockOf G ts a = blockOf G ts b) : a = b := by
  obtain ⟨t, i, it, v, h1, hbl, hg, hev, h2, -⟩ := W.fact_add ((hS' a).1 ha) hL
  obtain ⟨t', i', it', v', h1', hbl', hg', hev', h2', -⟩ := W.fact_add ((hS' b).1 hb) hL
  rw [h2, h2'] at h
  have c1 := W.set.cta t; have c2 := W.set.cta t'
  have e1 : (blk k t.1 it) % k.grid.1 = t.1 ∧ (blk k t.1 it) / k.grid.1 = it := by unfold blk; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c1, Nat.add_mul_div_right _ _ W.grid_pos, Nat.div_eq_of_lt c1, Nat.zero_add]; exact ⟨rfl, rfl⟩
  have e2 : (blk k t'.1 it') % k.grid.1 = t'.1 ∧ (blk k t'.1 it') / k.grid.1 = it' := by unfold blk; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c2, Nat.add_mul_div_right _ _ W.grid_pos, Nat.div_eq_of_lt c2, Nat.zero_add]; exact ⟨rfl, rfl⟩
  rw [h] at e1
  obtain rfl : t = t' := Prod.ext (Fin.ext (e1.1.symm.trans e2.1)) (Fin.ext (h1.trans h1'.symm))
  obtain rfl : it = it' := e1.2.symm.trans e2.2
  obtain rfl := W.once hg hg'
  have hE : t.2.val < experts k := by have := W.set.host.locals_; have := hL.2; omega
  obtain ⟨m, -, hx, -⟩ := tally_in (t := t) W.set (A t) hbl hE
  exact W.same_ev hx rfl hg (.inr (.inl ⟨_, _, rfl⟩)) hev hev'

theorem add_sum (hL : Local k e) : ∑ a ∈ S', amount G a ≤ tokensOf k e := by
  have h1 : ∑ a ∈ S', amount G a = ∑ a ∈ S', (inBlock k (blockOf G ts a) e).card := Finset.sum_congr rfl fun a ha => by
    obtain ⟨t, i, it, v, -, -, -, -, h2, h3⟩ := W.fact_add ((hS' a).1 ha) hL
    rw [h3, h2]
  have h2 : ∑ a ∈ S', (inBlock k (blockOf G ts a) e).card = ∑ b ∈ S'.image (blockOf G ts), (inBlock k b e).card :=
    (Finset.sum_image (f := fun b => (inBlock k b e).card) fun a ha b hb h => W.add_inj hS' hL ha hb h).symm
  rw [h1, h2, ← card_tokens hL]
  have h3 : S'.image (blockOf G ts) ⊆ Finset.range (blocks (active k)) := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨t, i, it, v, -, h, -, -, h2, -⟩ := W.fact_add ((hS' a).1 ha) hL
    rw [h2]; exact Finset.mem_range.2 h
  refine (Finset.sum_le_sum_of_subset h3).trans (le_of_eq ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := (· / 1024)) (t := Finset.range (blocks (active k))) (fun i hi => ?_)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    unfold inBlock
    rw [Finset.filter_filter]
    congr 1; ext i; simp only [Finset.mem_filter]; tauto
  · have := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
    have h := W.set.host.blocks_le (active k)
    simp only [Finset.coe_range, Set.mem_Iio]; omega
omit hS' in
/-- The word that holds an expert's first place. -/
theorem off_told (hb : blk k t.1 it < blocks (active k)) (hE : t.2.val < experts k) (hg : (ts t)[i]? = some (.did (base it + 22))) : ans (A t) (base it + 22) = upTo k t.2 * tile k := by
  obtain ⟨m, -, -, hx, -⟩ := tally_in (t := t) W.set (A t) hb hE
  obtain ⟨r, v, hev, hv, hacc⟩ := W.ran_ld hx rfl hg (j := 0) rfl
  rw [ans_getD] at hv
  have hr := W.round_of hx (.inl hg)
  have hy : (⟨10, 1, 7, .act (.st (sh offsetVar t.1 t.2) (off k t.2 (A t) * tile k % 2 ^ 32)) (A t 10)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE, hE])
  have hz : (⟨9, 1, 7, .act (.ld 4 [sh tempVar t.1 0, sh tempVar t.1 1, sh tempVar t.1 2, sh tempVar t.1 3]) (A t 9)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE])
  obtain ⟨j, -, hj⟩ := (W.path t).past trace_up hg rfl hy rfl (by simp only [base]; omega)
  obtain ⟨j', -, hj'⟩ := (W.path t).past trace_up hg rfl hz rfl (by simp only [base]; omega)
  have hlt := (W.set.host.upTo_places t.2).trans_lt W.set.host.places_lt
  have : ans (A t) (base it + 22) = off k t.2 (A t) * tile k % 2 ^ 32 := by
    refine W.last (s := .sh .offset t.1 t.2) hev hacc hv hy rfl hj (Nat.mod_lt _ (by norm_num)) rfl (by rw [hr]; simp only [Z]; omega) (fun l hl => hl) rfl fun t2 i2 fp2 o2 hu ho => ?_
    obtain ⟨h1, h2, ⟨h3, h4⟩ | ⟨-, h⟩⟩ := at_offset hu
    · exact ⟨Fin.ext h1.symm, .inr (.inr ⟨Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm), h4⟩)⟩
    · rw [ho] at h; cases h
  rw [this, W.off_eq hj']; exact Nat.mod_eq_of_lt (by omega)

/-- **A token's place**: its expert's first, and the blocks' tokens and the block's that came before it. -/
theorem place_eq (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) (hk : tk k t it q < (active k)) (he : e = ex k A t it q) (hL : Local k e) (hg : (ts t)[i]? = some (.did (base it + 25 + 2 * q))) :
    ∃ a ∈ S', ∃ S : Finset E, (∀ x, x ∈ S ↔ IsTick runs G A ts t.1 it e x) ∧ blockOf G ts a = blk k t.1 it ∧ amount G a = S.card ∧ ∃ b ∈ S, tokenOf G ts it b = tk k t it q ∧
      Tally.sum G S (fun _ => 1) b + 1 ≤ amount G a ∧ Tally.sum G S' (amount G) a + amount G a ≤ tokensOf k e ∧
      pl k A t it q = upTo k e * tile k + Tally.sum G S' (amount G) a + Tally.sum G S (fun _ => 1) b := by
  have hE : e < experts k := by have := W.set.host.locals_; have := hL.2; omega
  have hE' := W.set.host.experts_
  have hL2 : Local k (got k (active k) t.2 (A t) it (blk k t.1 it) q).1 := by rw [he] at hL; exact hL
  obtain ⟨m0, hx0⟩ := seek_in W.set (A t) hb hq hk hL2
  have hr : rnd (runs t) i = Z t.1 it + 3 := W.round_of hx0 (.inl hg)
  -- the tick
  obtain ⟨S, hS⟩ := W.fin_of (Q := IsTick runs G A ts t.1 it e) fun a ⟨t, i, q, _, _, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
  obtain ⟨m, hx⟩ := tick_in W.set (A t) hb hq hk hL2
  obtain ⟨j, -, hj⟩ := (W.path t).past trace_up hg rfl hx rfl (by simp only; omega)
  obtain ⟨b, hbt, v, hbv, hv⟩ := W.tick_ran hb hq hk hL2 hj
  rw [← he] at hbt hbv
  have hbS := (hS b).2 hbt
  have T := W.tick_tally hS hb
  have b1 := T.value W.ha b hbS
  have b2 : G.rv b = v := by simp [Exec.rv, hbv, Exec.acc?, plusOp, Op.rv?]
  rw [b2] at b1; subst b1
  have b3 := T.sum_top W.ha hbS
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_one] at b3
  -- the expert's thread
  obtain ⟨u, hu1, rfl⟩ : ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = e := ⟨W.set.at t (u := e) (by omega), rfl, rfl⟩
  have hbu : blk k u.1 it < blocks (active k) := by rw [hu1]; exact hb
  obtain ⟨m, -, hy1, hy2, hy3⟩ := tally_in (t := u) W.set (A u) hbu hE
  have hz : Z u.1 it + 2 < rnd (runs t) i := by rw [hr, hu1]; omega
  obtain ⟨j1, hj1⟩ := W.done_by hu1 hz hy1 rfl le_rfl
  obtain ⟨j2, hj2⟩ := W.done_by hu1 hz hy2 rfl le_rfl
  obtain ⟨j3, hj3⟩ := W.done_by hu1 hz hy3 rfl le_rfl
  obtain ⟨a, va, hav, hva, haa⟩ := W.ran_atom hy1 rfl hj1
  have haA : IsAdd runs G A ts u.2 a := ⟨u, j1, it, rfl, hE, hbu, hj1, W.round_of hy1 (.inl hj1), va, hav, haa⟩
  have haS := (hS' a).2 haA
  have T' := W.add_tally hS' hE
  have a1 := T'.value W.ha a haS
  have a2 : G.rv a = va := by simp [Exec.rv, hav, Exec.acc?, Op.rv?]
  rw [a2] at a1; subst a1
  have a3 := (T'.sum_top W.ha haS).trans (W.add_sum hS' hL)
  obtain ⟨u', i1, it1, v1, h1, h2, h3, h4, h5, h6⟩ := W.fact_add haA hL
  have hu' : u' = u ∧ i1 = j1 := by rw [hav] at h4; simp only [Event.own.injEq, Prod.mk.injEq] at h4; exact ⟨h4.1.symm, h4.2.1.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hu'
  obtain rfl : it1 = it := by rw [hj1] at h3; simp only [Option.some.injEq, Tag.did.injEq, base] at h3; omega
  have hcard : amount G a = S.card := by
    rw [h6, (W.ticks_card hS hb).2 ⟨t, i, rfl, by omega⟩ hL, hu1]
  -- its first place in this block, as the thread loads it
  obtain ⟨m, hx⟩ := seek_in W.set (A t) hb hq hk hL2
  obtain ⟨r, w, hrv, hw, hra⟩ := W.ran_ld hx rfl hg (j := 0) rfl
  have hr4 := W.round_of hx (.inl hg)
  rw [ans_getD] at hw
  have he' : (got k (active k) t.2 (A t) it1 (blk k t.1 it1) q).1 = u'.2.val := he.symm
  rw [he'] at hrv hra
  have key : ans (A t) (base it1 + 25 + 2 * q) = (ans (A u') (base it1 + 22) + ans (A u') (base it1 + 21)) % 2 ^ 32 := by
    refine W.last (s := .sh .tile t.1 u'.2) hrv hra hw hy3 (by rw [hu1]) hj3 (Nat.mod_lt _ (by norm_num)) hu1 (by rw [hr4, hu1]; simp only; omega) (fun l hl => hl) rfl fun t2 i2 fp2 o2 hu ho => ?_
    obtain ⟨g1, it2, hb2, ⟨g2, g3, g4⟩ | ⟨-, h⟩⟩ := at_tile hu
    · refine ⟨Fin.ext g1.symm, ?_⟩
      rcases Nat.lt_trichotomy it2 it1 with h | rfl | h
      · exact .inl (by rw [g3, hu1]; unfold Z; simp only; omega)
      · exact .inr (.inr ⟨Prod.ext (Fin.ext (by rw [hu1]; exact g1.symm)) (Fin.ext g2.symm), g4⟩)
      · exact .inr (.inl (by rw [g3, hr4]; unfold Z; simp only; omega))
    · rw [ho] at h; cases h
  have o1 := W.off_told hbu hE hj2
  have p1 := W.set.host.tiles_hold u'.2
  have p2 := W.set.host.upTo_places (u'.2 + 1)
  have p3 := W.set.host.places_lt
  refine ⟨a, haS, S, hS, by rw [h5, hu1], hcard, b, hbS, ?_, by omega, a3, ?_⟩
  · simp only [tokenOf, hbv, labelOf, hj]; congr 1; omega
  · have h7 : ans (A u') (base it1 + 21) = (0 + Tally.sum G S' (amount G) a) % 2 ^ 32 % 2 ^ (8 * 4) := by
      rw [ans]; exact hva
    have h8 : (got k (active k) t.2 (A t) it1 (blk k t.1 it1) q).2 = ans (A t) (base it1 + 4 + 2 * q) := by
      have hl' : Local k (ident (ans (A t) (base it1 + 3 + 2 * q))) := by
        have : Local k (ex k A t it1 q) := he ▸ hL
        simpa only [ex, got, ite_eq_left (show tok t.2 (blk k t.1 it1) q < (active k) from hk)] using this
      simp only [got, ite_eq_left (show tok t.2 (blk k t.1 it1) q < (active k) from hk), ite_eq_left hl']
    have h9 : ans (A t) (base it1 + 4 + 2 * q) = (0 + Tally.sum G S (fun _ => 1) b) % 2 ^ 32 % 2 ^ (8 * 4) := hv
    unfold pl placed
    rw [key, o1, h7, h8, h9]
    clear * - p1 p2 p3 b3 a3 hcard
    omega

end
end World
#print axioms World.place_eq
end Lachesis.Llama4RoutingNext
