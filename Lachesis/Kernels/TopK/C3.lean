import Kernels.TopK.C2

/-! # What the second phase does: zeros, tails, copies -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A score's place among the staged ones: two bytes. -/
def hw (c o : Nat) : Fp := (List.range 2).map fun j => sr c (o + j)
theorem hw_mem {c o : Nat} {l : Loc} : l ∈ hw c o ↔ ∃ j < 2, l = sr c (o + j) := by
  unfold hw; simp only [List.mem_map, List.mem_range, eq_comm]
/-- What block `r` holds of the row at place `p`: a score, or 0 behind the last. -/
noncomputable def val (k : KLaunch) (d : KDecoded) (ρ L p : Nat) : Nat := if p < L then sco k d ρ p else 0
theorem val_lt {ρ L p : Nat} : val k d ρ L p < 65536 := by unfold val; split; exacts [sco_lt _ _ _ _, by decide]

/-- The copy of stage `i`: from the scores into shared memory. -/
def srcs (k : KLaunch) (ρ L r i : Nat) : Fp := (List.range (16 * (lm L r i / 8))).map fun j => gb k (sbase k ρ + 2 * (st L r + 16384 * i) + j)
/-- The log of stage `i`. -/
noncomputable def lgS (k : KLaunch) (d : KDecoded) (ρ c L r i : Nat) : List Eff :=
  (if lm L r i % 8 = 0 then [] else (List.range 8).map fun j => .put (hw c (17024 + 32768 * i + 16 * (lm L r i / 8) + 2 * j)) (val k d ρ L (st L r + 16384 * i + 8 * (lm L r i / 8) + j))) ++
    if lm L r i / 8 = 0 then [.exp (mbp c i) 0] else [.cpy (srcs k ρ L r i) (dsts c L r i) (mbp c i), .exp (mbp c i) (16 * (lm L r i / 8))]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

set_option maxRecDepth 100000 in
theorem T1698_next {F L : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) :
    (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next [] = .act (.st (.sp .local) 4 524304 [0, 0, 0, 0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) [0]) fun _ => br (ind (¬q = 0))
      (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + 128)) [0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + 256)) [0]) fun _ => lp k d h hρ r q F F L 0)
      (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  have h43 : v43 k (tb h hρ r q) = sbase k ρ := by
    have := (s43 h (tb h hρ r q) (by have := len_le h hρ; omega)).1
    rwa [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at this
  obtain ⟨p1, p2⟩ := part_regs h hρ (r := r) (q := q) hr hL2
  have hn := ln_le (r := r) hL2.2
  have hp := (sg_pos hr hL2.1).1
  have h4 := sg_le (r := r) hL2.2
  have g1 : dis 64 (v11 k (tb h hρ r q)) 0 = 524304 := rfl
  have g2 : dis 32 (v1291 k (tb h hρ r q)) 528 = win k (tb h hρ r q) + (1280 + (528 + 4 * q)) := by
    rw [v1291, v1274, v50, v1090, v54, h19, a_shl, a_shl, a_add, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
    rw [show AluOp.apply (.sub 32) [(win k (tb h hρ r q) + 1280 + q * 2 ^ 3 % 2 ^ 32) % 2 ^ 32, q * 2 ^ 2 % 2 ^ 32] = win k (tb h hρ r q) + 1280 + 4 * q from (sb_eq (by omega) (by omega)).trans (by omega)]
    exact (disp (j := 528) (by omega)).trans (by omega)
  have g3 : v52 k (tb h hρ r q) = ind (¬q = 0) := by rw [v52, h19, a_ne]; exact ind_iff (by omega)
  have g4 : AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [ln L r, 16383], 14] = sg L r := by
    rw [a_add, a_shr, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, Nat.shiftRight_eq_div_pow]; unfold sg; omega
  have g5 : AluOp.apply (.setp .eq 32 false) [sg L r, 0] = 0 := by rw [a_eq, ind_eq]; omega
  have g6 : AluOp.apply (.neg 32) [sg L r] = 2 ^ 32 - sg L r + 0 := by
    have hneg (n : Nat) (h : 0 < n ∧ n ≤ 4) : AluOp.apply (.neg 32) [n] = 2 ^ 32 - n + 0 := by obtain ⟨h1, h2⟩ := h; interval_cases n <;> rfl
    exact hneg _ ⟨hp, h4⟩
  have g7 : AluOp.apply (.add 64) [v9 k (tb h hρ r q), AluOp.apply (.shl 64) [AluOp.apply (.add 64) [v29 k (tb h hρ r q), AluOp.apply (.cvt 64 32 false) [st L r]], 1]] = sbase k ρ + 2 * (st L r + 16384 * 0) := by
    have h1 := h.row33 (tb h hρ r q); have h3 := h.row57 (tb h hρ r q); have h4 := h.host.stride_.2
    have hst := (len_le h hρ).1; have hs := st_le hr hL2.1
    simp only [v9, v29, v28, v70006, v1, a_add64, a_shl64, a_cvt64, a_mul, show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at h1 h3 ⊢
    change (Arr.scores.addr k + (stride k * ρ % 2 ^ 32 % 2 ^ 32 + st L r % 2 ^ 32) % 2 ^ 64 * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = _
    unfold sbase at *
    have h5 : stride k * ρ ≤ 2 ^ 26 * 32 := Nat.mul_le_mul h4 (by omega)
    rw [show ρ * (2 * stride k) = 2 * (stride k * ρ) by ring] at *
    generalize stride k * ρ = m at *
    have hge : st L r + 1024 ≤ L := by have := (sg_pos hr hL2.1).2; have := ln_end hr hL2.1; omega
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show st L r < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m + st L r < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (m + st L r) * 2 ^ 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [p1] at p2
  unfold T1698
  simp only [Tree.next, p1, p2, g1, g2, g3, g4, g5, g6, g7, br_zero rfl]
  unfold lp
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]

/-! ## Its loads, stores and copies -/

theorem Lw.half {a o v : Nat} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 2 ≤ 156416) (h4 : o % 2 = 0)
    (hK : Lw (eb h hρ r) M rd q Q n (es ++ [.put (hw (blk h hρ r) o) (v % 2 ^ 16)]) (K [])) : Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.st (.sp .shared) 2 a [v]) K) := by
  refine .st (h.elems_sr _ (o := o) ha (by simpa using h2) (by simp) (by simpa using h4) (by simp)) (List.pairwise_singleton _ _) ?_
  have : hw (blk h hρ r) o = (List.range 2).map fun j => sr (tb h hρ r q).1 (o + 0 * 2 + j) := rfl
  rw [this] at hK
  exact hK

/-- The tail's eight. -/
theorem Lw.tl {z o g b p m L : Nat} {X : Tree} (hM : ∀ l, Given k l → M l = mem0 k d l) (hz : z = win k (tb h hρ r q) + (1280 + o)) (ho : o + 16 ≤ 156416) (ho2 : o % 2 = 0) (hg : g = sbase k ρ + 2 * p) (hL : L = len k ρ) (hbp : ∀ j < 8, (m ≤ b + j ↔ L ≤ p + j)) :
    ∀ (n' j : Nat) (es : List Eff) (v : Nat), n' + j = 7 → v = val k d ρ L (p + j) → (∀ l, Given k l → rd q l) → (∀ l, Given k l → ∀ x ∈ es, l ∉ x.locs) →
      Lw (eb h hρ r) M rd q Q n (es ++ (List.range (n' + 1)).map fun i => .put (hw (blk h hρ r) (o + 2 * (j + i))) (val k d ρ L (p + (j + i)))) X → Lw (eb h hρ r) M rd q Q (n + 2 * n' + 1) es (tlT z g b m X n' j v)
  | 0, j, es, v, hj, hv, hrd, hes, hX => by
    refine Lw.half h hρ (o := o + 2 * j) (by omega) (by omega) (by omega) ?_
    have := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := p + j)
    rw [hv, Nat.mod_eq_of_lt (by omega)]
    simpa using hX
  | n' + 1, j, es, v, hj, hv, hrd, hes, hX => by
    have hlt := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := p + j)
    have hes' : ∀ l, Given k l → ∀ x ∈ es ++ [Eff.put (hw (blk h hρ r) (o + 2 * j)) v], l ∉ x.locs := fun l hl x hx hl' => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hes l hl x hx hl'
      · rw [List.mem_singleton.1 hx] at hl'
        obtain ⟨_, _, rfl⟩ := hw_mem.1 hl'
        exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
    have hX' : Lw (eb h hρ r) M rd q Q n ((es ++ [Eff.put (hw (blk h hρ r) (o + 2 * j)) v]) ++ (List.range (n' + 1)).map fun i => .put (hw (blk h hρ r) (o + 2 * (j + 1 + i))) (val k d ρ L (p + (j + 1 + i)))) X := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hX
      rw [List.append_assoc, List.singleton_append, hv]
      convert hX using 4
      · funext i; simp only [Function.comp, Nat.succ_eq_add_one]; rw [show j + 1 + i = j + (i + 1) by omega]
    rw [show n + 2 * (n' + 1) + 1 = n + 2 * n' + 1 + 1 + 1 by ring]
    refine Lw.half h hρ (o := o + 2 * j) (by omega) (by omega) (by omega) ?_
    rw [Nat.mod_eq_of_lt (by omega)]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      have hp : p + (j + 1) < L := by have := hbp (j + 1) (by omega); omega
      refine Lw.sco1 h hρ (i := p + (j + 1)) hM (fun l hl => ⟨hrd l hl, hes' l hl⟩) (by omega) (by omega) ?_
      exact Lw.tl hM hz ho ho2 hg hL hbp n' (j + 1) _ _ (by omega) (by rw [List.getD_cons_zero]; unfold val; rw [ite_eq_left hp]) hrd hes' hX'
    · have hc := ind_ne.1 hc
      have hp : ¬p + (j + 1) < L := by have := hbp (j + 1) (by omega); omega
      exact (Lw.tl hM hz ho ho2 hg hL hbp n' (j + 1) _ _ (by omega) (by unfold val; rw [ite_eq_right hp]) hrd hes' hX').mono (by omega)

theorem bytes_gl {p n q a : Nat} {t : Thread k} (hb : k.Buffer p n) (h1 : p ≤ a) (h2 : a + q ≤ p + n) (h3 : a % 16 = 0) (h4 : 0 < q) : (env k d t).bytes (.sp .global) 16 q a = some ((List.range q).map fun j => gb k (a + j)) := by
  have hg : ((env k d t).locate (.sp .global) 16 a).isSome = true := by
    rw [h.locate_gl]
    obtain ⟨A, hA, h5, h6⟩ := hb
    obtain ⟨l, hl⟩ := alloc_in (al := 16) hA (h5.trans h1) (by omega) h3
    rw [hl]; rfl
  simp only [Env.bytes, hg, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [h.locate_gl]
  exact h.gb_in hb (by omega) (by omega)

/-- Where a scores' copy comes from is the input. -/
theorem srcs_given {L i : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) : ∀ l ∈ srcs k ρ L r i, Given k l := fun l hl => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have hj := List.mem_range.1 hj
  have := ln_end hr hL2.1
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hle : 16 * (lm L r i / 8) ≤ 2 * (ln L r - 16384 * i) := by unfold lm; omega
  have : sbase k ρ + 2 * (st L r + 16384 * i) + j = sbase k ρ + (2 * (st L r + 16384 * i) + j) := by omega
  rw [this]
  exact (hby_at h hρ (M := mem0 k d) (fun _ _ => rfl) (j := 2 * (st L r + 16384 * i) + j) (by omega) (ps := [])).1

/-- One stage. -/
theorem Lw.stage {i L N : Nat} {X : Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) (hN : sg L r ≤ N ∧ N ≤ 4) (hM : Mb0 k d (blk h hρ r) N M) (hrd : ∀ l, Given k l → rd q l) (hes : ∀ l, Given k l → ∀ x ∈ es, l ∉ x.locs)
    (hX : Lw (eb h hρ r) M rd q Q n (es ++ lgS k d ρ (blk h hρ r) L r i) X) :
    Lw (eb h hρ r) M rd q Q (n + 19) es (stgT (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (win k (tb h hρ r q) + (1280 + 8 * i)) (sbase k ρ + 2 * (TopK.st L r + 16384 * i)) (lm L r i) X) := by
  have hge := ln_end hr hL2.1
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
  have hmod := ln_mod (L := L) (r := r)
  have hs8 : TopK.st L r % 8 = 0 := by unfold TopK.st; omega
  have hgiv : ∀ l, Given k l → M l = mem0 k d l := fun l hl => hM.rest l fun i _ hl' => by
    obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'
    exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  have hb := (h.row57 (tb h hρ r q)).2
  rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at hb
  have hmb := mbar_at h hρ (r := r) (q := q) (i := i) rfl (by omega)
  have hall : M.all (· = .mb (mbp (blk h hρ r) i) 1) (mbp (blk h hρ r) i) := fun l hl => hM.mb i (by omega) l hl
  -- the copy and the arrival
  have hY (es' : List Eff) (hX' : Lw (eb h hρ r) M rd q Q n (es' ++ if lm L r i / 8 = 0 then [.exp (mbp (blk h hρ r) i) 0] else [.cpy (srcs k ρ L r i) (dsts (blk h hρ r) L r i) (mbp (blk h hρ r) i), .exp (mbp (blk h hρ r) i) (16 * (lm L r i / 8))]) X) :
      Lw (eb h hρ r) M rd q Q (n + 2) es' (br (ind (lm L r i / 8 = 0)) (.act (.copy (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (sbase k ρ + 2 * (TopK.st L r + 16384 * i)) (16 * (lm L r i / 8)) (win k (tb h hρ r q) + (1280 + 8 * i))) fun _ => .act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 (16 * (lm L r i / 8))) fun _ => X) (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 0) fun _ => X)) := by
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      rw [ite_eq_right hc] at hX'
      refine .copy (n := n + 1) (ls := srcs k ρ L r i) (ld := dsts (blk h hρ r) L r i) ?_ ?_ hmb (by omega) hall (fun l hl => ?_) (fun l hl => hrd l (srcs_given h hρ hr hL hL2 hi l hl)) (fun l hl => ?_) (.expect hmb hall (by omega) fun x => ?_)
      · refine bytes_gl h hρ (p := sbase k ρ) (n := 2 * len k ρ) (by obtain ⟨_, _, A, hA, h4, h5, _⟩ := len_le h hρ; exact ⟨A, hA, h4, h5⟩) (by omega) (by omega) (by omega) (by omega)
      · exact h.bytes_sr _ (o := 17024 + 32768 * i) rfl (by omega) rfl (by omega) (by omega)
      · have hg := srcs_given h hρ hr hL hL2 hi l hl
        rw [hgiv l hg]; exact mem0_known h hg
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
        rw [hM.rest _ fun i' hi' hl' => ?_]
        · exact mem0_shr h hρ ⟨_, _, _, rfl⟩
        · obtain ⟨_, _, e⟩ := mbp_mem.1 hl'
          have := sr_inj e; omega
      · simpa using hX'
    · have hc := ind_ne.1 hc
      rw [ite_eq_left hc] at hX'
      exact (Lw.expect hmb hall (by decide) fun x => hX').mono (by omega)
  unfold stgT
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    refine Lw.sco1 h hρ (n := n + 18) (i := TopK.st L r + 16384 * i + 8 * (lm L r i / 8)) hgiv (fun l hl => ⟨hrd l hl, hes l hl⟩) (by omega) (by omega) ?_
    refine (Lw.tl h hρ (n := n + 2) (o := 17024 + 32768 * i + 16 * (lm L r i / 8)) (p := TopK.st L r + 16384 * i + 8 * (lm L r i / 8)) (L := L) hgiv (by omega) (by omega) (by omega) (by omega) hL (fun j hj => by omega) 7 0 es _ rfl ?_ hrd hes ?_).mono (by omega)
    · rw [List.getD_cons_zero]; unfold val; rw [ite_eq_left (by omega)]; rfl
    · refine hY _ ?_
      unfold lgS at hX
      rw [ite_eq_right hc, ← List.append_assoc] at hX
      simpa only [Nat.zero_add] using hX
  · have hc := ind_ne.1 hc
    unfold lgS at hX
    rw [ite_eq_left hc, List.nil_append] at hX
    exact (hY _ hX).mono (by omega)
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.stage
