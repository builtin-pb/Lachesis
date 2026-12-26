import Kernels.TopK.K5

/-! # The endings' last step: the parts' beginnings, the stores, the end -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- The tree only loads, and stores to global memory, to its end. -/
def GlobD : Tree → Prop
  | .done | .more => True
  | .tau T => GlobD T
  | .act a K => (match a with | .ld .. | .st (.sp .global) .. => True | _ => False) ∧ ∀ as, GlobD (K as)
theorem GlobD.glob : ∀ {T : Tree}, GlobD T → Glob T
  | .done, _ | .more, _ => trivial
  | .tau T, h => GlobD.glob (T := T) h
  | .act _ K, h => .inr ⟨h.1, fun as => GlobD.glob (T := K as) (h.2 as)⟩
theorem GlobD.br' {w : Nat} {T0 T1 : Tree} (h0 : GlobD T0) (h1 : GlobD T1) : GlobD (br w T0 T1) := by unfold br; split <;> assumption
theorem gd_ch {ob s : Nat} {X : Tree} (hX : GlobD X) : ∀ {m ptr g c : Nat}, GlobD (chT ob s X m ptr g c)
  | 0, _, _, _ => trivial
  | m + 1, _, _, _ => by
    rw [chT_eq]; have hY {w ptr g c : Nat} : GlobD (br w X (chT ob s X m ptr g c)) := GlobD.br' hX (gd_ch hX)
    exact GlobD.br' ⟨trivial, fun _ => ⟨trivial, fun _ => hY⟩⟩ hY
theorem gd_ti {ob s lim : Nat} {X : Tree} (hX : GlobD X) : ∀ {m q ptr g : Nat}, GlobD (tiT ob s lim X m q ptr g)
  | 0, _, _, _ => trivial
  | m + 1, _, _, _ => by
    rw [tiT_eq]; have hY {w q ptr g : Nat} : GlobD (br w X (tiT ob s lim X m q ptr g)) := GlobD.br' hX (gd_ti hX)
    exact GlobD.br' ⟨trivial, fun _ => ⟨trivial, fun _ => hY⟩⟩ hY
theorem gd_ty {F ob s rm q pt ne hi tot : Nat} {X : Tree} (hX : GlobD X) : GlobD (tyN F ob s rm q pt ne hi tot X) := GlobD.br' (gd_ti hX) hX
theorem gd_em {F ob s na q p0 lo : Nat} {Md : Nat → Tree} {X : Tree} (hM : ∀ i, GlobD (Md i)) (hX : GlobD X) : GlobD (emN F ob s na q p0 lo Md X) := GlobD.br' (GlobD.br' (gd_ch (hM _)) (hM _)) hX

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

set_option maxRecDepth 100000 in
/-- The first thread's way over the eight counts. -/
theorem Lw.pfN {na te : Nat → Nat} {X : Tree} (hr : r < 8) (hna : ∀ j < 8, na j < 4096) (hte : ∀ j < 8, te j ≤ 2048) (hc : ∀ j < 8, HoldsV M (blk h hρ r) nmK (4 * j) (na j + 65536 * te j)) (hrd : ∀ j < 8, ∀ l ∈ wv (blk h hρ r) nmK (4 * j), rd q l)
    (hX : Lw (eb h hρ r) M rd q Q n [.put (wv (blk h hρ r) nmQ 0) (pre (fun j => na j + 65536 * te j) r), .put (wv (blk h hρ r) nmT 0) (pre na 8)] X) :
    Lw (eb h hρ r) M rd q Q (n + 24) [] (TopK.pfN (win k (tb h hρ r q)) r X) := by
  let S (i : Nat) := pre (fun j => na j + 65536 * te j) i
  let es (i : Nat) : List Eff := if r < i then [.put (wv (blk h hρ r) nmQ 0) (S r)] else []
  have hA (i : Nat) (hi : i ≤ 8) : pre na i ≤ 32768 ∧ pre te i ≤ 16384 := by
    have (i : Nat) : i ≤ 8 → pre na i ≤ i * 4096 ∧ pre te i ≤ i * 2048 := by
      induction i with
      | zero => intro _; simp [pre]
      | succ i ih => intro hi; have h1 := ih (by omega); have h2 := hna i (by omega); have h3 := hte i (by omega); rw [pre_succ, pre_succ]; omega
    have := this i hi; omega
  have hS (i : Nat) (hi : i ≤ 8) : S i = pre na i + 65536 * pre te i := pre_pack i
  have nn := namesK
  simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  have hoff {nm : String} (hnm : nm = nmK) (i o : Nat) : ∀ l ∈ wv (blk h hρ r) nm o, ∀ y ∈ es i, l ∉ y.locs := fun l hl y hy hl' => by
    subst hnm
    simp only [es] at hy; split at hy
    · rw [List.mem_singleton.1 hy] at hl'
      obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; obtain ⟨_, _, e⟩ := wv_mem.1 hl'
      simp only [Loc.byte.injEq] at e; exact nn.1.1 e.1
    · cases hy
  have ld {n i j : Nat} {K : List Nat → Tree} (hi : i < 8) (hK : Lw (eb h hρ r) M rd q Q n (es j) (K [na i + 65536 * te i])) : Lw (eb h hρ r) M rd q Q (n + 1) (es j) (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + (1024 + 4 * i))) K) :=
    Lw.ldV h hρ (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) (by omega) (by omega) ⟨hc i hi, by have := hna i hi; have := hte i hi; omega⟩ (fun l hl => ⟨hrd i hi l hl, hoff rfl _ _ l hl⟩) hK
  have st {n i x : Nat} {X : Tree} (hi : i < 8) (hx : x = S i) (hX : Lw (eb h hρ r) M rd q Q n (es (i + 1)) X) : Lw (eb h hρ r) M rd q Q (n + 1) (es i) (br ((AluOp.setp Cmp.ne 32 false).apply [r, i]) (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1056) [x]) fun _ => X) X) := by
    subst hx
    rw [a_ne, show ind (¬r % 2 ^ 32 = i % 2 ^ 32) = ind (¬r = i) from ind_iff (by omega)]
    refine Lw.br' (fun h0 => ?_) fun h0 => ?_
    · have h0 := not_not.1 (ind_eq.1 h0)
      subst h0
      refine Lw.stV h hρ (a := 1056) (o := 0) (fun h1 h2 h3 => shLoc_Q h1 h2 h3) (by omega) (by omega) (by omega) (by rw [hS r (by omega)]; have := hA r (by omega); omega) ?_
      have e1 : es r = [] := ite_eq_right (by omega)
      have e2 : es (r + 1) = [.put (wv (blk h hρ r) nmQ 0) (S r)] := ite_eq_left (by omega)
      rw [e1, List.nil_append, ← e2]; exact hX
    · have h0 := ind_ne.1 h0
      have : es i = es (i + 1) := by simp only [es]; by_cases h : r < i <;> simp [h] <;> omega
      rw [this]; exact hX.mono (by omega)
  have lo (i : Nat) (hi : i < 8) : (AluOp.and 32).apply [na i + 65536 * te i, 65535] = na i := by have := hna i hi; have := hte i hi; rw [a_and, show 65535 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hi' (i : Nat) (hi : i < 8) : (AluOp.shr 32 false).apply [na i + 65536 * te i, 16] = te i := by have := hna i hi; have := hte i hi; rw [a_shr, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have sA (i : Nat) (hi : i < 8) : (AluOp.add 32).apply [na i, pre na i] = pre na (i + 1) := by
    have h1 := (hA (i + 1) (by omega)).1; have h2 : pre na (i + 1) = pre na i + na i := pre_succ; rw [a_add]; omega
  have sE (i : Nat) (hi : i < 8) : (AluOp.add 32).apply [te i, pre te i] = pre te (i + 1) := by
    have h1 := (hA (i + 1) (by omega)).2; have h2 : pre te (i + 1) = pre te i + te i := pre_succ; rw [a_add]; omega
  have pk (i : Nat) (hi : i ≤ 8) : (AluOp.or 32).apply [(AluOp.shl 32).apply [pre te i, 16], pre na i] = S i := by
    have := hA i hi
    rw [hS i hi, a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, a_or, Nat.mod_eq_of_lt (show pre te i * 2 ^ 16 < 2 ^ 32 by omega), or_add (by omega)]; omega
  have one (f : Nat → Nat) : f 0 = pre f 1 := by simp [pre]
  -- from the second count on
  have go : ∀ m j N m', m' = m + 1 → n + 2 * m + 5 ≤ N → 1 ≤ j → m + 1 + j = 7 → Lw (eb h hρ r) M rd q Q N (es (j + 1)) (pfR (win k (tb h hρ r q)) r X m' j (pre na j) (pre te j)) := by
    intro m
    induction m with
    | zero =>
      intro j N m' hm hN hj1 hj
      rw [show j = 6 by omega, hm]
      unfold pfR
      refine (ld (n := n + 4) (i := 6) (by omega) ?_).mono (by omega)
      have h6 := hA (6 + 1) (by omega)
      have h6' := hA 6 (by omega)
      have h6e : pre te (6 + 1) = pre te 6 + te 6 := pre_succ
      have ex : (AluOp.or 32).apply [(AluOp.and 32).apply [(AluOp.add 32).apply [na 6 + 65536 * te 6, (AluOp.shl 32).apply [pre te 6, 16]], 4294901760], pre na (6 + 1)] = S (6 + 1) := by
        have g1 := hna 6 (by omega)
        have e1 : (AluOp.and 32).apply [(AluOp.add 32).apply [na 6 + 65536 * te 6, (AluOp.shl 32).apply [pre te 6, 16]], 4294901760] = pre te (6 + 1) * 2 ^ 16 := by
          rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, a_add, a_and, show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 from rfl, and_mid]; omega
        rw [e1, a_or, or_add (by omega), hS (6 + 1) (by omega)]; omega
      simp only [List.getD_cons_zero, lo 6 (by omega), sA 6 (by omega), ex]
      refine st (n := n + 3) (i := 7) (by omega) rfl ?_
      refine Lw.ldVh h hρ (n := n + 2) (a := 1024) (o := 28) (x := na 7 + 65536 * te 7) (fun h1 h2 h3 => shLoc_K h1 h2 h3) (by omega) (by omega) (by omega) (hc 7 (by omega)) (fun l hl => ⟨hrd 7 (by omega) l hl, hoff rfl _ _ l hl⟩) ?_
      have g7 := hna 7 (by omega)
      rw [List.getD_cons_zero, show (na 7 + 65536 * te 7) % 65536 = na 7 by omega, sA 7 (by omega)]
      refine Lw.stV h hρ (n := n + 1) (a := 1060) (o := 0) (fun h1 h2 h3 => shLoc_T h1 h2 h3) (by omega) (by omega) (by omega) (by have := hA (7 + 1) (by omega); omega) ?_
      have e8 : es (7 + 1) = [.put (wv (blk h hρ r) nmQ 0) (S r)] := ite_eq_left (by omega)
      rw [e8]; exact hX.mono (by omega)
    | succ m ih =>
      intro j N m' hm hN hj1 hj
      rw [hm]
      unfold pfR
      refine (ld (n := n + 2 * m + 6) (i := j) (by omega) ?_).mono (by omega)
      simp only [List.getD_cons_zero, lo j (by omega), hi' j (by omega), sA j (by omega), sE j (by omega)]
      refine st (n := n + 2 * m + 5) (i := j + 1) (by omega) (pk (j + 1) (by omega)) ?_
      exact ih (j + 1) _ _ rfl (by omega) (by omega) (by omega)
  unfold TopK.pfN
  have e0 : es 0 = [] := rfl
  rw [← e0]
  refine (st (n := n + 17) (i := 0) (by omega) rfl ?_).mono (by omega)
  refine ld (n := n + 16) (i := 0) (by omega) ?_
  simp only [List.getD_cons_zero, lo 0 (by omega), hi' 0 (by omega)]
  have e1 : pre na 1 = na 0 := (one na).symm
  have e2 : pre te 1 = te 0 := (one te).symm
  have g0 := go 5 1 (n + 15) 6 (by omega) (by omega) (by omega) (by omega)
  rw [e1, e2] at g0
  exact st (n := n + 15) (i := 1) (by omega) (by rw [hS 1 (by omega), e1, e2]) g0
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.pfN
