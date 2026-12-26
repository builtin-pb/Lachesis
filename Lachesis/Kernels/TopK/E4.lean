import Kernels.TopK.E3

/-! # The fourth step's first phase: where each block's share begins -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- Where the sums stand: the block's share's beginning, how many are chosen in all, how many tie. -/
def nmP : String := topk true "15s_prefix_packed"
def nmA : String := topk true "13s_total_above"
def nmE : String := topk true "13s_total_equal"
theorem names4 : nmP ≠ nmA ∧ nmP ≠ nmE ∧ nmA ≠ nmE ∧ nmP ≠ nmC ∧ nmA ≠ nmC ∧ nmE ≠ nmC ∧ nmP ≠ srVar.name ∧ nmA ≠ srVar.name ∧ nmE ≠ srVar.name := by unfold nmP nmA nmE nmC; decide +kernel

theorem shLoc_P {al c o : Nat} (ho : o < 4) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1176 + o) = some (.byte nmP (some (c, none)) o) := shLoc_var (i := 10) (v := var nmP .shared 1176 4 4) (by decide +kernel) (by decide +kernel) ho hal ha
theorem shLoc_A {al c o : Nat} (ho : o < 4) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1180 + o) = some (.byte nmA (some (c, none)) o) := shLoc_var (i := 11) (v := var nmA .shared 1180 4 4) (by decide +kernel) (by decide +kernel) ho hal ha
theorem shLoc_E {al c o : Nat} (ho : o < 4) (hal : 4 % al = 0) (ha : o % al = 0) : shLoc al c (1184 + o) = some (.byte nmE (some (c, none)) o) := shLoc_var (i := 12) (v := var nmE .shared 1184 4 4) (by decide +kernel) (by decide +kernel) ho hal ha

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

/-- One word of a shared variable. -/
theorem elems_v {a o sz : Nat} {nm : String} (hv : ∀ {al c o : Nat}, o < sz → 4 % al = 0 → o % al = 0 → shLoc al c (a + o) = some (.byte nm (some (c, none)) o)) (ha : a + sz ≤ 1280) (h2 : o + 4 ≤ sz) (h4 : o % 4 = 0) :
    (eb h hρ r q).elems (.sp .shared) 4 1 (win k (tb h hρ r q) + (a + o)) = some [wv (blk h hρ r) nm o] := by
  have loc {al o' : Nat} (h6 : o' < sz) (h7 : 4 % al = 0) (h8 : o' % al = 0) : (eb h hρ r q).locate (.sp .shared) al (win k (tb h hρ r q) + (a + o')) = some (.byte nm (some (blk h hρ r, none)) o') := by
    obtain ⟨g1, g2⟩ := win_div (tb h hρ r q) (a := a + o') (by change _ < 2 ^ 24; omega)
    rw [h.locate_sh, g1, g2, ite_eq_left rfl, hv h6 h7 h8]; rfl
  unfold Env.elems
  rw [loc (by omega) rfl (by omega)]
  have e : ∀ j ∈ List.range 4, (eb h hρ r q).locate (.sp .shared) 1 (win k (tb h hρ r q) + (a + o) + 0 * 4 + j) = some (.byte nm (some (blk h hρ r, none)) (o + j)) := fun j hj => by
    have := List.mem_range.1 hj
    rw [show win k (tb h hρ r q) + (a + o) + 0 * 4 + j = win k (tb h hρ r q) + (a + (o + j)) by omega]; exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)
  simp only [Option.isSome_some, guard, Option.pure_def, ite_true, Option.bind_eq_bind, Option.bind_some, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil, mapM_some e]
  rfl

theorem Lw.ldV {a o sz x : Nat} {nm : String} {K : List Nat → Tree} (hv : ∀ {al c o : Nat}, o < sz → 4 % al = 0 → o % al = 0 → shLoc al c (a + o) = some (.byte nm (some (c, none)) o)) (ha : a + sz ≤ 1280) (h2 : o + 4 ≤ sz) (h4 : o % 4 = 0)
    (hx : HoldsV M (blk h hρ r) nm o x ∧ x < 2 ^ 32) (hr : ∀ l ∈ wv (blk h hρ r) nm o, rd q l ∧ ∀ y ∈ es, l ∉ y.locs) (hK : Lw (eb h hρ r) M rd q Q n es (K [x])) : Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + (a + o))) K) := by
  refine .ld (elems_v h hρ hv ha h2 h4) (vs := [x]) ?_ (fun fp hf l hl => ?_) hK
  · simp only [List.mapM_cons, List.mapM_nil, hx.1.word hx.2]; rfl
  · rw [List.mem_singleton.1 hf] at hl; exact hr l hl
theorem Lw.stV {a o sz x : Nat} {nm : String} {K : List Nat → Tree} (hv : ∀ {al c o : Nat}, o < sz → 4 % al = 0 → o % al = 0 → shLoc al c (a + o) = some (.byte nm (some (c, none)) o)) (ha : a + sz ≤ 1280) (h2 : o + 4 ≤ sz) (h4 : o % 4 = 0) (hx : x < 2 ^ 32)
    (hK : Lw (eb h hρ r) M rd q Q n (es ++ [.put (wv (blk h hρ r) nm o) x]) (K [])) : Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (a + o)) [x]) K) := by
  refine .st (elems_v h hρ hv ha h2 h4) (List.pairwise_singleton _ _) ?_
  have e : x % 4294967296 = x := Nat.mod_eq_of_lt hx
  simpa [e] using hK
end

/-- What the eight counts add up to before block `n`. -/
def pre (f : Nat → Nat) (n : Nat) : Nat := ((List.range n).map f).sum
theorem pre_succ {f : Nat → Nat} {n : Nat} : pre f (n + 1) = pre f n + f n := by unfold pre; rw [List.range_succ, List.map_append, List.sum_append]; simp

section
variable {t : Thread k} {F s a b c : Nat}
set_option maxRecDepth 100000 in
theorem T2699_next' : ((T2699 (t := t) F s a b c).next []).next [] = br (v52 k t) (br (v31 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [0]) fun _ => T2706 (t := t) F s a b c) (T2706 (t := t) F s a b c)) (T2773 (t := t) F s a b c) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2706_eq : T2706 (t := t) F s a b c = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 0))) fun x => br (v2099 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [x.getD 0 0]) fun _ => T2710 (t := t) F s a b c (x.getD 0 0)) (T2710 (t := t) F s a b c (x.getD 0 0)) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2710_eq (r98 : Nat) : T2710 (t := t) F s a b c r98 = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 1))) fun x => br (v2102 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [AluOp.apply (.add 32) [x.getD 0 0, r98]]) fun _ => T2715 (t := t) F s a b c r98 (x.getD 0 0) (AluOp.apply (.add 32) [x.getD 0 0, r98])) (T2715 (t := t) F s a b c r98 (x.getD 0 0) (AluOp.apply (.add 32) [x.getD 0 0, r98])) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2715_eq (r98 r100 r101 : Nat) : T2715 (t := t) F s a b c r98 r100 r101 = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 2))) fun x => br (v2115 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [AluOp.apply (.add 32) [x.getD 0 0, r101]]) fun _ => T2730 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], AluOp.apply (.add 32) [AluOp.apply (.and 32) [r100, 65535], AluOp.apply (.and 32) [r98, 65535]]]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [r100, 16], AluOp.apply (.shr 32 false) [r98, 16]]]) (AluOp.apply (.add 32) [x.getD 0 0, r101])) (T2730 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], AluOp.apply (.add 32) [AluOp.apply (.and 32) [r100, 65535], AluOp.apply (.and 32) [r98, 65535]]]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [r100, 16], AluOp.apply (.shr 32 false) [r98, 16]]]) (AluOp.apply (.add 32) [x.getD 0 0, r101])) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2730_eq (x0 y0 z0 : Nat) : T2730 (t := t) F s a b c x0 y0 z0 = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 3))) fun x => br (v2122 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [AluOp.apply (.add 32) [x.getD 0 0, z0]]) fun _ => T2739 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0]) (AluOp.apply (.add 32) [x.getD 0 0, z0])) (T2739 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0]) (AluOp.apply (.add 32) [x.getD 0 0, z0])) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2739_eq (x0 y0 z0 : Nat) : T2739 (t := t) F s a b c x0 y0 z0 = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 4))) fun x => br (v2129 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [AluOp.apply (.add 32) [x.getD 0 0, z0]]) fun _ => T2748 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0]) (AluOp.apply (.add 32) [x.getD 0 0, z0])) (T2748 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0]) (AluOp.apply (.add 32) [x.getD 0 0, z0])) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2748_eq (x0 y0 z0 : Nat) : T2748 (t := t) F s a b c x0 y0 z0 = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 5))) fun x => br (v2136 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [AluOp.apply (.add 32) [x.getD 0 0, z0]]) fun _ => T2757 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0]) (AluOp.apply (.add 32) [x.getD 0 0, z0])) (T2757 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0]) (AluOp.apply (.add 32) [x.getD 0 0, z0])) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2757_eq (x0 y0 z0 : Nat) : T2757 (t := t) F s a b c x0 y0 z0 = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 6))) fun x => br (v2143 k t) (.act (.st (.sp .shared) 4 (win k t + (1176 + 0)) [AluOp.apply (.add 32) [x.getD 0 0, z0]]) fun _ => T2766 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0])) (T2766 (t := t) F s a b c (AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]) (AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0])) := by first | rfl | exact rfl
set_option maxRecDepth 100000 in
theorem T2766_eq (x0 y0 : Nat) : T2766 (t := t) F s a b c x0 y0 = .act (.ld (.sp .shared) 4 1 (win k t + (1144 + 4 * 7))) fun x => .act (.st (.sp .shared) 4 (win k t + (1180 + 0)) [AluOp.apply (.add 32) [AluOp.apply (.and 32) [x.getD 0 0, 65535], x0]]) fun _ => .act (.st (.sp .shared) 4 (win k t + (1184 + 0)) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [x.getD 0 0, 16], y0]]) fun _ => T2773 (t := t) F s a b c := by first | rfl | exact rfl
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat}
include h hρ

set_option maxRecDepth 100000 in
/-- The first thread's way: it adds up the eight counts, and stores the block's beginning on its way and the two sums at its end. -/
theorem Lw.pfx {F s a b c : Nat} {na te : Nat → Nat} (hr : r < 8) (hq : q = 0) (hna : ∀ j < 8, na j < 4096) (hte : ∀ j < 8, te j ≤ 2048) (hc : ∀ j < 8, HoldsV M (blk h hρ r) nmC (4 * j) (na j + 65536 * te j))
    (hrd : ∀ j < 8, ∀ l ∈ wv (blk h hρ r) nmC (4 * j), rd q l)
    (hX : Lw (eb h hρ r) M rd q Q n [.put (wv (blk h hρ r) nmP 0) (pre (fun j => na j + 65536 * te j) r), .put (wv (blk h hρ r) nmA 0) (pre na 8), .put (wv (blk h hρ r) nmE 0) (pre te 8)] (T2773 (t := tb h hρ r q) F s a b c)) :
    Lw (eb h hρ r) M rd q Q (n + 40) [] (((T2699 (t := tb h hρ r q) F s a b c).next []).next []) := by
  subst hq
  have h17 : v0 k (tb h hρ r 0) = r := blk_rk h hρ hr
  have h19 : v2 k (tb h hρ r 0) = 0 := th_val h (by omega)
  let S (i : Nat) := pre (fun j => na j + 65536 * te j) i
  let es (i : Nat) : List Eff := if r < i then [.put (wv (blk h hρ r) nmP 0) (S r)] else []
  have hS (i : Nat) (hi : i ≤ 8) : S i < 2 ^ 31 := by
    have (i : Nat) : i ≤ 8 → S i ≤ i * (4096 + 65536 * 2048) := by
      induction i with
      | zero => intro _; simp [S, pre]
      | succ i ih => intro hi; have h1 := ih (by omega); have h2 := hna i (by omega); have h3 := hte i (by omega); simp only [S] at *; rw [pre_succ]; omega
    have := this i hi
    have : i * (4096 + 65536 * 2048) ≤ 8 * (4096 + 65536 * 2048) := Nat.mul_le_mul_right _ hi
    omega
  have hA (i : Nat) (hi : i ≤ 8) : pre na i ≤ 32768 ∧ pre te i ≤ 16384 := by
    have (i : Nat) : i ≤ 8 → pre na i ≤ i * 4096 ∧ pre te i ≤ i * 2048 := by
      induction i with
      | zero => intro _; simp [pre]
      | succ i ih => intro hi; have h1 := ih (by omega); have h2 := hna i (by omega); have h3 := hte i (by omega); rw [pre_succ, pre_succ]; omega
    have := this i hi; omega
  have hoff (i : Nat) : ∀ j < 8, ∀ l ∈ wv (blk h hρ r) nmC (4 * j), ∀ y ∈ es i, l ∉ y.locs := fun j _ l hl y hy hl' => by
    simp only [es] at hy; split at hy
    · rw [List.mem_singleton.1 hy] at hl'
      obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; obtain ⟨_, _, e⟩ := wv_mem.1 hl'
      simp only [Loc.byte.injEq] at e; exact names4.2.2.2.1 e.1.symm
    · cases hy
  -- one count
  have ld {n i : Nat} {K : List Nat → Tree} (hi : i < 8) (hK : Lw (eb h hρ r) M rd 0 Q n (es (i + 1 - 1 + 1)) (K [na i + 65536 * te i])) : Lw (eb h hρ r) M rd 0 Q (n + 1) (es (i + 1)) (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r 0) + (1144 + 4 * i))) K) :=
    Lw.ldV h hρ (fun h1 h2 h3 => shLoc_C h1 h2 h3) (by omega) (by omega) (by omega) ⟨hc i hi, by have := hna i hi; have := hte i hi; omega⟩ (fun l hl => ⟨hrd i hi l hl, hoff _ i hi l hl⟩) hK
  -- the block's own store
  have st {n i x : Nat} {X : Tree} {w : Nat} (hi : i < 8) (hw : w = ind (¬r = i)) (hx : x = S i) (hX : Lw (eb h hρ r) M rd 0 Q n (es (i + 1)) X) : Lw (eb h hρ r) M rd 0 Q (n + 1) (es i) (br w (.act (.st (.sp .shared) 4 (win k (tb h hρ r 0) + (1176 + 0)) [x]) fun _ => X) X) := by
    subst hw hx
    refine Lw.br' (fun h0 => ?_) fun h0 => ?_
    · have h0 := not_not.1 (ind_eq.1 h0)
      subst h0
      refine Lw.stV h hρ (fun h1 h2 h3 => shLoc_P h1 h2 h3) (by omega) (by omega) (by omega) (by have := hS r (by omega); omega) ?_
      have e1 : es r = [] := ite_eq_right (by omega)
      have e2 : es (r + 1) = [.put (wv (blk h hρ r) nmP 0) (S r)] := ite_eq_left (by omega)
      rw [e1, List.nil_append, ← e2]; exact hX
    · have h0 := ind_ne.1 h0
      have : es i = es (i + 1) := by simp only [es]; by_cases h : r < i <;> simp [h] <;> omega
      rw [this]; exact hX.mono (by omega)
  have ne (i : Nat) (hi : i < 8) : AluOp.apply (.setp .ne 32 false) [r, i] = ind (¬r = i) := by rw [a_ne]; exact ind_iff (by omega)
  have lo (i : Nat) (hi : i < 8) : AluOp.apply (.and 32) [na i + 65536 * te i, 65535] = na i := by have := hna i hi; have := hte i hi; rw [a_and, show 65535 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hi' (i : Nat) (hi : i < 8) : AluOp.apply (.shr 32 false) [na i + 65536 * te i, 16] = te i := by have := hna i hi; have := hte i hi; rw [a_shr, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have add (x y : Nat) (hxy : y + x < 2 ^ 32) : AluOp.apply (.add 32) [x, y] = y + x := by rw [a_add]; omega
  have e0 : es 0 = [] := rfl
  have ps (f : Nat → Nat) : pre f 0 = 0 := rfl
  have sS (i : Nat) (hi : i < 8) (z : Nat) (hz : z = S i) : AluOp.apply (.add 32) [na i + 65536 * te i, z] = S (i + 1) := by
    subst hz; have h1 := hS (i + 1) (by omega); have h2 : S (i + 1) = S i + (na i + 65536 * te i) := pre_succ; rw [a_add]; omega
  have sA (i : Nat) (hi : i < 8) (z : Nat) (hz : z = pre na i) : AluOp.apply (.add 32) [na i, z] = pre na (i + 1) := by
    subst hz; have h1 := (hA (i + 1) (by omega)).1; have h2 : pre na (i + 1) = pre na i + na i := pre_succ; rw [a_add]; omega
  have sE (i : Nat) (hi : i < 8) (z : Nat) (hz : z = pre te i) : AluOp.apply (.add 32) [te i, z] = pre te (i + 1) := by
    subst hz; have h1 := (hA (i + 1) (by omega)).2; have h2 : pre te (i + 1) = pre te i + te i := pre_succ; rw [a_add]; omega
  have one (f : Nat → Nat) : f 0 = pre f 1 := by simp [pre]
  rw [T2699_next', v52, h19, show AluOp.apply (.setp .ne 32 false) [0, 0] = 0 from by decide, br_zero rfl, ← e0]
  refine (st (n := n + 38) (by omega) (by rw [v31, h17]; exact ne 0 (by omega)) rfl ?_).mono (by omega)
  rw [T2706_eq]
  refine ld (n := n + 37) (i := 0) (by omega) ?_
  simp only [List.getD_cons_zero]
  refine st (n := n + 36) (i := 1) (by omega) (by rw [v2099, h17]; exact ne 1 (by omega)) (one fun j => na j + 65536 * te j) ?_
  rw [T2710_eq]
  refine ld (n := n + 35) (i := 1) (by omega) ?_
  simp only [List.getD_cons_zero, sS 1 (by omega) _ (one fun j => na j + 65536 * te j)]
  refine st (n := n + 34) (i := 2) (by omega) (by rw [v2102, h17]; exact ne 2 (by omega)) rfl ?_
  rw [T2715_eq]
  refine ld (n := n + 33) (i := 2) (by omega) ?_
  simp only [List.getD_cons_zero, sS 2 (by omega) _ rfl, lo 2 (by omega), lo 1 (by omega), lo 0 (by omega), hi' 2 (by omega), hi' 1 (by omega), hi' 0 (by omega), sA 1 (by omega) _ (one na), sE 1 (by omega) _ (one te), sA 2 (by omega) _ rfl, sE 2 (by omega) _ rfl]
  refine st (n := n + 32) (i := 3) (by omega) (by rw [v2115, h17]; exact ne 3 (by omega)) rfl ?_
  rw [T2730_eq]
  refine ld (n := n + 31) (i := 3) (by omega) ?_
  simp only [List.getD_cons_zero, sS 3 (by omega) _ rfl, lo 3 (by omega), hi' 3 (by omega), sA 3 (by omega) _ rfl, sE 3 (by omega) _ rfl]
  refine st (n := n + 30) (i := 4) (by omega) (by rw [v2122, h17]; exact ne 4 (by omega)) rfl ?_
  rw [T2739_eq]
  refine ld (n := n + 29) (i := 4) (by omega) ?_
  simp only [List.getD_cons_zero, sS 4 (by omega) _ rfl, lo 4 (by omega), hi' 4 (by omega), sA 4 (by omega) _ rfl, sE 4 (by omega) _ rfl]
  refine st (n := n + 28) (i := 5) (by omega) (by rw [v2129, h17]; exact ne 5 (by omega)) rfl ?_
  rw [T2748_eq]
  refine ld (n := n + 27) (i := 5) (by omega) ?_
  simp only [List.getD_cons_zero, sS 5 (by omega) _ rfl, lo 5 (by omega), hi' 5 (by omega), sA 5 (by omega) _ rfl, sE 5 (by omega) _ rfl]
  refine st (n := n + 26) (i := 6) (by omega) (by rw [v2136, h17]; exact ne 6 (by omega)) rfl ?_
  rw [T2757_eq]
  refine ld (n := n + 25) (i := 6) (by omega) ?_
  simp only [List.getD_cons_zero, sS 6 (by omega) _ rfl, lo 6 (by omega), hi' 6 (by omega), sA 6 (by omega) _ rfl, sE 6 (by omega) _ rfl]
  refine st (n := n + 24) (i := 7) (by omega) (by rw [v2143, h17]; exact ne 7 (by omega)) rfl ?_
  rw [T2766_eq]
  refine ld (n := n + 23) (i := 7) (by omega) ?_
  simp only [List.getD_cons_zero, lo 7 (by omega), hi' 7 (by omega), sA 7 (by omega) _ rfl, sE 7 (by omega) _ rfl]
  have a8 : pre na (7 + 1) ≤ 32768 ∧ pre te (7 + 1) ≤ 16384 := hA 8 (by omega)
  refine Lw.stV h hρ (n := n + 22) (fun h1 h2 h3 => shLoc_A h1 h2 h3) (by omega) (by omega) (by omega) (by omega) (Lw.stV h hρ (n := n + 21) (fun h1 h2 h3 => shLoc_E h1 h2 h3) (by omega) (by omega) (by omega) (by omega) ?_)
  have e8 : es (7 + 1) = [.put (wv (blk h hρ r) nmP 0) (S r)] := ite_eq_left (by omega)
  rw [e8]
  exact hX.mono (by omega)

omit h hρ in
theorem T2773_bar {t : Thread k} {F s a b c : Nat} : ∃ K, T2773 (t := t) F s a b c = .act (.bar 9609) K := ⟨_, rfl⟩

/-- The three words that a block's first thread writes. -/
def W4 (c : Nat) (l : Loc) : Prop := l ∈ wv c nmP 0 ∨ l ∈ wv c nmA 0 ∨ l ∈ wv c nmE 0

/-- **The fourth step's first phase**: in every block the first thread adds up the eight counts. -/
theorem pfx4 {F s a b' c' B n b : Nat} {first : Bool} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} {na te : Nat → Nat} (hr : r < 8) (hna : ∀ j < 8, na j < 4096) (hte : ∀ j < 8, te j ≤ 2048) (hc : ∀ j < 8, HoldsV M (blk h hρ r) nmC (4 * j) (na j + 65536 * te j))
    (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ l, W4 (blk h hρ r) l → O l) (hrd : ∀ j < 8, ∀ l ∈ wv (blk h hρ r) nmC (4 * j), rd l)
    (hT : ∀ q < 1024, Ts q = ((T2699 (t := tb h hρ r q) F s a b' c').next []).next [])
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → (∀ l, ¬W4 (blk h hρ r) l → M' l = M l) → HoldsV M' (blk h hρ r) nmP 0 (pre (fun j => na j + 65536 * te j) r) → HoldsV M' (blk h hρ r) nmA 0 (pre na 8) → HoldsV M' (blk h hρ r) nmE 0 (pre te 8) →
      (∀ q < 1024, Ts q = (T2773 (t := tb h hρ r q) F s a b' c').next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D first (B + 42) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D first (B + 42) Fin (n + 1) b M Ts := by
  let Te (q : Nat) : Tree := T2773 (t := tb h hρ r q) F s a b' c'
  let L3 : List Eff := [.put (wv (blk h hρ r) nmP 0) (pre (fun j => na j + 65536 * te j) r), .put (wv (blk h hρ r) nmA 0) (pre na 8), .put (wv (blk h hρ r) nmE 0) (pre te 8)]
  let lg (q : Nat) : List Eff := if q = 0 then L3 else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ e ∈ L3 := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, he⟩
    · cases he
  have h19 {q : Nat} (hq : q < 1024) : v52 k (tb h hρ r q) = ind (¬q = 0) := by rw [v52, show v2 k (tb h hρ r q) = q from th_val h hq, a_ne]; exact ind_iff (by omega)
  have dj {nm nm' : String} (hne : nm ≠ nm') {o o' : Nat} : Disj (wv (blk h hρ r) nm o) (wv (blk h hρ r) nm' o') := fun l h1 h2 => by
    obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; exact hne e.1
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := names4
  have hCW {j : Nat} {l : Loc} (hl : l ∈ wv (blk h hρ r) nmC (4 * j)) : ¬W4 (blk h hρ r) l := by
    rintro (h1 | h1 | h1)
    · exact dj n4 l h1 hl
    · exact dj n5 l h1 hl
    · exact dj n6 l h1 hl
  have hbar {q : Nat} : (Te q).rests ∧ (Te q).halts := by obtain ⟨K, e⟩ := T2773_bar (t := tb h hρ r q) (F := F) (s := s) (a := a) (b := b') (c := c'); simp only [Te]; rw [e]; exact ⟨rfl, rfl⟩
  have inW {nm : String} {a0 : Nat} {x : Nat} {q : Nat} (hv : ∀ {al c o : Nat}, o < 4 → 4 % al = 0 → o % al = 0 → shLoc al c (a0 + o) = some (.byte nm (some (c, none)) o)) (ha : a0 + 4 ≤ 1280) (hW : ∀ l ∈ wv (blk h hρ r) nm 0, W4 (blk h hρ r) l) (h0 : q = 0) :
      (Act.st (.sp .shared) 4 (win k (tb h hρ r q) + (a0 + 0)) [x]).into (eb h hρ r q) (fun l => q = 0 ∧ W4 (blk h hρ r) l) := fun fps he fp hf l hl => by
    replace he : (eb h hρ r q).elems (.sp .shared) 4 1 _ = some fps := he
    rw [elems_v h hρ hv ha (by omega) (by omega)] at he
    cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨h0, hW l hl⟩
  refine Cta.phase (B := B + 42) (R := fun q l => q = 0 ∧ W4 (blk h hρ r) l) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Te q) hO (fun l _ h1 h2 => hD l h1 h2) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl hs hO' hput htick => ?_
  · rw [hT q hq, T2699_next', h19 hq]
    have fX : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ W4 (blk h hρ r) l) (fun _ => False) [] (0 + 1024 * 0) 0 (Te q) := by obtain ⟨K, e⟩ := T2773_bar (t := tb h hρ r q) (F := F) (s := s) (a := a) (b := b') (c := c'); simp only [Te]; rw [e]; exact .inl rfl
    refine Free.br' (fun hc => ?_) fun _ => fX
    have h0 := not_not.1 (ind_eq.1 hc)
    have fst {x w : Nat} {X : Tree} (hX : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ W4 (blk h hρ r) l) (fun _ => False) [] (0 + 1024 * 0) 0 X) : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ W4 (blk h hρ r) l) (fun _ => False) [] (0 + 1024 * 0) 0 (br w (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1176 + 0)) [x]) fun _ => X) X) :=
      Free.br' (fun _ => .inr (.inl ⟨inW (fun h1 h2 h3 => shLoc_P h1 h2 h3) (by omega) (fun l hl => .inl hl) h0, fun _ _ => hX⟩)) fun _ => hX
    refine fst ?_
    rw [T2706_eq]; refine .inr (.inl ⟨trivial, fun x _ => fst ?_⟩)
    rw [T2710_eq]; refine .inr (.inl ⟨trivial, fun x _ => fst ?_⟩)
    rw [T2715_eq]; refine .inr (.inl ⟨trivial, fun x _ => fst ?_⟩)
    rw [T2730_eq]; refine .inr (.inl ⟨trivial, fun x _ => fst ?_⟩)
    rw [T2739_eq]; refine .inr (.inl ⟨trivial, fun x _ => fst ?_⟩)
    rw [T2748_eq]; refine .inr (.inl ⟨trivial, fun x _ => fst ?_⟩)
    rw [T2757_eq]; refine .inr (.inl ⟨trivial, fun x _ => fst ?_⟩)
    rw [T2766_eq]
    exact .inr (.inl ⟨trivial, fun x _ => .inr (.inl ⟨inW (fun h1 h2 h3 => shLoc_A h1 h2 h3) (by omega) (fun l hl => .inr (.inl hl)) h0, fun _ _ => .inr (.inl ⟨inW (fun h1 h2 h3 => shLoc_E h1 h2 h3) (by omega) (fun l hl => .inr (.inr hl)) h0, fun _ _ => fX⟩)⟩)⟩)
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 41) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact hbar.2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1]
    by_cases h0 : q' = 0
    · exact (Lw.pfx h hρ (n := 0) hr h0 hna hte hc (fun j hj l hl => ⟨hrd j hj l hl, fun h1 h2 => hD l h1 h2, id, by simp, fun _ _ _ h1 => hCW hl h1.2⟩) (.stop ⟨by simp only [lg]; rw [ite_eq_left h0], rfl⟩ hbar.1)).mono (by omega)
    · rw [T2699_next', h19 hq1, br_yes h0]
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right h0], rfl⟩ hbar.1
  · rw [hP.1]; intro e he
    obtain ⟨_, he⟩ := mem he
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨wv_nodup, fun l hl => hOw l (.inl hl)⟩
    · exact ⟨wv_nodup, fun l hl => hOw l (.inr (.inl hl))⟩
    · exact ⟨wv_nodup, fun l hl => hOw l (.inr (.inr hl))⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      have hx := (mem hx).2; have hy := (mem hy).2
      simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      exacts [.inr ⟨rfl, rfl⟩, .inl (dj n1), .inl (dj n2), .inl (dj n1.symm), .inr ⟨rfl, rfl⟩, .inl (dj n3), .inl (dj n2.symm), .inl (dj n3.symm), .inr ⟨rfl, rfl⟩]
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · have e0 : es 0 = L3 := by rw [(hP 0 (by omega)).1]; exact ite_eq_left rfl
    refine .inr ⟨⟨9609, fun q hq => by rw [(hP q hq).2]; exact T2773_bar⟩, fun Ts'' hT'' => next M' Ts'' hpl (fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩
    · rw [(hP q hq).1] at hx
      have hx := (mem hx).2
      simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hl (.inl hl')
      · exact hl (.inr (.inl hl'))
      · exact hl (.inr (.inr hl'))
    · exact hput 0 (by omega) (wv (blk h hρ r) nmP 0) _ (by rw [e0]; exact .head _) j _ (by simp [wv, hj])
    · exact hput 0 (by omega) (wv (blk h hρ r) nmA 0) _ (by rw [e0]; exact .tail _ (.head _)) j _ (by simp [wv, hj])
    · exact hput 0 (by omega) (wv (blk h hρ r) nmE 0) _ (by rw [e0]; exact .tail _ (.tail _ (.head _))) j _ (by simp [wv, hj])
end
end Lachesis.TopK
#print axioms Lachesis.TopK.pfx4
