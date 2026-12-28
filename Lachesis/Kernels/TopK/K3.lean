import Kernels.TopK.K2

/-! # The endings: the counts' sums, and who stores which index where -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- The first thread's way from the `j`-th count on (`2 ≤ j`), `L` and `H` the sums so far of the lower and of the upper halves: it stores the beginning of block `ro`'s part on its way, and at last how many are above in all. -/
def pfR (w ro : Nat) (X : Tree) : Nat → Nat → Nat → Nat → Tree
  | 0, _, _, _ => X
  | 1, j, L, H => .act (.ld (.sp .shared) 4 1 (w + (1024 + 4 * j))) fun a =>
      let Y := .act (.ld (.sp .shared) 2 1 (w + 1052)) fun b => .act (.st (.sp .shared) 4 (w + 1060) [(AluOp.add 32).apply [b.getD 0 0, (AluOp.add 32).apply [(AluOp.and 32).apply [a.getD 0 0, 65535], L]]]) fun _ => X
      br ((AluOp.setp Cmp.ne 32 false).apply [ro, j + 1]) (.act (.st (.sp .shared) 4 (w + 1056) [(AluOp.or 32).apply [(AluOp.and 32).apply [(AluOp.add 32).apply [a.getD 0 0, (AluOp.shl 32).apply [H, 16]], 4294901760], (AluOp.add 32).apply [(AluOp.and 32).apply [a.getD 0 0, 65535], L]]]) fun _ => Y) Y
  | n + 2, j, L, H => .act (.ld (.sp .shared) 4 1 (w + (1024 + 4 * j))) fun a =>
      let L' := (AluOp.add 32).apply [(AluOp.and 32).apply [a.getD 0 0, 65535], L]
      let H' := (AluOp.add 32).apply [(AluOp.shr 32 false).apply [a.getD 0 0, 16], H]
      br ((AluOp.setp Cmp.ne 32 false).apply [ro, j + 1]) (.act (.st (.sp .shared) 4 (w + 1056) [(AluOp.or 32).apply [(AluOp.shl 32).apply [H', 16], L']]) fun _ => pfR w ro X (n + 1) (j + 1) L' H') (pfR w ro X (n + 1) (j + 1) L' H')
def pfN (w ro : Nat) (X : Tree) : Tree :=
  let P1 : Tree := .act (.ld (.sp .shared) 4 1 (w + (1024 + 4 * 0))) fun a =>
    let P2 : Tree := pfR w ro X 6 1 ((AluOp.and 32).apply [a.getD 0 0, 65535]) ((AluOp.shr 32 false).apply [a.getD 0 0, 16])
    br ((AluOp.setp Cmp.ne 32 false).apply [ro, 1]) (.act (.st (.sp .shared) 4 (w + 1056) [a.getD 0 0]) fun _ => P2) P2
  br ((AluOp.setp Cmp.ne 32 false).apply [ro, 0]) (.act (.st (.sp .shared) 4 (w + 1056) [0]) fun _ => P1) P1

/-- The loop over the block's chosen: the index at `ptr` goes to place `g` of the output; `X` follows. -/
def chT (ob s : Nat) (X : Tree) : Nat → Nat → Nat → Nat → Tree
  | 0, _, _, _ => .more
  | m + 1, ptr, g, c =>
    let Y := br ((AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [c, 1], 0]) X (chT ob s X m ((AluOp.add 32).apply [ptr, 4096]) ((AluOp.add 32).apply [g, 1024]) ((AluOp.add 32).apply [c, 1]))
    .tau (br ((AluOp.setp Cmp.gt 32 false).apply [g, 2047]) (.act (.ld (.sp .shared) 4 1 (dis 32 ptr 0)) fun x => .act (.st (.sp .global) 4 (dis 64 ((AluOp.add 64).apply [ob, (AluOp.mulWide 32 false).apply [g, 4]]) 0) [(AluOp.add 32).apply [x.getD 0 0, s]]) fun _ => Y) Y)
/-- The loop over the block's ties, those before `lim`. -/
noncomputable def tiT (ob s lim : Nat) (X : Tree) : Nat → Nat → Nat → Nat → Tree
  | 0, _, _, _ => .more
  | m + 1, q, ptr, g =>
    let Y := br ((AluOp.setp Cmp.gt 32 false).apply [lim, (AluOp.add 32).apply [q, 1024]]) X (tiT ob s lim X m ((AluOp.add 32).apply [q, 1024]) ((AluOp.add 32).apply [ptr, 4096]) ((AluOp.add 32).apply [g, 1024]))
    .tau (br ((AluOp.setp Cmp.gt 32 false).apply [g, 2047]) (.act (.ld (.sp .shared) 4 1 (dis 32 ptr 0)) fun x => .act (.st (.sp .global) 4 (dis 64 ((AluOp.add 64).apply [ob, (AluOp.mulWide 32 false).apply [g, 4]]) 0) [(AluOp.add 32).apply [x.getD 0 0, s]]) fun _ => Y) Y)
/-- What is stored of the ties, `hi` the block's beginning among them, `tot` how many are above in all. -/
noncomputable def tyN (F ob s rm q pt ne hi tot : Nat) (X : Tree) : Tree :=
  br ((AluOp.or 1).apply [(AluOp.setp Cmp.le 32 false).apply [rm, hi], (AluOp.setp Cmp.le 32 false).apply [(AluOp.min 32 false).apply [ne, (AluOp.sub 32).apply [rm, hi]], q]])
    (tiT ob s ((AluOp.min 32 false).apply [ne, (AluOp.sub 32).apply [rm, hi]]) X F q pt ((AluOp.add 32).apply [(AluOp.add 32).apply [q, tot], hi])) X
/-- The chosen's part; `Md` is what follows its first loop, or takes its place. -/
def emN (F ob s na q p0 lo : Nat) (Md : Nat → Tree) (X : Tree) : Tree :=
  let cn := (AluOp.add 32).apply [na, (AluOp.not 32).apply [q]]
  br ((AluOp.setp Cmp.ge 32 false).apply [q, na]) (br ((AluOp.setp Cmp.eq 32 false).apply [(AluOp.and 32).apply [cn, 3072], 3072])
    (chT ob s (Md ((AluOp.or 32).apply [q, (AluOp.and 32).apply [(AluOp.shl 32).apply [(AluOp.add 32).apply [(AluOp.shr 32 false).apply [cn, 10], 1], 10], 3072]])) F p0 ((AluOp.add 32).apply [q, lo]) ((AluOp.neg 32).apply [(AluOp.and 32).apply [(AluOp.add 32).apply [(AluOp.shr 32 false).apply [cn, 10], 1], 3]])) (Md q)) X

section
variable {t : Thread k}
omit [Behind] in
theorem chT_eq {ob s : Nat} {X : Tree} {m ptr g c : Nat} : chT ob s X (m + 1) ptr g c = .tau (br ((AluOp.setp Cmp.gt 32 false).apply [g, 2047]) (.act (.ld (.sp .shared) 4 1 (dis 32 ptr 0)) fun x => .act (.st (.sp .global) 4 (dis 64 ((AluOp.add 64).apply [ob, (AluOp.mulWide 32 false).apply [g, 4]]) 0) [(AluOp.add 32).apply [x.getD 0 0, s]]) fun _ =>
    br ((AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [c, 1], 0]) X (chT ob s X m ((AluOp.add 32).apply [ptr, 4096]) ((AluOp.add 32).apply [g, 1024]) ((AluOp.add 32).apply [c, 1])))
      (br ((AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [c, 1], 0]) X (chT ob s X m ((AluOp.add 32).apply [ptr, 4096]) ((AluOp.add 32).apply [g, 1024]) ((AluOp.add 32).apply [c, 1])))) := rfl
omit [Behind] in
theorem tiT_eq {ob s lim : Nat} {X : Tree} {m q ptr g : Nat} : tiT ob s lim X (m + 1) q ptr g = .tau (br ((AluOp.setp Cmp.gt 32 false).apply [g, 2047]) (.act (.ld (.sp .shared) 4 1 (dis 32 ptr 0)) fun x => .act (.st (.sp .global) 4 (dis 64 ((AluOp.add 64).apply [ob, (AluOp.mulWide 32 false).apply [g, 4]]) 0) [(AluOp.add 32).apply [x.getD 0 0, s]]) fun _ =>
    br ((AluOp.setp Cmp.gt 32 false).apply [lim, (AluOp.add 32).apply [q, 1024]]) X (tiT ob s lim X m ((AluOp.add 32).apply [q, 1024]) ((AluOp.add 32).apply [ptr, 4096]) ((AluOp.add 32).apply [g, 1024])))
      (br ((AluOp.setp Cmp.gt 32 false).apply [lim, (AluOp.add 32).apply [q, 1024]]) X (tiT ob s lim X m ((AluOp.add 32).apply [q, 1024]) ((AluOp.add 32).apply [ptr, 4096]) ((AluOp.add 32).apply [g, 1024])))) := rfl

/-- What the block's threads send out of its `A` chosen indices `I` from `pa` on, those within the row's 2,048. -/
def cgL (k : KLaunch) (ρ A pa s : Nat) (I : Nat → Nat) (q : Nat) : List Eff := (if q < A ∧ pa + q < 2048 then [.put (outw k ρ (pa + q)) (I q + s)] else []) ++ if q + 1024 < A ∧ pa + (q + 1024) < 2048 then [.put (outw k ρ (pa + (q + 1024))) (I (q + 1024) + s)] else []
omit [Behind] in
theorem mem_cgL {ρ A pa s i : Nat} {I : Nat → Nat} (hi : i < A) (h1 : i < 2048) (h2 : pa + i < 2048) : .put (outw k ρ (pa + i)) (I i + s) ∈ cgL k ρ A pa s I (i % 1024) := by
  unfold cgL
  rcases Nat.lt_or_ge i 1024 with h | h
  · rw [Nat.mod_eq_of_lt h]; exact List.mem_append_left _ (by rw [ite_eq_left ⟨hi, h2⟩]; exact .head _)
  · rw [show i % 1024 = i - 1024 by omega, show i - 1024 + 1024 = i by omega]; exact List.mem_append_right _ (by rw [ite_eq_left ⟨hi, h2⟩]; exact .head _)
omit [Behind] in
theorem cgL_mem {ρ A pa s q : Nat} {I : Nat → Nat} {e : Eff} (he : e ∈ cgL k ρ A pa s I q) : ∃ i < A, pa + i < 2048 ∧ e = .put (outw k ρ (pa + i)) (I i + s) := by
  unfold cgL at he
  rcases List.mem_append.1 he with he | he <;> split at he
  · exact ⟨q, ‹_ ∧ _›.1, ‹_ ∧ _›.2, List.mem_singleton.1 he⟩
  · cases he
  · exact ⟨q + 1024, ‹_ ∧ _›.1, ‹_ ∧ _›.2, List.mem_singleton.1 he⟩
  · cases he
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

omit [Behind] in
/-- One index goes out, if its place, as its test finds, is within the row's 2,048. -/
theorem Lw.chB {o g p s : Nat} {X : Tree} {a : Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0) (hr : r < 8) (hg : g < 2 ^ 32) (hM : Holds4 M (blk h hρ r) o p) (hp : p + s < 2 ^ 32) (hrd : ∀ l ∈ wd (blk h hρ r) o, rd q l ∧ ∀ y ∈ es, l ∉ y.locs)
    (hX : Lw (eb h hρ r) M rd q Q n (es ++ if g < 2048 then [.put (outw k ρ g) (p + s)] else []) X) :
    Lw (eb h hρ r) M rd q Q (n + 2) es (br (AluOp.apply (.setp .gt 32 false) [g, 2047]) (.act (.ld (.sp .shared) 4 1 a) fun x => .act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k (tb h hρ r q), AluOp.apply (.mulWide 32 false) [g, 4]]) 0) [AluOp.apply (.add 32) [x.getD 0 0, s]]) fun _ => X) X) := by
  rw [a_gtu, Nat.mod_eq_of_lt hg]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    rw [ite_eq_left (by omega)] at hX
    rw [ha]
    refine Lw.ldR h hρ (n := n + 1) (o := o) (m := 1) (x := fun _ => p) rfl (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ?_) ?_
    · obtain rfl : i = 0 := by omega
      exact hM
    · obtain rfl : i = 0 := by omega
      exact hrd l hl
    · rw [out_adrR h hρ (by omega)]
      simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, show AluOp.apply (.add 32) [p, s] = p + s from ad_eq hp]
      refine .st (fps := [outw k ρ g]) (out_elems h _ hρ (by omega) rfl) (List.pairwise_singleton _ _) ?_
      have e : (p + s) % 4294967296 = p + s := Nat.mod_eq_of_lt hp
      simpa [e] using hX
  · have hc := ind_ne.1 hc
    rw [ite_eq_right (by omega), List.append_nil] at hX
    exact hX.mono (by omega)

omit [Behind] in
/-- The loop over the ties, run. -/
theorem Lw.tyN {F s rm ne hi tot : Nat} {J : Nat → Nat} {X : Tree} (hF : 2 ≤ F) (hr : r < 8) (hq : q < 1024) (hrm : rm ≤ 2048) (hne : ne < 2 ^ 32) (hhi : hi ≤ 65536) (htot : tot ≤ 65536) (hJ : ∀ i < min ne (rm - hi), Holds4 M (blk h hρ r) (528 + 4 * i) (J i) ∧ J i + s < 2 ^ 32)
    (hrd : ∀ i < min ne (rm - hi), ∀ l ∈ wd (blk h hρ r) (528 + 4 * i), rd q l) (hes : ∀ y ∈ es, ∀ l ∈ y.locs, Mine k ρ l) (hX : Lw (eb h hρ r) M rd q Q n (es ++ cgL k ρ (min ne (rm - hi)) (tot + hi) s J q) X) :
    Lw (eb h hρ r) M rd q Q (n + 6) es (TopK.tyN F (obase k (tb h hρ r q)) s rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) ne hi tot X) := by
  have hw := win_r h hρ (q := q) hr
  have h41 := s41 h (tb h hρ r q)
  unfold TopK.tyN
  by_cases hc0 : rm ≤ hi
  · have e : cgL k ρ (min ne (rm - hi)) (tot + hi) s J q = [] := by unfold cgL; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    rw [e, List.append_nil] at hX
    rw [br_pos (fun h' => by have := (or1_zero.1 h').1; rw [a_leu] at this; rw [ind_mod] at this; omega)]
    exact hX.mono (by omega)
  have e1 : (AluOp.sub 32).apply [rm, hi] = rm - hi := sb_eq (by omega) (by omega)
  have e2 : (AluOp.min 32 false).apply [ne, rm - hi] = min ne (rm - hi) := minU hne (by omega)
  have e3 : (AluOp.add 32).apply [(AluOp.add 32).apply [q, tot], hi] = tot + hi + q := by rw [a_add, a_add]; omega
  rw [e1, e2, e3]
  generalize hl : min ne (rm - hi) = lim at *
  by_cases hc1 : lim ≤ q
  · have e : cgL k ρ lim (tot + hi) s J q = [] := by unfold cgL; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    rw [e, List.append_nil] at hX
    rw [br_pos (fun h' => by have := (or1_zero.1 h').2; rw [a_leu] at this; rw [ind_mod] at this; omega)]
    exact hX.mono (by omega)
  rw [br_zero (or1_zero.2 ⟨by rw [a_leu, ind_mod]; omega, by rw [a_leu, ind_mod]; omega⟩)]
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  have one {i n : Nat} {es : List Eff} {Y : Tree} (hil : i < lim) (hi2 : i < 2048) (hes : ∀ y ∈ es, ∀ l ∈ y.locs, Mine k ρ l) (hY : Lw (eb h hρ r) M rd q Q n (es ++ if i < lim ∧ tot + hi + i < 2048 then [.put (outw k ρ (tot + hi + i)) (J i + s)] else []) Y) :
      Lw (eb h hρ r) M rd q Q (n + 2) es (br ((AluOp.setp Cmp.gt 32 false).apply [tot + hi + i, 2047]) (.act (.ld (.sp .shared) 4 1 (dis 32 (win k (tb h hρ r q) + (1280 + (528 + 4 * i))) 0)) fun x => .act (.st (.sp .global) 4 (dis 64 ((AluOp.add 64).apply [obase k (tb h hρ r q), (AluOp.mulWide 32 false).apply [tot + hi + i, 4]]) 0) [(AluOp.add 32).apply [x.getD 0 0, s]]) fun _ => Y) Y) := by
    rw [← h41]
    refine Lw.chB h hρ (n := n) (o := 528 + 4 * i) (p := J i) (g := tot + hi + i) (dis0 (by omega)) (by omega) (by omega) hr (by omega) (hJ i hil).1 (hJ i hil).2 (fun l hl => ⟨hrd i hil l hl, fun y hy hl' => mine_off h hρ hl (hes y hy l hl')⟩) ?_
    by_cases hg : tot + hi + i < 2048
    · rw [ite_eq_left ⟨hil, hg⟩] at hY; rw [ite_eq_left hg]; exact hY
    · rw [ite_eq_right (fun h' => hg h'.2)] at hY; rw [ite_eq_right hg]; exact hY
  rw [tiT_eq]
  refine .tau (one (i := q) (n := n + 3) (by omega) (by omega) hes ?_)
  have e4 : (AluOp.add 32).apply [q, 1024] = q + 1024 := ad_eq (by omega)
  rw [e4, a_gtu, Nat.mod_eq_of_lt (show q + 1024 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show lim < 2 ^ 32 by omega)]
  have hes' : ∀ y ∈ es ++ (if q < lim ∧ tot + hi + q < 2048 then [Eff.put (outw k ρ (tot + hi + q)) (J q + s)] else []), ∀ l ∈ y.locs, Mine k ρ l := fun y hy l hl => by
    rcases List.mem_append.1 hy with hy | hy
    · exact hes y hy l hl
    · split at hy
      · rw [List.mem_singleton.1 hy] at hl; exact outw_mine h hρ ‹_ ∧ _›.2 l hl
      · cases hy
  unfold cgL at hX
  rw [← List.append_assoc] at hX
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    rw [ite_eq_right (show ¬(q + 1024 < lim ∧ tot + hi + (q + 1024) < 2048) by omega), List.append_nil] at hX
    exact hX.mono (by omega)
  · have hc := ind_ne.1 hc
    rw [show (AluOp.add 32).apply [win k (tb h hρ r q) + (1280 + (528 + 4 * q)), 4096] = win k (tb h hρ r q) + (1280 + (528 + 4 * (q + 1024))) by rw [a_add]; omega, show (AluOp.add 32).apply [tot + hi + q, 1024] = tot + hi + (q + 1024) by rw [a_add]; omega, tiT_eq]
    refine .tau (one (i := q + 1024) (n := n) (by omega) (by omega) hes' ?_)
    rw [show (AluOp.add 32).apply [q + 1024, 1024] = q + 2048 from ad_eq (by omega), a_gtu, br_not (by omega)]
    exact hX

set_option maxRecDepth 100000 in
omit [Behind] in
/-- The chosen's part, run: at most 2,047 of them. -/
theorem Lw.emN {F s na lo : Nat} {I : Nat → Nat} {Md : Nat → Tree} {X : Tree} (hF : 2 ≤ F) (hr : r < 8) (hq : q < 1024) (hna : na ≤ 2047) (hlo : lo + na ≤ 2047) (hMd : q < na → ∀ i, Md i = X) (hI : ∀ i < na, Holds4 M (blk h hρ r) (148096 + 4 * i) (I i) ∧ I i + s < 2 ^ 32)
    (hrd : ∀ i < na, ∀ l ∈ wd (blk h hρ r) (148096 + 4 * i), rd q l) (hX : Lw (eb h hρ r) M rd q Q n (cgL k ρ na lo s I q) X) :
    Lw (eb h hρ r) M rd q Q (n + 6) [] (TopK.emN F (obase k (tb h hρ r q)) s na q (win k (tb h hρ r q) + (1280 + (148096 + 4 * q))) lo Md X) := by
  have hw := win_r h hρ (q := q) hr
  have h41 := s41 h (tb h hρ r q)
  unfold TopK.emN
  dsimp only
  rw [a_geu, Nat.mod_eq_of_lt (show na < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  swap
  · have hc := ind_ne.1 hc
    have e : cgL k ρ na lo s I q = [] := by unfold cgL; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    rw [e] at hX; exact hX.mono (by omega)
  have hc := ind_eq.1 hc
  have ey : (AluOp.add 32).apply [na, (AluOp.not 32).apply [q]] = na - 1 - q := by
    simp only [AluOp.apply]; rw [Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
    change (na + (2 ^ 32 - 1 - q)) % 2 ^ 32 = _; omega
  have e2 : (AluOp.shr 32 false).apply [na - 1 - q, 10] = (na - 1 - q) / 1024 := by rw [a_shr, show Nat.min (10 % 2 ^ 32) 32 = 10 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have e3 : (AluOp.and 32).apply [na - 1 - q, 3072] = (na - 1 - q) / 1024 % 4 * 1024 := by rw [a_and, show 3072 = (2 ^ 2 - 1) * 2 ^ 10 from rfl, and_mid]; omega
  have e4 : (AluOp.setp Cmp.eq 32 false).apply [(na - 1 - q) / 1024 % 4 * 1024, 3072] = 0 := by rw [a_eq, ind_eq]; omega
  have e6 : (AluOp.add 32).apply [q, lo] = lo + q := by rw [a_add]; omega
  have e7 : (AluOp.and 32).apply [(AluOp.add 32).apply [(na - 1 - q) / 1024, 1], 3] = (na - 1 - q) / 1024 + 1 := by
    rw [a_add, a_and, show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hneg (m : Nat) (h : 0 < m ∧ m ≤ 2) : (AluOp.neg 32).apply [m] = 2 ^ 32 - m := by obtain ⟨h1, h2⟩ := h; interval_cases m <;> rfl
  rw [ey, e3, e4, br_zero rfl, e2, e6, e7, hneg _ ⟨by omega, by omega⟩, hMd (by omega)]
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  rw [chT_eq]
  have h0 := hI q (by omega)
  refine .tau ?_
  rw [← h41]
  refine Lw.chB h hρ (n := n + 3) (o := 148096 + 4 * q) (p := I q) (g := lo + q) (dis0 (by omega)) (by omega) (by omega) hr (by omega) h0.1 h0.2 (fun l hl => ⟨hrd q (by omega) l hl, by simp⟩) ?_
  rw [ite_eq_left (by omega), List.nil_append]
  unfold cgL at hX
  rw [ite_eq_left (show q < na ∧ lo + q < 2048 by omega)] at hX
  by_cases h2 : q + 1024 < na
  · have ed : (na - 1 - q) / 1024 = 1 := by omega
    rw [ed, show (AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [2 ^ 32 - (1 + 1), 1], 0] = 1 by rw [a_add, a_ne]; exact ite_eq_left (by omega), br_pos (by decide), chT_eq]
    have h1 := hI (q + 1024) h2
    rw [show (AluOp.add 32).apply [win k (tb h hρ r q) + (1280 + (148096 + 4 * q)), 4096] = win k (tb h hρ r q) + (1280 + (148096 + 4 * (q + 1024))) by rw [a_add]; omega, show (AluOp.add 32).apply [lo + q, 1024] = lo + (q + 1024) by rw [a_add]; omega]
    refine .tau (Lw.chB h hρ (n := n) (o := 148096 + 4 * (q + 1024)) (p := I (q + 1024)) (dis0 (by omega)) (by omega) (by omega) hr (by omega) h1.1 h1.2 (fun l hl => ⟨hrd _ h2 l hl, fun y hy hl' => ?_⟩) ?_)
    · rw [List.mem_singleton.1 hy] at hl'; exact outw_off h hρ (by omega) hl hl'
    · rw [ite_eq_left (by omega), show (AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [(AluOp.add 32).apply [2 ^ 32 - (1 + 1), 1], 1], 0] = 0 by rw [a_add, a_add, a_ne, ind_eq]; omega, br_zero rfl]
      rw [ite_eq_left (by omega)] at hX
      exact hX
  · have ed : (na - 1 - q) / 1024 = 0 := by omega
    rw [ed, show (AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [2 ^ 32 - (0 + 1), 1], 0] = 0 by rw [a_add, a_ne, ind_eq]; omega, br_zero rfl]
    rw [ite_eq_right (by omega), List.append_nil] at hX
    exact hX.mono (by omega)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.tyN
#print axioms Lachesis.TopK.Lw.emN
