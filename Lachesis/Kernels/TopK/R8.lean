import Kernels.TopK.R7

/-! # The listed way's last step: the sums, the front list out, the back list out by tickets -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

omit [Behind] in
/-- **The sums**: thread 0 adds up the eight blocks' counts, for all of the block. -/
theorem Cta.sums {na te : Nat → Nat} {B N b sb : Nat} {Ts Bt : Nat → Tree} (hr : r < 8) (htot : pre na 8 ≤ 2047) (hte : ∀ j < 8, te j ≤ 2048) (hc : ∀ j < 8, HoldsV M (blk h hρ r) nmK (4 * j) (na j + 65536 * te j))
    {rdU O D : Loc → Prop} {first : Bool} {Fin : Mem → (Nat → Tree) → Prop} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hOw : ∀ l, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0 → O l) (hrd : ∀ l, (∃ nm o, l ∈ wv (blk h hρ r) nm o) → rdU l)
    (hT : ∀ q < 1024, Ts q = br ((AluOp.setp Cmp.ne 32 false).apply [q, 0]) (TopK.pfN (win k (tb h hρ r q)) (v0 k (tb h hρ r q)) (Bt q)) (Bt q)) (hB : ∀ q, ∃ K, Bt q = .act (.bar sb) K)
    (next : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, l ∉ wv (blk h hρ r) nmQ 0 → l ∉ wv (blk h hρ r) nmT 0 → M' l = M l) → (∀ o v, Holds4 M (blk h hρ r) o v → Holds4 M' (blk h hρ r) o v) → HoldsV M' (blk h hρ r) nmQ 0 (pre na r + 65536 * pre te r) → HoldsV M' (blk h hρ r) nmT 0 (pre na 8) →
      (∀ q < 1024, Ts' q = (Bt q).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 40) Fin N (b + 1) M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 40) Fin (N + 1) b M Ts := by
  have hv0 {q : Nat} : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have nn := namesK
  simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  have hna1 : ∀ j < 8, na j ≤ 2047 := fun j hj => by have h1 : pre na (j + 1) = pre na j + na j := pre_succ; have := pre_mono (f := na) (show j + 1 ≤ 8 by omega); omega
  have hPr : pre na r + na r ≤ pre na 8 := by have h1 : pre na (r + 1) = pre na r + na r := pre_succ; have := pre_mono (f := na) (show r + 1 ≤ 8 by omega); omega
  have hTr : pre te r ≤ 16384 := by have := pre_le (f := te) (c := 2048) (n := r) fun j hj => hte j (by omega); have : r * 2048 ≤ 8 * 2048 := Nat.mul_le_mul_right _ (by omega); omega
  have hbr {q : Nat} : (Bt q).rests ∧ (Bt q).halts := by obtain ⟨K, e⟩ := hB q; rw [e]; exact ⟨rfl, rfl⟩
  have dj {nm nm' : String} (hne : nm ≠ nm') {o o' : Nat} : Disj (wv (blk h hρ r) nm o) (wv (blk h hρ r) nm' o') := fun l h1 h2 => by
    obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; exact hne e.1
  let S : Nat := pre (fun j => na j + 65536 * te j) r
  have hS : S = pre na r + 65536 * pre te r := pre_pack r
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wv (blk h hρ r) nmQ 0) S, .put (wv (blk h hρ r) nmT 0) (pre na 8)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ (e = .put (wv (blk h hρ r) nmQ 0) S ∨ e = .put (wv (blk h hρ r) nmT 0) (pre na 8)) := by
    simp only [lg] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact ⟨‹_›, he⟩
    · cases he
  have hne0 {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.ne 32 false).apply [q, 0] = ind (¬q = 0) := by rw [a_ne]; exact ind_iff (by omega)
  refine Cta.fixed (Z := Bt) (lg := lg) (B := B + 39) (fun q l => q = 0 ∧ (l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0)) hO hD (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hbr.2) (fun q hq => ?_) (fun q hq => ?_) fun M' hpl hs hput Ts' hT' => .inr ⟨⟨sb, fun q hq => by rw [hT' q hq]; exact hB q⟩, fun Ts'' hT'' => ?_⟩
  · obtain ⟨_, rfl | rfl⟩ := mem hx
    · exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw l (.inl hl)⟩
    · exact ⟨_, _, rfl, wv_nodup, fun l hl => hOw l (.inr hl)⟩
  · obtain ⟨_, rfl | rfl⟩ := mem hx <;> obtain ⟨_, rfl | rfl⟩ := mem hy
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl (dj nn.2.1.1)
    · exact .inl (dj (Ne.symm nn.2.1.1))
    · exact .inr ⟨rfl, rfl⟩
  · rw [hT q hq, hne0 hq]
    have hX : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ (l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0)) (fun _ => False) [] (0 + 1024 * 0) 0 (Bt q) := by obtain ⟨K, e⟩ := hB q; rw [e]; exact .inl rfl
    exact Free.br' (fun hc => Free.pfN h hρ (fun l hl => ⟨not_not.1 (ind_eq.1 hc), hl⟩) hX) fun _ => hX
  · rw [hT q hq, hne0 hq]
    refine Lw.br' (fun hz => ?_) fun hz => ?_
    · have h0 := not_not.1 (ind_eq.1 hz)
      rw [hv0]
      refine (Lw.pfN h hρ (n := B + 1) (na := na) (te := te) hr (fun j hj => by have := hna1 j hj; omega) hte hc (fun j hj l hl => ⟨hrd l ⟨_, _, hl⟩, hD l, id, by simp, fun t' _ hne h' => ?_⟩) (.stop ⟨?_, rfl⟩ hbr.1)).mono (by omega)
      · rcases h'.2 with h' | h'
        · exact dj nn.1.1 l hl h'
        · exact dj nn.1.2.1 l hl h'
      · simp only [lg]; rw [ite_eq_left h0]
    · have h0 := ind_ne.1 hz
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right h0], rfl⟩ hbr.1
  have hsame {l : Loc} (h1 : l ∉ wv (blk h hρ r) nmQ 0) (h2 : l ∉ wv (blk h hρ r) nmT 0) : M' l = M l := hs l fun q hq x hx hl => by
    obtain ⟨_, rfl | rfl⟩ := mem hx
    · exact h1 hl
    · exact h2 hl
  have keep {o v : Nat} (hv : Holds4 M (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := fun j hj => by
    rw [hsame (fun hl => ?_) fun hl => ?_]
    · exact hv j hj
    · obtain ⟨_, _, e⟩ := wv_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; exact nn.2.1.2.2.2.2.2.2.2.1 e.1.symm
    · obtain ⟨_, _, e⟩ := wv_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; exact nn.2.2.1.2.2.2.2.2.2.1 e.1.symm
  refine next M' Ts'' hpl (fun l => hsame) (fun o v => keep) ?_ (fun j hj => hput 0 (by omega) (wv (blk h hρ r) nmT 0) _ (by simp [lg]) j _ (by simp [wv, hj])) fun q hq => by rw [hT'' q hq, hT' q hq]
  rw [← hS]
  exact fun j hj => hput 0 (by omega) (wv (blk h hρ r) nmQ 0) _ (by simp [lg]) j _ (by simp [wv, hj])
omit h hρ in
/-- One store of a loop to the output, from the front list. -/
def ch1T (ob s a g : Nat) (Y : Tree) : Tree := br ((AluOp.setp Cmp.gt 32 false).apply [g, 2047]) (.act (.ld (.sp .shared) 4 1 (dis 32 a 0)) fun x => .act (.st (.sp .global) 4 (dis 64 ((AluOp.add 64).apply [ob, (AluOp.mulWide 32 false).apply [g, 4]]) 0) [(AluOp.add 32).apply [x.getD 0 0, s]]) fun _ => Y) Y
omit h hρ [Behind] in
set_option maxRecDepth 100000 in
theorem emN_eq {F ob s na q a lo : Nat} {Md : Nat → Tree} {X : Tree} (hF : 2 ≤ F) (hq : q < 1024) (hna : na ≤ 2047) (hMd : q < na → ∀ i, Md i = X) :
    ∃ g g' a', emN F ob s na q a lo Md X = if q < na then .tau (ch1T ob s a g (if q + 1024 < na then .tau (ch1T ob s a' g' X) else X)) else X := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  unfold emN
  dsimp only
  rw [a_geu, Nat.mod_eq_of_lt (show na < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
  by_cases h1 : q < na
  swap
  · exact ⟨0, 0, 0, by rw [ite_eq_right h1, br_pos (by rw [ind_ne]; omega)]⟩
  have ey : AluOp.apply (.add 32) [na, AluOp.apply (.not 32) [q]] = na - 1 - q := by
    simp only [AluOp.apply]; rw [Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
    change (na + (2 ^ 32 - 1 - q)) % 2 ^ 32 = _; omega
  have e2 : AluOp.apply (.shr 32 false) [na - 1 - q, 10] = (na - 1 - q) / 1024 := by rw [a_shr, show Nat.min (10 % 2 ^ 32) 32 = 10 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have e3 : AluOp.apply (.and 32) [na - 1 - q, 3072] = (na - 1 - q) / 1024 % 4 * 1024 := by rw [a_and, show 3072 = (2 ^ 2 - 1) * 2 ^ 10 from rfl, and_mid]; omega
  have e4 : AluOp.apply (.setp .eq 32 false) [(na - 1 - q) / 1024 % 4 * 1024, 3072] = 0 := by rw [a_eq, ind_eq]; omega
  have e7 : AluOp.apply (.and 32) [AluOp.apply (.add 32) [(na - 1 - q) / 1024, 1], 3] = (na - 1 - q) / 1024 + 1 := by
    rw [a_add, a_and, show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hneg (m : Nat) (h : 0 < m ∧ m ≤ 2) : AluOp.apply (.neg 32) [m] = 2 ^ 32 - m := by obtain ⟨h1, h2⟩ := h; interval_cases m <;> rfl
  simp only [ite_eq_left h1]
  rw [br_zero (by rw [ind_eq]; omega), ey, e3, e4, br_zero rfl, e2, e7, hneg _ ⟨by omega, by omega⟩, hMd h1, chT_eq]
  by_cases h2 : q + 1024 < na
  · refine ⟨AluOp.apply (.add 32) [q, lo], AluOp.apply (.add 32) [AluOp.apply (.add 32) [q, lo], 1024], AluOp.apply (.add 32) [a, 4096], ?_⟩
    have g1 : AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [2 ^ 32 - (1 + 1), 1], 0] = 1 := by rw [a_add, a_ne]; exact ite_eq_left (by omega)
    have g2 : AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [AluOp.apply (.add 32) [2 ^ 32 - (1 + 1), 1], 1], 0] = 0 := by rw [a_add, a_add, a_ne, ind_eq]; omega
    rw [show (na - 1 - q) / 1024 = 1 by omega, ite_eq_left h2, g1, br_pos (w := 1) (by decide), chT_eq, g2, br_zero (w := 0) rfl]
    rfl
  · refine ⟨AluOp.apply (.add 32) [q, lo], 0, 0, ?_⟩
    have g1 : AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [2 ^ 32 - (0 + 1), 1], 0] = 0 := by rw [a_add, a_ne, ind_eq]; omega
    rw [show (na - 1 - q) / 1024 = 0 by omega, ite_eq_right h2, g1, br_zero (w := 0) rfl]
    rfl

section
variable {A R : Loc → Prop} {q : Nat} (hR : ∀ l, Mine k ρ l → R l)
include hR
omit [Behind] in
theorem Free.ch1T {M1 : Mem} {I1 : Loc → Prop} {ob s a g B0 r0 : Nat} {x : Fp} {Y : Tree} (hob : ob = obase k (tb h hρ r q)) (hY : Free (eb h hρ r q) M1 I1 R A x B0 r0 Y) : Free (eb h hρ r q) M1 I1 R A x B0 r0 (TopK.ch1T ob s a g Y) := by
  unfold TopK.ch1T
  refine Free.br' (fun hc => Free.ldA fun u => Free.st' ?_ fun _ => hY) fun _ => hY
  rw [a_gtu, ind_eq] at hc
  rw [hob]; exact st_outM h hρ (fun g hg l hl => hR l (outw_mine h hρ hg l hl)) (by omega)
omit [Behind] in
theorem Free.emN {M1 : Mem} {I1 : Loc → Prop} {F ob s na a lo B0 r0 : Nat} {x : Fp} {Md : Nat → Tree} {X : Tree} (hF : 2 ≤ F) (hq : q < 1024) (hna : na ≤ 2047) (hMd : q < na → ∀ i, Md i = X) (hob : ob = obase k (tb h hρ r q)) (hX : Free (eb h hρ r q) M1 I1 R A x B0 r0 X) :
    Free (eb h hρ r q) M1 I1 R A x B0 r0 (TopK.emN F ob s na q a lo Md X) := by
  obtain ⟨g, g', a', e⟩ := emN_eq (ob := ob) (s := s) (a := a) (lo := lo) (F := F) hF hq hna hMd
  rw [e]
  split
  · refine Free.ch1T (R := R) h hρ hR hob ?_
    split
    · exact Free.ch1T (R := R) h hρ hR hob hX
    · exact hX
  · exact hX
end

omit h hρ in
/-- What the clearing of the two counters logs. -/
def z2 (c q : Nat) : List Eff := if q = 0 then [.put (wd c 128) 0, .put (wd c 256) 0] else []
omit h hρ [Behind] in
theorem z2_mem {c q : Nat} {e : Eff} (he : e ∈ z2 c q) : q = 0 ∧ ∃ o, (o = 128 ∨ o = 256) ∧ e = .put (wd c o) 0 := by
  unfold z2 at he; split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    exact ⟨‹_›, he.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩⟩
  · cases he
omit [Behind] in
theorem Lw.cl2 {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff} {X : Tree} (hq : q < 1024) (hX : Lw (eb h hρ r) M rd q Q n (es ++ z2 (blk h hρ r) q) X) : Lw (eb h hρ r) M rd q Q (n + 2) es (TopK.cl2 (win k (tb h hρ r q)) q X) := by
  unfold TopK.cl2
  unfold z2 at hX
  rw [a_ne]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    rw [ite_eq_left (by omega)] at hX
    refine Lw.stR h hρ (n := n + 1) (o := 128) (vs := [0]) (by omega) (show 128 + 4 * 1 ≤ 156416 by omega) (.inl rfl) (by decide) ?_
    refine Lw.stR h hρ (n := n) (o := 256) (vs := [0]) (by omega) (show 256 + 4 * 1 ≤ 156416 by omega) (.inl rfl) (by decide) ?_
    simpa [show List.range 1 = [0] from rfl] using hX
  · rw [ite_eq_right (by have := ind_ne.1 hc; omega), List.append_nil] at hX
    exact hX.mono (by omega)
omit [Behind] in
theorem Free.cl2 {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B0 r0 q : Nat} {X : Tree} (hq : q < 1024) (hR : q = 0 → ∀ l, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → R l) (hX : Free (eb h hρ r q) M1 I1 R A x B0 r0 X) : Free (eb h hρ r q) M1 I1 R A x B0 r0 (TopK.cl2 (win k (tb h hρ r q)) q X) := by
  unfold TopK.cl2
  rw [a_ne]
  refine Free.br' (fun hc => ?_) fun _ => hX
  have hc : q = 0 := by have := ind_eq.1 hc; omega
  have z {o : Nat} {l : Loc} (ho : o = 128 ∨ o = 256) (i : Nat) (hi : i < 1) (hl : l ∈ wd (blk h hρ r) (o + 4 * i)) : R l := by
    rw [Nat.lt_one_iff.1 hi] at hl; exact hR hc l (by rcases ho with rfl | rfl <;> simp only [Nat.mul_zero, Nat.add_zero] at hl <;> simp [hl])
  refine Free.st' (st_intoR h hρ (o := 128) (vs := [0]) (by omega) (show 128 + 4 * 1 ≤ 156416 by omega) (.inl rfl) (by decide) fun i hi l hl => z (.inl rfl) i hi hl) fun _ => ?_
  exact Free.st' (st_intoR h hρ (o := 256) (vs := [0]) (by omega) (show 256 + 4 * 1 ≤ 156416 by omega) (.inl rfl) (by decide) fun i hi l hl => z (.inr rfl) i hi hl) fun _ => hX
set_option maxRecDepth 100000 in
/-- **A block's last step on the listed way**: it stores just where a block of `na r` above the pivot and `te r` at it does in the other endings. -/
theorem Cta.endL {na te : Nat → Nat} {F L B N b E A pv rm s : Nat} {I J : Nat → Nat} {cf : Nat → LsP} {Ts : Nat → Tree} (hF : 2 ≤ F) (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hs : s = TopK.st L r) (hpv : pv < 2 ^ 32) (hrm : rm ≤ 2048) (hE : E ≤ 2048)
    (hcf : ∀ q < 1024, (cf q).s = s ∧ (cf q).sb = sbase k ρ ∧ (cf q).pv = pv ∧ (cf q).E = E ∧ (cf q).A = A ∧ (cf q).rm = rm ∧ (cf q).ob = obase k (tb h hρ r q))
    (htot : pre na 8 ≤ 2047) (hte : ∀ j < 8, te j ≤ 2048) (hc : ∀ j < 8, HoldsV M (blk h hρ r) nmK (4 * j) (na j + 65536 * te j)) (hM : ∀ l, Given k l → M l = mem0 k d l)
    (hI : ∀ i < A, I i < ln L r ∧ Holds4 M (blk h hρ r) (148096 + 4 * i) (I i)) (hJ : ∀ i < E, J i < ln L r ∧ Holds4 M (blk h hρ r) (156284 - 4 * i) (J i))
    (hIk : ∀ i < A, pv < kp k d ρ L r (I i)) (hIi : ∀ i < A, ∀ j < A, I i = I j → i = j) (hJi : ∀ i < E, ∀ j < E, J i = J j → i = j) (hIJ : ∀ i < A, ∀ j < E, I i ≠ J j)
    (hna : na r = (num E fun i => pv < kp k d ρ L r (J i)) + A) (hter : te r = min (num E fun i => kp k d ρ L r (J i) = pv) rm)
    {rdU O D : Loc → Prop} {first : Bool} (hO : ∀ l, O l → (M l).plain) (hD : ∀ l, first = true → b ≤ 1 → ¬D l) (hD1 : ∀ l, first = true → b + 1 ≤ 1 → ¬D l) (hOw : ∀ l, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0 ∨ l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 ∨ Own5 k ρ na te r l → O l)
    (hrd : ∀ l, Given k l ∨ (∃ nm o, l ∈ wv (blk h hρ r) nm o) ∨ (∃ o, 32 ≤ o ∧ l ∈ wd (blk h hρ r) o) → rdU l)
    (hT : ∀ q < 1024, Ts q = ((ls4 (tb h hρ r q) F (cf q)).next []).next []) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D first (B + 40) (fun M' Ts' => (∀ q < 1024, Ts' q = .done) ∧ ∃ I' J', ((∀ y < na r, I' y < ln L r ∧ pv < kp k d ρ L r (I' y)) ∧ ∀ y < na r, ∀ y' < na r, I' y = I' y' → y = y') ∧
      ((∀ y < te r, J' y < ln L r ∧ kp k d ρ L r (J' y) = pv) ∧ ∀ y < te r, ∀ y' < te r, J' y = J' y' → y = y') ∧ Out5 k ρ na te rm s r I' J' M') (N + 3) b M Ts := by
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  have hst := st_le hr hL2.1
  have hln := ln_le (r := r) hL2.2
  have hPr : pre na r + na r ≤ pre na 8 := by have h1 : pre na (r + 1) = pre na r + na r := pre_succ; have := pre_mono (f := na) (show r + 1 ≤ 8 by omega); omega
  have hTr : pre te r ≤ 16384 := by have := pre_le (f := te) (c := 2048) (n := r) fun j hj => hte j (by omega); have : r * 2048 ≤ 8 * 2048 := Nat.mul_le_mul_right _ (by omega); omega
  have nG {o : Nat} {l : Loc} (hl' : l ∈ wd (blk h hρ r) o) (hl : Given k l) : False := by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  have nn := namesK
  simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  have dv {nm : String} (hn : nm ≠ srVar.name) {o o' : Nat} : Disj (wv (blk h hρ r) nm o) (wd (blk h hρ r) o') := fun l h1 h2 => by
    obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wd_mem.1 h2; simp only [sr, Loc.byte.injEq] at e; exact hn e.1
  refine Cta.sums h hρ (B := B) (sb := 8143) (Bt := fun q => ls5 (tb h hρ r q) F (cf q)) hr htot hte hc hO hD (fun l hl => hOw l (hl.elim .inl fun h => .inr (.inl h))) (fun l hl => hrd l (.inr (.inl hl))) (fun q hq => by rw [hT q hq, ls4_next, show v2 k (tb h hρ r q) = q from th_val h hq]) (fun q => ls5_bar _ _) fun M1 Ts1 hO1 hs1 k1 hQ hV hT1 => ?_
  -- the front list, and the counters cleared
  let lo := pre na r
  let hi := pre te r
  let tot := pre na 8
  let Z (q : Nat) : Tree := ls7 (tb h hρ r q) F (cf q) lo hi tot
  have hZ {q : Nat} : ∃ K, Z q = .act (.bar 8229) K := ls7_bar _ _ _ _ _
  have hZr {q : Nat} : (Z q).rests ∧ (Z q).halts := by obtain ⟨K, e⟩ := hZ (q := q); rw [e]; exact ⟨rfl, rfl⟩
  let lg (q : Nat) : List Eff := cgL k ρ A lo s I q ++ z2 (blk h hρ r) q
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : (∃ i < A, lo + i < 2048 ∧ e = .put (outw k ρ (lo + i)) (I i + s)) ∨ q = 0 ∧ ∃ o, (o = 128 ∨ o = 256) ∧ e = .put (wd (blk h hρ r) o) 0 := (List.mem_append.1 he).imp cgL_mem z2_mem
  have h12 {l : Loc} {o : Nat} (ho : o = 128 ∨ o = 256) (hl : l ∈ wd (blk h hρ r) o) : l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 := by rcases ho with rfl | rfl <;> simp [hl]
  have hA7 : A ≤ 2047 := by omega
  have hMd {q : Nat} (hq : q < 1024) (lo hi tot : Nat) (hq2 : q < (cf q).A) (i : Nat) : T15046 (t := tb h hρ r q) F (cf q).s (cf q).rm (cf q).E (cf q).A (cf q).pv lo hi tot ((AluOp.add 32).apply [(cf q).A, (AluOp.not 32).apply [q]]) i = ls6 (tb h hρ r q) F (cf q) lo hi tot := by
    obtain ⟨-, -, -, -, c5, -⟩ := hcf q hq
    refine md16 _ _ ?_
    rw [c5] at hq2 ⊢
    rw [show AluOp.apply (.not 32) [q] = 2 ^ 32 - 1 - q % 2 ^ 32 from rfl, a_add]; omega
  refine Cta.fixed (Z := Z) (lg := lg) (B := B + 39) (fun q l => Mine k ρ l ∨ q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) hO1 hD1 (fun q hq x hx => ?_) (fun q hq q' hq' x hx y hy => ?_) (fun q _ => hZr.2) (fun q hq => ?_) (fun q hq => ?_) fun M2 hO2 hs2 hput Ts2 hT2 => .inr ⟨⟨8229, fun q hq => by rw [hT2 q hq]; exact hZ⟩, fun Ts3 hT3 => ?_⟩
  · rcases mem hx with ⟨i, hi, h2, rfl⟩ | ⟨_, o, ho, rfl⟩
    · exact ⟨_, _, rfl, outw_nodup h hρ h2, fun l hl => hOw l (.inr (.inr (.inr (.inr (.inl ⟨i, by omega, h2, hl⟩)))))⟩
    · exact ⟨_, _, rfl, wd_nodup, fun l hl => hOw l (.inr (.inr ((h12 ho hl).elim .inl fun h => .inr (.inl h))))⟩
  · rcases mem hx with ⟨i, hi, h2, rfl⟩ | ⟨_, o, ho, rfl⟩ <;> rcases mem hy with ⟨i', hi', h2', rfl⟩ | ⟨_, o', ho', rfl⟩
    · by_cases e : i = i'
      · subst e; exact .inr ⟨rfl, rfl⟩
      · exact .inl (outw_disj h hρ h2 h2' (by omega))
    · exact .inl (outw_wd h hρ h2)
    · exact .inl (outw_wd h hρ h2').symm'
    · by_cases e : o = o'
      · subst e; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcf q hq
    rw [hT1 q hq, ls5_next _ _ (c7.trans (s41 h _).symm), show v2 k (tb h hρ r q) = q from th_val h hq]
    refine Free.ldA fun u => Free.ldA fun u1 => ?_
    refine Free.emN (R := fun l => Mine k ρ l ∨ q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) h hρ (fun l hl => .inl hl) hF hq (by omega) (hMd hq _ _ _) c7 ?_
    rw [ls6_eq, show v2 k (tb h hρ r q) = q from th_val h hq]
    refine Free.cl2 h hρ hq (fun h0 l hl => .inr ⟨h0, hl⟩) ?_
    obtain ⟨K, e⟩ := ls7_bar (t := tb h hρ r q) F (cf q) ((AluOp.and 32).apply [u.getD 0 0, 65535]) ((AluOp.shr 32 false).apply [u.getD 0 0, 16]) (u1.getD 0 0); rw [e]; exact .inl rfl
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcf q hq
    have hr2 {l : Loc} (hl : (∃ nm o, l ∈ wv (blk h hρ r) nm o ∧ nm ≠ srVar.name) ∨ (∃ o, 260 ≤ o ∧ l ∈ wd (blk h hρ r) o)) : rdU l ∧ (first = true → b + 1 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬(Mine k ρ l ∨ t' = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) := by
      rcases hl with ⟨nm, o, hl, hn⟩ | ⟨o, ho, hl⟩
      · exact ⟨hrd l (.inr (.inl ⟨_, _, hl⟩)), hD1 l, id, by simp, fun _ _ _ h' => h'.elim (mine_offV h hρ hl) fun h' => h'.2.elim (dv hn l hl) (dv hn l hl)⟩
      · exact ⟨hrd l (.inr (.inr ⟨o, by omega, hl⟩)), hD1 l, id, by simp, fun _ _ _ h' => h'.elim (mine_off h hρ hl) fun h' => h'.2.elim (wd_disj (o := o) (o' := 128) (by omega) l hl) (wd_disj (o := o) (o' := 256) (by omega) l hl)⟩
    rw [hT1 q hq, ls5_next _ _ (c7.trans (s41 h _).symm), show v2 k (tb h hρ r q) = q from th_val h hq]
    refine Lw.ldV h hρ (n := B + 38) (a := 1056) (o := 0) (x := lo + 65536 * hi) (fun h1 h2 h3 => shLoc_Q h1 h2 h3) (by omega) (by omega) (by omega) ⟨hQ, by omega⟩ (fun l hl => ⟨hr2 (.inl ⟨_, _, hl, nn.2.1.2.2.2.2.2.2.2.1⟩), by simp⟩) ?_
    refine Lw.ldV h hρ (n := B + 37) (a := 1060) (o := 0) (x := tot) (fun h1 h2 h3 => shLoc_T h1 h2 h3) (by omega) (by omega) (by omega) ⟨hV, by omega⟩ (fun l hl => ⟨hr2 (.inl ⟨_, _, hl, nn.2.2.1.2.2.2.2.2.2.1⟩), by simp⟩) ?_
    have elo : (AluOp.and 32).apply [lo + 65536 * hi, 65535] = lo := by rw [a_and, show 65535 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have ehi : (AluOp.shr 32 false).apply [lo + 65536 * hi, 16] = hi := by rw [a_shr, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega
    have ep : (AluOp.add 32).apply [(AluOp.add 32).apply [(AluOp.shl 32).apply [q, 2], win k (tb h hρ r q) + 1280], 148096] = win k (tb h hρ r q) + (1280 + (148096 + 4 * q)) := by
      have := hw (q := q); rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add, a_add]; omega
    have hMd1 := hMd hq lo hi tot
    simp only [List.getD_cons_zero, elo, ehi, ep, c5, c7, c1]
    simp only [c5, c7, c1] at hMd1
    refine (Lw.emN h hρ (n := 2) (I := I) hF hr hq hA7 (by omega) hMd1 (fun i hi => ⟨k1 _ _ (hI i hi).2, by have := (hI i hi).1; omega⟩) (fun i hi l hl => hr2 (.inr ⟨_, by omega, hl⟩)) ?_).mono (by omega)
    rw [ls6_eq, show v2 k (tb h hρ r q) = q from th_val h hq]
    exact Lw.cl2 h hρ (n := 0) hq (.stop ⟨rfl, rfl⟩ hZr.1)
  -- the back list
  have hb2 (o : Nat) (ho : o = 128 ∨ o = 256) : Holds4 M2 (blk h hρ r) o 0 := fun j hj => hput 0 (by omega) (wd (blk h hρ r) o) 0 (List.mem_append.2 (.inr (by unfold z2; rcases ho with rfl | rfl <;> simp))) j _ (by simp [wd, hj])
  have hs2' {l : Loc} (g1 : ¬Mine k ρ l) (g2 : l ∉ wd (blk h hρ r) 128) (g3 : l ∉ wd (blk h hρ r) 256) : M2 l = M1 l := hs2 l fun q hq x hx hl => by
    rcases mem hx with ⟨i, hi, h2, rfl⟩ | ⟨_, o, rfl | rfl, rfl⟩
    · exact g1 (outw_mine h hρ h2 l hl)
    · exact g2 hl
    · exact g3 hl
  have hM2 : ∀ l, Given k l → M2 l = mem0 k d l := fun l hl => by
    have nv {nm : String} {o : Nat} (hl' : l ∈ wv (blk h hρ r) nm o) : False := by obtain ⟨_, _, rfl⟩ := wv_mem.1 hl'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
    rw [hs2' (given_mine h hl) (fun g => nG g hl) fun g => nG g hl, hs1 l nv nv, hM l hl]
  have hJ2 : ∀ i < E, J i < ln L r ∧ Holds4 M2 (blk h hρ r) (156284 - 4 * i) (J i) := fun i hi => ⟨(hJ i hi).1, fun j hj => by
    have hl : sr (blk h hρ r) (156284 - 4 * i + j) ∈ wd (blk h hρ r) (156284 - 4 * i) := wd_mem.2 ⟨j, hj, rfl⟩
    rw [hs2' (mine_off h hρ hl) (wd_disj (o := 156284 - 4 * i) (o' := 128) (by omega) _ hl) (wd_disj (o := 156284 - 4 * i) (o' := 256) (by omega) _ hl)]
    exact k1 _ _ (hJ i hi).2 j hj⟩
  have eb1 : AluOp.apply (.add 32) [tot, hi] = tot + hi := by rw [a_add]; omega
  have eb2 : AluOp.apply (.add 32) [lo, A] = lo + A := by rw [a_add]; omega
  have hMd2 {q : Nat} (hq : q < 1024) {hb lb : Nat} (hq2 : q < (cf q).E) (i : Nat) : T15152 (t := tb h hρ r q) F (cf q).s i (cf q).rm (cf q).E (cf q).pv hi hb lb (AluOp.apply (.add 32) [(cf q).E, AluOp.apply (.not 32) [q]]) = T9460 (t := tb h hρ r q) F := by
    obtain ⟨-, -, -, c4, -⟩ := hcf q hq
    refine md15 _ _ _ ?_
    rw [c4] at hq2 ⊢
    rw [show AluOp.apply (.not 32) [q] = 2 ^ 32 - 1 - q % 2 ^ 32 from rfl, a_add]; omega
  have hle := num_le E fun i => pv < kp k d ρ L r (J i)
  have hle2 := num_le E fun i => kp k d ρ L r (J i) = pv
  have hpA {y g : Nat} (e : plA (lo + A) y = some g) : (lo + A + y) % 2 ^ 32 < 2048 ∧ g = (lo + A + y) % 2 ^ 32 := by unfold plA at e; split at e; exacts [⟨‹_›, (Option.some.inj e).symm⟩, by cases e]
  have hpT {y g : Nat} (e : plT rm hi (tot + hi) y = some g) : ((y + hi) % 2 ^ 32 < rm ∧ (tot + hi + y) % 2 ^ 32 < 2048) ∧ g = (tot + hi + y) % 2 ^ 32 := by unfold plT at e; split at e; exacts [⟨‹_›, (Option.some.inj e).symm⟩, by cases e]
  refine Cta.tick2 h hρ (B := B + 39) (V := bkl E) (C := fun i => pv < kp k d ρ L r (J i)) (T := fun i => kp k d ρ L r (J i) = pv) (wA := plA (lo + A)) (wT := plT rm hi (tot + hi)) (J := fun i => J i + s) (Z := fun _ => .done) (bkl_cover hE) (by omega) (fun p h1 h2 => by omega) (hb2 _ (.inl rfl)) (hb2 _ (.inr rfl)) hO2 (fun _ _ h => by omega)
    (fun l hl => ⟨hOw l (.inr (.inr (hl.elim .inl fun h => .inr (.inl h)))), hrd l (.inr (.inr (hl.elim (fun h => ⟨_, by omega, h⟩) fun h => ⟨_, by omega, h⟩)))⟩) (fun y hy g e => ?_) (fun y hy g e => ?_) (fun _ _ => trivial) (fun q hq => ?_) (fun q hq rd' hrd' => ?_) fun M3 Ts4 _ _ _ _ _ hT4 ⟨⟨f, f1, f2⟩, ⟨g, g1, g2⟩, g3⟩ => .inl ⟨.inl hT4, hT4, fun y => if y < A then I y else J (f (y - A)), fun y => J (g y), ⟨fun y hy => ?_, fun y hy y' hy' e => ?_⟩, ⟨fun y hy => ?_, fun y hy y' hy' e => ?_⟩, fun y hy => ?_, fun y hy h2 h3 => ?_⟩
  rotate_left 4
  · beta_reduce; split
    · exact ⟨(hI y ‹_›).1, hIk y ‹_›⟩
    · obtain ⟨a, b, -⟩ := f1 (y - A) (by omega); exact ⟨(hJ _ a).1, b⟩
  · beta_reduce at e; split at e <;> split at e
    · exact hIi y ‹_› y' ‹_› e
    · exact (hIJ y ‹_› _ (f1 (y' - A) (by omega)).1 e).elim
    · exact (hIJ y' ‹_› _ (f1 (y - A) (by omega)).1 e.symm).elim
    · have := f2 _ (by omega) _ (by omega) (hJi _ (f1 (y - A) (by omega)).1 _ (f1 (y' - A) (by omega)).1 e); omega
  · obtain ⟨a, b, -⟩ := g1 y (by omega); exact ⟨(hJ _ a).1, b⟩
  · exact g2 y (by omega) y' (by omega) (hJi _ (g1 y (by omega)).1 _ (g1 y' (by omega)).1 e)
  · beta_reduce; split
    · -- the front list's places are not written again
      have hw := hput (y % 1024) (by omega) _ _ (List.mem_append_left _ (mem_cgL (k := k) (ρ := ρ) (A := A) (pa := lo) (s := s) (I := I) ‹_› (by omega) (by omega)))
      refine fun j l hl => (g3 (lo + y) (by omega) (fun y' hy' e => ?_) (fun y' hy' e => ?_) l (List.mem_of_getElem? hl)).trans (hw j l hl)
      · obtain ⟨_, e2⟩ := hpA e; omega
      · obtain ⟨_, e2⟩ := hpT e; omega
    · have := (f1 (y - A) (by omega)).2.2 (lo + y) (by unfold plA; rw [ite_eq_left (by omega)]; congr 1; omega); exact this
  · exact (g1 y (by omega)).2.2 (tot + hi + y) (by unfold plT; rw [ite_eq_left (by omega)]; congr 1; omega)
  · obtain ⟨e1, e2⟩ := hpA e
    refine ⟨by omega, fun l hl => hOw l (.inr (.inr (.inr (.inr (.inl ⟨A + y, by omega, by omega, by rwa [show pre na r + (A + y) = g by omega]⟩))))), fun y' hy' e' => ?_, fun y' hy' e' => ?_⟩
    · obtain ⟨_, e2'⟩ := hpA e'; omega
    · obtain ⟨_, e2'⟩ := hpT e'; omega
  · obtain ⟨e1, e2⟩ := hpT e
    refine ⟨by omega, fun l hl => hOw l (.inr (.inr (.inr (.inr (.inr ⟨y, by omega, by omega, by rwa [show pre na 8 + pre te r + y = g by omega]⟩))))), fun y' hy' e' => ?_⟩
    obtain ⟨_, e2'⟩ := hpT e'; omega
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcf q hq
    rw [hT3 q hq, hT2 q hq, ls7_next _ _ _ _ _ (c7.trans (s41 h _).symm) (c2.trans (sb43 h hρ (by have := len_le h hρ; omega)).symm), show v2 k (tb h hρ r q) = q from th_val h hq, c4]
    exact Free.bkN h hρ (fun _ hl => hl) hr hF hq hE (c4 ▸ hMd2 hq) (fun a X hX => Free.tkE h hρ (fun _ hl => hl) c7 hX) trivial
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcf q hq
    rw [hT3 q hq, hT2 q hq, ls7_next _ _ _ _ _ (c7.trans (s41 h _).symm) (c2.trans (sb43 h hρ (by have := len_le h hρ; omega)).symm), show v2 k (tb h hρ r q) = q from th_val h hq, c4, c5, eb1, eb2]
    have hrd2 : ∀ l, (Given k l ∨ ∃ o, 528 ≤ o ∧ l ∈ wd (blk h hρ r) o) → rd' q l := fun l hl => by
      rcases hl with hl | ⟨o, ho, hl⟩
      · exact hrd' l (hrd l (.inl hl)) (fun g => nG g hl) (fun g => nG g hl) (given_mine h hl)
      · exact hrd' l (hrd l (.inr (.inr ⟨o, by omega, hl⟩))) (wd_disj (o := o) (o' := 128) (by omega) l hl) (wd_disj (o := o) (o' := 256) (by omega) l hl) (mine_off h hρ hl)
    refine (Lw.bkN h hρ (n := 0) (J := J) (g := gL k ρ (blk h hρ r) (fun i => pv < kp k d ρ L r (J i)) (fun i => kp k d ρ L r (J i) = pv) (plA (lo + A)) (plT rm hi (tot + hi)) (fun i => J i + s)) hr hF hq hE (c4 ▸ hMd2 hq) hJ2 (gL_locs h hρ (fun _ _ e => by obtain ⟨_, _⟩ := hpA e; omega) fun _ _ e => by obtain ⟨_, _⟩ := hpT e; omega) hrd2 (fun i hi' n es X hr1 hX => ?_) fun es hes => Lw.stop (T := .done) ⟨hes, rfl⟩ trivial).mono (by omega)
    exact Lw.tkE h hρ (c := cf q) (n := n) (i := i) (J := J) (es := es) (X := X) (a := win k (tb h hρ r q) + (1280 + (156284 - 4 * i))) hr hL hL2 (c1.trans hs) c2 c7 (c3 ▸ hpv) (c6 ▸ hrm) hM2 rfl (by omega) (by omega) (hJ2 i hi').1 (hJ2 i hi').2 (hb2 _ (.inl rfl)) (hb2 _ (.inr rfl)) hr1 (by rw [c1, c3, c6]; exact hX)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.endL
