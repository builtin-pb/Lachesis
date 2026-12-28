import Kernels.TopK.E4

/-! # The fourth step's second phase: the chosen indices go out -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

theorem out_adrR {g : Nat} (hg : g < 2048) : dis 64 (AluOp.apply (.add 64) [v41 k (tb h hρ r q), AluOp.apply (.mulWide 32 false) [g, 4]]) 0 = Arr.output.addr k + 8192 * ρ + 4 * g := by
  have h2 := h.arr_lt .output; have h3 := (h.row33 (tb h hρ r q)).2
  simp only [Arr.size] at h2
  rw [s41 h, a_add64, a_mulWide]
  unfold obase
  rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), dis0 (by omega)]; omega

/-- The address of the place `g`, found with a mask. -/
theorem out_adrM {z b g : Nat} (e : z + b % 65536 = g) (hg : g < 2048) : dis 64 (AluOp.apply (.add 64) [v41 k (tb h hρ r q), AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [AluOp.apply (.add 32) [z, b], 2]], 8188]]) 0 = Arr.output.addr k + 8192 * ρ + 4 * g := by
  rw [← out_adrR h hρ (q := q) hg]
  have : AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [AluOp.apply (.add 32) [z, b], 2]], 8188] = AluOp.apply (.mulWide 32 false) [g, 4] := by
    rw [a_add, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_mulWide, show ∀ x, AluOp.apply (.cvt 64 32 false) [x] = x % 2 ^ 32 % 2 ^ 64 from fun _ => rfl, show ∀ x, AluOp.apply (.and 64) [x, 8188] = (x &&& 8188) % 2 ^ 64 from fun _ => rfl, show 8188 = (2 ^ 11 - 1) * 2 ^ 2 from rfl, and_mid]
    omega
  rw [this]

/-- One chosen index goes out, to its place within the row's 2,048. -/
theorem Lw.ch1 {o z b g p s : Nat} {X : Tree} {a : Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0) (hr : r < 8) (e : z + b % 65536 = g) (hg : g < 2048) (hM : Holds4 M (blk h hρ r) o p) (hp : p + s < 2 ^ 32) (hrd : ∀ l ∈ wd (blk h hρ r) o, rd q l ∧ ∀ y ∈ es, l ∉ y.locs)
    (hX : Lw (eb h hρ r) M rd q Q n (es ++ [.put (outw k ρ g) (p + s)]) X) :
    Lw (eb h hρ r) M rd q Q (n + 2) es (.act (.ld (.sp .shared) 4 1 a) fun x => .act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k (tb h hρ r q), AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [AluOp.apply (.add 32) [z, b], 2]], 8188]]) 0) [AluOp.apply (.add 32) [x.getD 0 0, s]]) fun _ => X) := by
  rw [ha]
  refine Lw.ldR h hρ (n := n + 1) (o := o) (m := 1) (x := fun _ => p) rfl (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ?_) ?_
  · obtain rfl : i = 0 := by omega
    exact hM
  · obtain rfl : i = 0 := by omega
    exact hrd l hl
  · rw [out_adrM h hρ e hg]
    simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, show AluOp.apply (.add 32) [p, s] = p + s from ad_eq hp]
    refine .st (fps := [outw k ρ g]) (out_elems h _ hρ hg rfl) (List.pairwise_singleton _ _) ?_
    have e : (p + s) % 4294967296 = p + s := Nat.mod_eq_of_lt hp
    simpa [e] using hX
end

section
variable {t : Thread k}
set_option maxRecDepth 100000 in
theorem T2773_next {F s A E e' : Nat} : (T2773 (t := t) F s A E e').next [] = .act (.ld (.sp .shared) 4 1 (win k t + (1176 + 0))) fun a => br (AluOp.apply (.setp .ge 32 false) [v2 k t, A])
    (br (AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [AluOp.apply (.add 32) [A, v2152 k t], 3072], 3072])
      (T39589 (t := t) F F s A E e' (a.getD 0 0) (v2 k t) 0)
      (T2807 (t := t) F s A E e' (a.getD 0 0) (AluOp.apply (.add 32) [A, v2152 k t]) (v2 k t))) (T2853 (t := t) F s E e' (AluOp.apply (.shr 32 false) [a.getD 0 0, 16])) := by
  unfold T2773; rfl
set_option maxRecDepth 100000 in
theorem T39589_eq {F m s A E e' P z c : Nat} : T39589 (t := t) F (m + 1) s A E e' P z c = .tau (
    .act (.ld (.sp .shared) 4 1 (dis 32 (AluOp.apply (.add 32) [win k t + 1280, AluOp.apply (.shl 32) [z, 2]]) 148096)) fun x => .act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k t, AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [AluOp.apply (.add 32) [z, P], 2]], 8188]]) 0) [AluOp.apply (.add 32) [x.getD 0 0, s]]) fun _ =>
      br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [c, 1], AluOp.apply (.and 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [A, v2152 k t], 10], 1], 3]]) (T2807 (t := t) F s A E e' P (AluOp.apply (.add 32) [A, v2152 k t]) (AluOp.apply (.add 32) [z, 1024])) (T39589 (t := t) F m s A E e' P (AluOp.apply (.add 32) [z, 1024]) (AluOp.apply (.add 32) [c, 1]))) := rfl
set_option maxRecDepth 100000 in
theorem T2807_eq {F s A E e' P y z : Nat} (hy : y < 3072) : T2807 (t := t) F s A E e' P y z = T2853 (t := t) F s E e' (AluOp.apply (.shr 32 false) [P, 16]) := by
  unfold T2807; rw [a_ltu, br_yes (by omega)]
end

/-- What thread `q` sends out of the `A` chosen indices `I`, from the place `pa` on. -/
def chL (k : KLaunch) (ρ A pa s : Nat) (I : Nat → Nat) (q : Nat) : List Eff := (if q < A then [.put (outw k ρ (pa + q)) (I q + s)] else []) ++ if q + 1024 < A then [.put (outw k ρ (pa + (q + 1024))) (I (q + 1024) + s)] else []

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

theorem outw_off {g o : Nat} (hg : g < 2048) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : l ∉ outw k ρ g := fun h2 => by
  obtain ⟨_, _, e⟩ := mine_heap h (outw_mine h hρ hg l h2)
  obtain ⟨_, _, e'⟩ := wd_mem.1 hl
  rw [e'] at e; cases e

set_option maxRecDepth 100000 in
/-- The first loop, over the chosen. -/
theorem Lw.chosen {F s A E e' P : Nat} {I : Nat → Nat} (hF : 2 ≤ F) (hr : r < 8) (hq : q < 1024) (hP : HoldsV M (blk h hρ r) nmP 0 P ∧ P < 2 ^ 32) (hA : P % 65536 + A ≤ 2047) (hI : ∀ i < A, Holds4 M (blk h hρ r) (148096 + 4 * i) (I i) ∧ I i + s < 2 ^ 32)
    (hrdP : ∀ l ∈ wv (blk h hρ r) nmP 0, rd q l) (hrd : ∀ i < A, ∀ l ∈ wd (blk h hρ r) (148096 + 4 * i), rd q l)
    (hX : Lw (eb h hρ r) M rd q Q n (chL k ρ A (P % 65536) s I q) (T2853 (t := tb h hρ r q) F s E e' (AluOp.apply (.shr 32 false) [P, 16]))) :
    Lw (eb h hρ r) M rd q Q (n + 8) [] ((T2773 (t := tb h hρ r q) F s A E e').next []) := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  rw [T2773_next]
  refine Lw.ldV h hρ (n := n + 7) (fun h1 h2 h3 => shLoc_P h1 h2 h3) (by omega) (by omega) (by omega) hP (fun l hl => ⟨hrdP l hl, by simp⟩) ?_
  rw [List.getD_cons_zero, h19, a_geu, Nat.mod_eq_of_lt (show A < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  swap
  · have hc := ind_ne.1 hc
    have e : chL k ρ A (P % 65536) s I q = [] := by unfold chL; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    rw [e] at hX; exact hX.mono (by omega)
  have hc := ind_eq.1 hc
  have ey : AluOp.apply (.add 32) [A, v2152 k (tb h hρ r q)] = A - 1 - q := by
    rw [v2152, h19]; simp only [AluOp.apply]; rw [Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
    change (A + (2 ^ 32 - 1 - q)) % 2 ^ 32 = _; omega
  have e2 : AluOp.apply (.shr 32 false) [A - 1 - q, 10] = (A - 1 - q) / 1024 := by rw [a_shr, show Nat.min (10 % 2 ^ 32) 32 = 10 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have e3 : AluOp.apply (.and 32) [A - 1 - q, 3072] = (A - 1 - q) / 1024 % 4 * 1024 := by rw [a_and, show 3072 = (2 ^ 2 - 1) * 2 ^ 10 from rfl, and_mid]; omega
  have e4 : AluOp.apply (.setp .eq 32 false) [(A - 1 - q) / 1024 % 4 * 1024, 3072] = 0 := by rw [a_eq, ind_eq]; omega
  have e7 : AluOp.apply (.and 32) [AluOp.apply (.add 32) [(A - 1 - q) / 1024, 1], 3] = (A - 1 - q) / 1024 + 1 := by
    rw [a_add, a_and, show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e8 (c : Nat) (hc : c < 4) : AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [c, 1], (A - 1 - q) / 1024 + 1] = ind (¬c = (A - 1 - q) / 1024) := by rw [a_add, a_ne]; exact ind_iff (by omega)
  have a1 : AluOp.apply (.add 32) [q, 1024] = q + 1024 := ad_eq (by omega)
  rw [ey, e3, e4, br_zero rfl]
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  rw [T39589_eq, ey, e2, e7, e8 0 (by omega), a1]
  have h0 := hI q (by omega)
  refine .tau (Lw.ch1 h hρ (n := n + 4) (o := 148096 + 4 * q) (p := I q) (tbl_adr h hρ (o := 148096) hr (by omega) (by omega)) (by omega) (by omega) hr (g := P % 65536 + q) (by omega) (by omega) h0.1 h0.2 (fun l hl => ⟨hrd q (by omega) l hl, by simp⟩) ?_)
  rw [List.nil_append]
  by_cases h2 : q + 1024 < A
  · have ed : (A - 1 - q) / 1024 = 1 := by omega
    have h1 := hI (q + 1024) h2
    rw [br_yes (by omega), T39589_eq, ey, e2, e7, show AluOp.apply (.add 32) [0, 1] = 1 from rfl, e8 1 (by omega), br_not (by omega)]
    refine .tau (Lw.ch1 h hρ (n := n + 1) (o := 148096 + 4 * (q + 1024)) (p := I (q + 1024)) (tbl_adr h hρ (o := 148096) hr (by omega) (by omega)) (by omega) (by omega) hr (g := P % 65536 + (q + 1024)) (by omega) (by omega) h1.1 h1.2 (fun l hl => ⟨hrd _ h2 l hl, fun y hy hl' => ?_⟩) ?_)
    · rw [List.mem_singleton.1 hy] at hl'; exact outw_off h hρ (by omega) hl hl'
    · rw [T2807_eq (by omega)]
      unfold chL at hX
      rw [ite_eq_left (by omega), ite_eq_left h2] at hX
      exact hX.mono (by omega)
  · rw [br_not (by omega), T2807_eq (by omega)]
    unfold chL at hX
    rw [ite_eq_left (by omega), ite_eq_right h2, List.append_nil] at hX
    exact hX.mono (by omega)
end

/-- A word of the row's workspace: of the pair `g`, the `j`-th. -/
def wsw (k : KLaunch) (ρ g j : Nat) : Fp := (List.range 4).map fun i => gb k (Arr.workspace.addr k + 16384 * ρ + 8 * g + 4 * j + i)

section
variable {t : Thread k}
set_option maxRecDepth 100000 in
theorem T2853_eq {F s E e' pe : Nat} : T2853 (t := t) F s E e' pe = br (AluOp.apply (.setp .le 32 false) [E, v2 k t]) (.act (.ld (.sp .shared) 4 1 (win k t + (1180 + 0))) fun a =>
    T2868 (t := t) F F s e' (v2 k t) pe (AluOp.apply (.add 32) [pe, a.getD 0 0])) (T2888 (t := t) F) := rfl
set_option maxRecDepth 100000 in
theorem T2868_eq {F m s e' i pe pt : Nat} : T2868 (t := t) F (m + 1) s e' i pe pt = .tau (.act (.ld (.sp .shared) 8 1 (dis 32 (AluOp.apply (.add 32) [win k t + 1280, AluOp.apply (.shl 32) [i, 3]]) 528)) fun a =>
    let Z := br (AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [i, 1024], e']) (T2888 (t := t) F) (T2868 (t := t) F m s e' (AluOp.apply (.add 32) [i, 1024]) pe pt)
    let Y := br (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i, pe], 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v1266 k t, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [i, pe], 8]]) 0) [AluOp.apply (.add 32) [bits (a.getD 0 0) (0 * 32) 32, s], bits (a.getD 0 0) (1 * 32) 32]) fun _ => Z) Z
    br (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [i, pt], 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k t, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [i, pt], 4]]) 0) [AluOp.apply (.add 32) [bits (a.getD 0 0) (0 * 32) 32, s]]) fun _ => Y) Y) := rfl
theorem T2888_arr {F : Nat} : ∃ K K', T2888 (t := t) F = .act (.arr 9653) K ∧ K [] = .act (.await 9654) K' := ⟨_, _, rfl, rfl⟩
end

/-- One tie's stores: in the output behind all the chosen, and in the workspace, where there is room. -/
def t1L (k : KLaunch) (ρ g1 g2 x v : Nat) : List Eff := (if g2 < 2048 then [.put (outw k ρ g2) x] else []) ++ if g1 < 2048 then [.put (wsw k ρ g1 0) x, .put (wsw k ρ g1 1) v] else []
/-- What thread `q` sends out of its block's first `te` ties `J`, of bits `V`. -/
def tiL (k : KLaunch) (ρ te pe TA s : Nat) (J V : Nat → Nat) (q : Nat) : List Eff := (if q < te then t1L k ρ (pe + q) (TA + (pe + q)) (J q + s) (V q) else []) ++ if q + 1024 < te then t1L k ρ (pe + (q + 1024)) (TA + (pe + (q + 1024))) (J (q + 1024) + s) (V (q + 1024)) else []

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

theorem Lw.ldR8 {a o x y : Nat} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 8 ≤ 156416) (h4 : o % 8 = 0) (hx : Holds4 M (blk h hρ r) o x) (hy : Holds4 M (blk h hρ r) (o + 4) y) (hx' : x < 2 ^ 32) (hy' : y < 2 ^ 32)
    (hr : ∀ l, l ∈ wd (blk h hρ r) o ∨ l ∈ wd (blk h hρ r) (o + 4) → rd q l ∧ ∀ y ∈ es, l ∉ y.locs) (hK : ∀ a : List Nat, bits (a.getD 0 0) (0 * 32) 32 = x → bits (a.getD 0 0) (1 * 32) 32 = y → Lw (eb h hρ r) M rd q Q n es (K a)) :
    Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.ld (.sp .shared) 8 1 a) K) := by
  have he := h.elems_sr (tb h hρ r q) (w := 8) (m := 1) (a := a) (o := o) ha (by omega) (by decide) (by omega) (by decide)
  refine .ld he (vs := [x + 2 ^ 32 * y]) ?_ (fun fp hf l hl => ?_) (hK _ ?_ ?_)
  · have e0 := hx 0 (by omega); have e1 := hx 1 (by omega); have e2 := hx 2 (by omega); have e3 := hx 3 (by omega)
    have f0 := hy 0 (by omega); have f1 := hy 1 (by omega); have f2 := hy 2 (by omega); have f3 := hy 3 (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at e0 e1 e2 e3 f0 f1 f2 f3
    simp only [show List.range 1 = [0] from rfl, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Mem.word, Nat.zero_mul, Nat.add_zero,
      show ((tb h hρ r q).1 : Nat) = blk h hρ r from rfl, e0, e1, e2, e3, f0, f1, f2, f3, Cell.get]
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

theorem elems_ws {g : Nat} (hg : g < 2048) : (eb h hρ r q).elems (.sp .global) 4 2 (Arr.workspace.addr k + 16384 * ρ + 8 * g) = some [wsw k ρ g 0, wsw k ρ g 1] := by
  obtain ⟨h1, h2⟩ := h.host.arrays .workspace
  have h3 : 8 ∣ Arr.workspace.addr k := h1
  simp only [Arr.size] at h2
  have : (ρ + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hρ
  rw [h.elems_gl _ h2 (by omega) (by omega) (by omega) (by omega)]
  simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, wsw]

theorem wsw_mine {g j : Nat} (hg : g < 2048) (hj : j < 2) : ∀ l ∈ wsw k ρ g j, Mine k ρ l := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  have := List.mem_range.1 hi
  exact ⟨_, .inr ⟨by omega, by omega⟩, hρ, rfl⟩

/-- One tie. -/
theorem Lw.tie1 {o g1 g2 ws x v s : Nat} {Z : Tree} {a : Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 8 ≤ 156416) (h4 : o % 8 = 0) (hr : r < 8) (hg1 : g1 < 2 ^ 31) (hg2 : g2 < 2 ^ 32) (hws : g1 < 2048 → ws = Arr.workspace.addr k + 16384 * ρ + 8 * g1)
    (hx : Holds4 M (blk h hρ r) o x) (hv : Holds4 M (blk h hρ r) (o + 4) v) (hxs : x + s < 2 ^ 32) (hv' : v < 2 ^ 32) (hrd : ∀ l, l ∈ wd (blk h hρ r) o ∨ l ∈ wd (blk h hρ r) (o + 4) → rd q l ∧ ∀ y ∈ es, l ∉ y.locs)
    (hZ : Lw (eb h hρ r) M rd q Q n (es ++ t1L k ρ g1 g2 (x + s) v) Z) :
    Lw (eb h hρ r) M rd q Q (n + 3) es (.act (.ld (.sp .shared) 8 1 a) fun a =>
      br (AluOp.apply (.setp .gt 32 false) [g2, 2047]) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [v41 k (tb h hρ r q), AluOp.apply (.mulWide 32 false) [g2, 4]]) 0) [AluOp.apply (.add 32) [bits (a.getD 0 0) (0 * 32) 32, s]]) fun _ =>
        br (AluOp.apply (.setp .gt 32 false) [g1, 2047]) (.act (.st (.sp .global) 4 (dis 64 ws 0) [AluOp.apply (.add 32) [bits (a.getD 0 0) (0 * 32) 32, s], bits (a.getD 0 0) (1 * 32) 32]) fun _ => Z) Z)
        (br (AluOp.apply (.setp .gt 32 false) [g1, 2047]) (.act (.st (.sp .global) 4 (dis 64 ws 0) [AluOp.apply (.add 32) [bits (a.getD 0 0) (0 * 32) 32, s], bits (a.getD 0 0) (1 * 32) 32]) fun _ => Z) Z)) := by
  rw [ha]
  refine Lw.ldR8 h hρ (n := n + 2) (o := o) rfl h2 h4 hx hv (by omega) hv' hrd fun a b1 b2 => ?_
  rw [b1, b2, show AluOp.apply (.add 32) [x, s] = x + s from ad_eq hxs, a_gtu, a_gtu, Nat.mod_eq_of_lt hg2, Nat.mod_eq_of_lt (show g1 < 2 ^ 32 by omega)]
  have e1 : (x + s) % 4294967296 = x + s := Nat.mod_eq_of_lt hxs
  have e2 : v % 4294967296 = v := Nat.mod_eq_of_lt hv'
  have snd {es' : List Eff} (hZ : Lw (eb h hρ r) M rd q Q n (es' ++ if g1 < 2048 then [.put (wsw k ρ g1 0) (x + s), .put (wsw k ρ g1 1) v] else []) Z) :
      Lw (eb h hρ r) M rd q Q (n + 1) es' (br (ind (2047 % 2 ^ 32 < g1)) (.act (.st (.sp .global) 4 (dis 64 ws 0) [x + s, v]) fun _ => Z) Z) := by
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      have hg : g1 < 2048 := by omega
      rw [ite_eq_left hg] at hZ
      have hb := h.arr_lt .workspace
      simp only [Arr.size] at hb
      have : (ρ + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hρ
      rw [hws hg, dis0 (by omega)]
      refine .st (fps := [wsw k ρ g1 0, wsw k ρ g1 1]) (elems_ws h hρ hg) (List.pairwise_pair.2 fun l h1 h2 => ?_) (by simpa [e1, e2] using hZ)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1; obtain ⟨i', hi', e⟩ := List.mem_map.1 h2
      have hi := List.mem_range.1 hi; have hi' := List.mem_range.1 hi'
      have hbuf := (h.host.arrays .workspace).2
      simp only [Arr.size] at hbuf
      have := h.gb_inj hbuf hbuf ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
      omega
    · have hc := ind_ne.1 hc
      rw [ite_eq_right (by omega), List.append_nil] at hZ
      exact hZ.mono (by omega)
  unfold t1L at hZ
  rw [← List.append_assoc] at hZ
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc := ind_eq.1 hc
    rw [ite_eq_left (show g2 < 2048 by omega)] at hZ
    rw [out_adrR h hρ (by omega)]
    refine .st (fps := [outw k ρ g2]) (out_elems h _ hρ (by omega) rfl) (List.pairwise_singleton _ _) ?_
    have := snd hZ
    simpa [e1] using this
  · have hc := ind_ne.1 hc
    rw [ite_eq_right (show ¬g2 < 2048 by omega), List.append_nil] at hZ
    exact (snd hZ).mono (by omega)

/-- A thread's stores of the phase are of the row's own global memory. -/
theorem t1L_mine {g1 g2 x v : Nat} : ∀ e ∈ t1L k ρ g1 g2 x v, Wordy e ∧ ∀ l ∈ e.locs, Mine k ρ l := by
  intro e he
  unfold t1L at he
  have hn {g j : Nat} (hg : g < 2048) (hj : j < 2) : (wsw k ρ g j).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
    have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
    have hbuf := (h.host.arrays .workspace).2
    simp only [Arr.size] at hbuf
    have : (ρ + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hρ
    have := h.gb_inj hbuf hbuf ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hab
    omega
  rcases List.mem_append.1 he with he | he <;> split at he
  · rw [List.mem_singleton.1 he]; exact ⟨outw_nodup h hρ ‹_›, outw_mine h hρ ‹_›⟩
  · cases he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨hn ‹_› (by omega), wsw_mine h hρ ‹_› (by omega)⟩
    · exact ⟨hn ‹_› (by omega), wsw_mine h hρ ‹_› (by omega)⟩
  · cases he
theorem mine_off {l : Loc} {o : Nat} (hl : l ∈ wd (blk h hρ r) o) : ¬Mine k ρ l := fun hm => by
  obtain ⟨_, _, e⟩ := mine_heap h hm; obtain ⟨_, _, e'⟩ := wd_mem.1 hl
  rw [e'] at e; cases e
theorem mine_offV {l : Loc} {nm : String} {o : Nat} (hl : l ∈ wv (blk h hρ r) nm o) : ¬Mine k ρ l := fun hm => by
  obtain ⟨_, _, e⟩ := mine_heap h hm; obtain ⟨_, _, e'⟩ := wv_mem.1 hl
  rw [e'] at e; cases e

theorem ws_adr {g : Nat} (hg : g < 2048) : AluOp.apply (.add 64) [v1266 k (tb h hρ r q), AluOp.apply (.mulWide 32 false) [g, 8]] = Arr.workspace.addr k + 16384 * ρ + 8 * g := by
  have hb := h.arr_lt .workspace
  simp only [Arr.size] at hb
  have h1 : (ρ + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hρ
  rw [s1266 h, wbase, show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r, a_mulWide, a_add64]
  norm_num; omega
/-- The pair `i` of the staged ties. -/
theorem pair_adr {i : Nat} (hr : r < 8) (hi : i < 2048) : dis 32 (AluOp.apply (.add 32) [win k (tb h hρ r q) + 1280, AluOp.apply (.shl 32) [i, 3]]) 528 = win k (tb h hρ r q) + (1280 + (528 + 8 * i)) := by
  have hw := win_r h hρ (q := q) hr
  rw [a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, a_add]
  exact (disp (j := 528) (by omega)).trans (by omega)

set_option maxRecDepth 100000 in
/-- The second loop, over the ties. -/
theorem Lw.ties {F s E TA pe te : Nat} {J V : Nat → Nat} (hF : 2 ≤ F) (hr : r < 8) (hq : q < 1024) (hte : te = min E 2048) (hE : E < 2 ^ 32) (hp2 : pe + te ≤ 16384) (hTA : HoldsV M (blk h hρ r) nmA 0 TA ∧ TA ≤ 2047)
    (hJ : ∀ i < te, Holds4 M (blk h hρ r) (528 + 8 * i) (J i) ∧ J i + s < 2 ^ 32 ∧ Holds4 M (blk h hρ r) (532 + 8 * i) (V i) ∧ V i < 2 ^ 32)
    (hrdA : ∀ l ∈ wv (blk h hρ r) nmA 0, rd q l) (hrd : ∀ i < te, ∀ l, l ∈ wd (blk h hρ r) (528 + 8 * i) ∨ l ∈ wd (blk h hρ r) (532 + 8 * i) → rd q l) (hes : ∀ y ∈ es, ∀ l ∈ y.locs, Mine k ρ l)
    (hX : Lw (eb h hρ r) M rd q Q n (es ++ tiL k ρ te pe TA s J V q) (T2888 (t := tb h hρ r q) F)) :
    Lw (eb h hρ r) M rd q Q (n + 9) es (T2853 (t := tb h hρ r q) F s E te pe) := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  rw [T2853_eq, h19, a_leu, Nat.mod_eq_of_lt (show E < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  swap
  · have hc := ind_ne.1 hc
    have e : tiL k ρ te pe TA s J V q = [] := by unfold tiL; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    rw [e, List.append_nil] at hX; exact hX.mono (by omega)
  have hc := ind_eq.1 hc
  refine Lw.ldV h hρ (n := n + 8) (fun h1 h2 h3 => shLoc_A h1 h2 h3) (by omega) (by omega) (by omega) ⟨hTA.1, by omega⟩ (fun l hl => ⟨hrdA l hl, fun y hy hl' => mine_offV h hρ hl (hes y hy l hl')⟩) ?_
  have e2 : AluOp.apply (.add 32) [q, pe] = pe + q := by rw [a_add]; omega
  have e3 : AluOp.apply (.add 32) [pe, TA] = pe + TA := ad_eq (by omega)
  rw [List.getD_cons_zero, e3]
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  rw [T2868_eq, e2, show AluOp.apply (.add 32) [q, pe + TA] = TA + (pe + q) by rw [a_add]; omega]
  obtain ⟨j1, j2, j3, j4⟩ := hJ q (by omega)
  have hoff {i : Nat} {es' : List Eff} (hes' : ∀ y ∈ es', ∀ l ∈ y.locs, Mine k ρ l) (hi : i < te) : ∀ l, l ∈ wd (blk h hρ r) (528 + 8 * i) ∨ l ∈ wd (blk h hρ r) (528 + 8 * i + 4) → rd q l ∧ ∀ y ∈ es', l ∉ y.locs := fun l hl => by
    rw [show 528 + 8 * i + 4 = 532 + 8 * i by omega] at hl
    exact ⟨hrd i hi l hl, fun y hy hl' => hl.elim (fun h1 => mine_off h hρ h1 (hes' y hy l hl')) fun h1 => mine_off h hρ h1 (hes' y hy l hl')⟩
  refine .tau (Lw.tie1 h hρ (n := n + 4) (o := 528 + 8 * q) (pair_adr h hρ hr (by omega)) (by omega) (by omega) hr (by omega) (by omega) (fun hg => ws_adr h hρ hg) j1 (by rw [show 528 + 8 * q + 4 = 532 + 8 * q by omega]; exact j3) j2 j4 (hoff hes (by omega)) ?_)
  have e4 : AluOp.apply (.add 32) [q, 1024] = q + 1024 := ad_eq (by omega)
  have e5 : AluOp.apply (.setp .lt 32 false) [q + 1024, te] = ind (q + 1024 < te) := by rw [a_ltu]; exact ind_iff (by omega)
  rw [e4, e5]
  unfold tiL at hX
  rw [ite_eq_left (show q < te by omega)] at hX
  refine Lw.br' (fun hc2 => ?_) fun hc2 => ?_
  · have hc2 := ind_eq.1 hc2
    rw [ite_eq_right hc2, List.append_nil] at hX
    exact hX.mono (by omega)
  · have hc2 := ind_ne.1 hc2
    rw [ite_eq_left hc2, ← List.append_assoc] at hX
    rw [T2868_eq]
    obtain ⟨j1, j2, j3, j4⟩ := hJ (q + 1024) hc2
    rw [show AluOp.apply (.add 32) [q + 1024, pe] = pe + (q + 1024) by rw [a_add]; omega, show AluOp.apply (.add 32) [q + 1024, pe + TA] = TA + (pe + (q + 1024)) by rw [a_add]; omega]
    refine .tau (Lw.tie1 h hρ (n := n) (o := 528 + 8 * (q + 1024)) (pair_adr h hρ hr (by omega)) (by omega) (by omega) hr (by omega) (by omega) (fun hg => ws_adr h hρ hg) j1 (by rw [show 528 + 8 * (q + 1024) + 4 = 532 + 8 * (q + 1024) by omega]; exact j3) j2 j4 (hoff (fun y hy => (List.mem_append.1 hy).elim (hes y) fun h' => (t1L_mine h hρ y h').2) hc2) ?_)
    have e9 : AluOp.apply (.add 32) [q + 1024, 1024] = q + 2048 := ad_eq (by omega)
    have e10 : AluOp.apply (.setp .lt 32 false) [q + 2048, te] = 0 := by rw [a_ltu, ind_eq]; omega
    rw [e9, e10, br_zero rfl]
    exact hX
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.ties
