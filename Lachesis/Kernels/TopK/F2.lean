import Kernels.TopK.F1

/-! # The fifth step: block 0 ranks the ties of the workspace -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

namespace Far

section
variable {t : Thread k}
theorem T2921_eq (F ab n K0 ac id ke e : Nat) : T2921 (t := t) F ab n K0 ac id ke e = br (AluOp.apply (.setp .ge 32 false) [v1104 k t, n])
    (.act (.ld (.sp .global) 8 1 (dis 64 (v2245 k t) 8192)) fun a => T2938 (t := t) F ab ac id ke (AluOp.apply (.or 32) [AluOp.apply (.xor 32) [tk (bits (a.getD 0 0) (1 * 32) 32), K0], e]) 1 (bits (a.getD 0 0) (0 * 32) 32) (tk (bits (a.getD 0 0) (1 * 32) 32)))
    (T2938 (t := t) F ab ac id ke e 0 0 0) := by
  unfold T2921; rfl
theorem T2888_next (F : Nat) : ((T2888 (t := t) F).next []).next [] = br (v31 k t) (.act (.ld (.sp .shared) 4 1 (win k t + (1180 + 0))) fun a => .act (.ld (.sp .shared) 4 1 (win k t + (1184 + 0))) fun b =>
    br (AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [b.getD 0 0, a.getD 0 0], 2049]) (.act (.ld (.sp .global) 4 1 (dis 64 (v1266 k t) 4)) fun c => br (AluOp.apply (.setp .ge 32 false) [v2 k t, b.getD 0 0])
      (.act (.ld (.sp .global) 8 1 (dis 64 (v2245 k t) 0)) fun x => T2921 (t := t) F (a.getD 0 0) (b.getD 0 0) (tk (c.getD 0 0)) 1 (bits (x.getD 0 0) (0 * 32) 32) (tk (bits (x.getD 0 0) (1 * 32) 32)) (AluOp.apply (.xor 32) [tk (bits (x.getD 0 0) (1 * 32) 32), tk (c.getD 0 0)]))
      (T2921 (t := t) F (a.getD 0 0) (b.getD 0 0) (tk (c.getD 0 0)) 0 0 0 0)) .done) .done := by
  unfold T2888; rfl
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff}
include h hρ

theorem wsp {g : Nat} (hg : g < 2048) : k.Buffer (Arr.workspace.addr k) (rows k * 16384) ∧ 8 ∣ Arr.workspace.addr k ∧ Arr.workspace.addr k + 16384 * ρ + 8 * g + 8 ≤ Arr.workspace.addr k + rows k * 16384 ∧ Arr.workspace.addr k + rows k * 16384 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := h.host.arrays .workspace
  have hb := h.arr_lt .workspace
  simp only [Arr.size] at h2 hb
  have : (ρ + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hρ
  exact ⟨h2, h1, by omega, by omega⟩

/-- The addresses of the thread's two places, and of the first tie's bits. -/
theorem ws_a (hq : q < 1024) : dis 64 (v2245 k (th h (blk h hρ 0) q)) 0 = Arr.workspace.addr k + 16384 * ρ + 8 * q ∧ dis 64 (v2245 k (th h (blk h hρ 0) q)) 8192 = Arr.workspace.addr k + 16384 * ρ + 8 * (q + 1024) ∧ dis 64 (v1266 k (th h (blk h hρ 0) q)) 4 = Arr.workspace.addr k + 16384 * ρ + 4 := by
  obtain ⟨-, -, h3, h4⟩ := wsp h hρ (g := 2047) (by omega)
  have h5 := (h.row33 (th h (blk h hρ 0) q)).2
  have h18 : v1 k (th h (blk h hρ 0) q) = ρ := blk_row h hρ 0
  have h19 : v2 k (th h (blk h hρ 0) q) = q := th_val h hq
  have e1 : v1266 k (th h (blk h hρ 0) q) = Arr.workspace.addr k + 16384 * ρ := by
    rw [v1266, v1265, v24, h18, a_shl, show Nat.min (11 % 2 ^ 32) 32 = 11 from rfl, a_mulWide, a_add64, show v70005 k (th h (blk h hρ 0) q) = Arr.workspace.addr k from rfl]; omega
  have e2 : v2245 k (th h (blk h hρ 0) q) = Arr.workspace.addr k + 16384 * ρ + 8 * q := by
    rw [v2245, e1, v2244, h19, a_mulWide, a_add64]; omega
  rw [e1, e2]
  exact ⟨(disp (j := 0) (by omega)).trans (by omega), (disp (j := 8192) (by omega)).trans (by omega), (disp (j := 4) (by omega)).trans (by omega)⟩

/-- A tie's two words, loaded together. -/
theorem Lw.ws8 {a g x y : Nat} {K : List Nat → Tree} (hg : g < 2048) (ha : a = Arr.workspace.addr k + 16384 * ρ + 8 * g) (hx : ∀ j l, (wsw k ρ g 0)[j]? = some l → M l = .num (x / 256 ^ j % 256)) (hy : ∀ j l, (wsw k ρ g 1)[j]? = some l → M l = .num (y / 256 ^ j % 256)) (hx' : x < 2 ^ 32) (hy' : y < 2 ^ 32)
    (hr : ∀ l, Mine k ρ l → rd q l ∧ ∀ y ∈ es, l ∉ y.locs) (hK : ∀ a : List Nat, bits (a.getD 0 0) (0 * 32) 32 = x → bits (a.getD 0 0) (1 * 32) 32 = y → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (K a)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.ld (.sp .global) 8 1 a) K) := by
  obtain ⟨h1, h2, h3, -⟩ := wsp h hρ hg
  have he := h.elems_gl (t := th h (blk h hρ 0) q) (w := 8) (m := 1) (a := a) h1 (by omega) (by omega) (by omega) (by omega)
  have hx2 (j : Nat) (hj : j < 4) : M (gb k (a + j)) = .num (x / 256 ^ j % 256) := hx j _ (by simp [wsw, hj, ha])
  have hy2 (j : Nat) (hj : j < 4) : M (gb k (a + (4 + j))) = .num (y / 256 ^ j % 256) := hy j _ (by simp [wsw, hj, ha]; congr 1; omega)
  refine .ld he (vs := [x + 2 ^ 32 * y]) ?_ (fun fp hf l hl => ?_) (hK _ ?_ ?_)
  · have e0 := hx2 0 (by omega); have e1 := hx2 1 (by omega); have e2 := hx2 2 (by omega); have e3 := hx2 3 (by omega)
    have f0 := hy2 0 (by omega); have f1 := hy2 1 (by omega); have f2 := hy2 2 (by omega); have f3 := hy2 3 (by omega)
    simp only [Nat.reduceAdd, Nat.add_zero] at e0 e1 e2 e3 f0 f1 f2 f3
    simp only [show List.range 1 = [0] from rfl, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Mem.word, Nat.zero_mul, Nat.add_zero,
      e0, e1, e2, e3, f0, f1, f2, f3, Cell.get]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.foldr_cons, List.foldr_nil, Option.some.injEq, List.cons.injEq, and_true]
    norm_num; omega
  · simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have hj := List.mem_range.1 hj
    exact hr _ ⟨_, .inr ⟨by omega, by omega⟩, hρ, rfl⟩
  · simp only [List.getD_cons_zero, bits]; omega
  · simp only [List.getD_cons_zero, bits]; omega
/-- A tie's bits. -/
theorem Lw.ws4 {a g y : Nat} {K : List Nat → Tree} (hg : g < 2048) (ha : a = Arr.workspace.addr k + 16384 * ρ + 8 * g + 4) (hy : ∀ j l, (wsw k ρ g 1)[j]? = some l → M l = .num (y / 256 ^ j % 256)) (hy' : y < 2 ^ 32)
    (hr : ∀ l, Mine k ρ l → rd q l ∧ ∀ y ∈ es, l ∉ y.locs) (hK : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (K [y])) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.ld (.sp .global) 4 1 a) K) := by
  obtain ⟨h1, h2, h3, -⟩ := wsp h hρ hg
  have he := h.elems_gl (t := th h (blk h hρ 0) q) (w := 4) (m := 1) (a := a) h1 (by omega) (by omega) (by omega) (by omega)
  have hy2 (j : Nat) (hj : j < 4) : M (gb k (a + j)) = .num (y / 256 ^ j % 256) := hy j _ (by simp [wsw, hj, ha])
  refine .ld he (vs := [y]) ?_ (fun fp hf l hl => ?_) hK
  · have f0 := hy2 0 (by omega); have f1 := hy2 1 (by omega); have f2 := hy2 2 (by omega); have f3 := hy2 3 (by omega)
    simp only [Nat.add_zero] at f0 f1 f2 f3
    simp only [show List.range 1 = [0] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Mem.word, Nat.zero_mul, Nat.add_zero, f0, f1, f2, f3, Cell.get]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.foldr_cons, List.foldr_nil, Option.some.injEq, List.cons.injEq, and_true]
    norm_num; omega
  · simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have hj := List.mem_range.1 hj
    exact hr _ ⟨_, .inr ⟨by omega, by omega⟩, hρ, rfl⟩

set_option maxRecDepth 100000 in
/-- **The first phase**: the ties are loaded from the workspace, unless all have their places. -/
theorem many0 {F B b ab hb : Nat} {Ts : Nat → Tree} {I V : Nat → Nat} (hhb : hb ≤ 2048) (hab : ab ≤ 2047) (hM : Mid k d ρ (blk h hρ 0) M) (hA : HoldsV M (blk h hρ 0) nmA 0 ab) (hE : HoldsV M (blk h hρ 0) nmE 0 hb)
    (hws : ∀ g < hb, (I g < 2 ^ 32 ∧ V g < 2 ^ 32) ∧ M.Has (wsw k ρ g 0) (I g) ∧ M.Has (wsw k ρ g 1) (V g))
    (hT : ∀ q < 1024, Ts q = ((T2888 (t := th h (blk h hρ 0) q) F).next []).next [])
    (won : ab + hb ≤ 2048 → ∀ M', Kept k d ρ (blk h hρ 0) M M' → Won k d ρ M')
    (next : 2048 < ab + hb → ∀ (M' : Mem) (Ts : Nat → Tree) (e : Nat → Nat), Kept k d ρ (blk h hρ 0) M M' → Holds4 M' (blk h hρ 0) 148096 0 → (∀ q < 1024, Differ hb V q (e q)) → (∀ q < 1024, Ts q = (t2940 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q (e q)).next []) → Solo h hρ (B + 46) n (b + 1) M' Ts) : Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  have h17 {q : Nat} : v31 k (th h (blk h hρ 0) q) = 0 := by rw [v31, show v0 k (th h (blk h hρ 0) q) = 0 from blk_rk h hρ (by omega)]; rfl
  have rest (q e : Nat) : (t2940 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e).halts ∧ (t2940 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e).rests := ⟨rfl, rfl⟩
  let lg : List Eff := if 2048 < ab + hb then [.put (wd (blk h hρ 0) 148096) 0] else []
  let Q1 (q : Nat) (es : List Eff) (T : Tree) : Prop := es = lg ∧ if 2048 < ab + hb then ∃ e, Differ hb V q e ∧ T = t2940 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e else T = .done
  have hlg {e : Eff} (he : e ∈ lg) : e = .put (wd (blk h hρ 0) 148096) 0 := by
    simp only [lg] at he; split at he
    · exact List.mem_singleton.1 he
    · cases he
  refine Solo.phaseK h hρ (W := M) (R := fun _ l => l ∈ wd (blk h hρ 0) 148096) (A := fun _ => False) (B := B + 46) Q1 ⟨hM, fun _ _ => rfl⟩ (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, T2888_next]
    have f21 (a n K0 ac id ke e : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => l ∈ wd (blk h hρ 0) 148096) (fun _ => False) [] (0 + 1024 * 0) 0 (T2921 (t := th h (blk h hρ 0) q) F a n K0 ac id ke e) := by
      have f38 (ac id ke e ac' id' ke' : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => l ∈ wd (blk h hρ 0) 148096) (fun _ => False) [] (0 + 1024 * 0) 0 (T2938 (t := th h (blk h hρ 0) q) F a ac id ke e ac' id' ke') := by
        unfold T2938
        refine Free.st' (st_into h hρ (o := 148096) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => ?_) fun _ => .inl rfl
        obtain rfl : i = 0 := by simpa using hi
        exact hl
      rw [T2921_eq]; exact Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => f38 _ _ _ _ _ _ _⟩)) fun _ => f38 _ _ _ _ _ _ _
    exact Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => f21 _ _ _ _ _ _ _⟩)) fun _ => f21 _ _ _ _ _ _ _⟩)) fun _ => trivial⟩)⟩)) fun _ => trivial
  · refine Ww.lanes (P := Q1) (n := B + 45) (fun q hq => ?_) fun q es T hT => ?_
    swap
    · obtain ⟨-, h2⟩ := hT
      split at h2
      · obtain ⟨e, -, rfl⟩ := h2; exact rfl
      · rw [h2]; trivial
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    have hv : v2 k (th h (blk h hρ 0) q') = q' := th_val h hq1
    have hv2 : v1104 k (th h (blk h hρ 0) q') = q' + 1024 := by rw [v1104, hv, a_or, show 1024 = 2 ^ 10 * 1 from rfl, or_high (by omega)]; omega
    obtain ⟨a1, a2, a3⟩ := ws_a h hρ hq1
    have rmine (l : Loc) (hl : Mine k ρ l) : (Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q' → ¬l ∈ wd (blk h hρ 0) 148096) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs :=
      ⟨⟨rd0_own h (.inr hl), fun _ _ => id, id, by simp, fun _ _ _ h0 => mine_off h hρ (r := 0) h0 hl⟩, by simp⟩
    have rvar {nm : String} (hn : nm ≠ srVar.name) (l : Loc) (hl : l ∈ wv (blk h hρ 0) nm 0) : (Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q' → ¬l ∈ wd (blk h hρ 0) 148096) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs := by
      obtain ⟨j, hj, rfl⟩ := wv_mem.1 hl
      have hne (o : Nat) (e : Loc.byte nm (some ((blk h hρ 0 : Fin _), none)) (0 + j) = sr (blk h hρ 0) o) : False := by simp only [sr, Loc.byte.injEq] at e; exact hn e.1
      exact ⟨⟨rd0_own h (.inl ⟨⟨_, _, _, rfl⟩, fun o _ e => hne o e⟩), fun _ _ => id, id, by simp, fun _ _ _ h0 => by obtain ⟨_, _, e⟩ := wd_mem.1 h0; exact hne _ e⟩, by simp⟩
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := names4
    rw [hT q' hq1, T2888_next, h17]
    refine Lw.br' (fun _ => ?_) fun h0 => absurd rfl h0
    refine Lw.ldV h hρ (r := 0) (n := B + 44) (fun h1 h2 h3 => shLoc_A h1 h2 h3) (by omega) (by omega) (by omega) ⟨hA, by omega⟩ (rvar n8) ?_
    refine Lw.ldV h hρ (r := 0) (n := B + 43) (fun h1 h2 h3 => shLoc_E h1 h2 h3) (by omega) (by omega) (by omega) ⟨hE, by omega⟩ (rvar n9) ?_
    beta_reduce
    rw [List.getD_cons_zero, List.getD_cons_zero, show AluOp.apply (.add 32) [hb, ab] = hb + ab from ad_eq (by omega), c_ltu h hρ (by omega) (by omega)]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    swap
    · have hc := ind_ne.1 hc
      exact .stop ⟨by simp only [lg]; rw [ite_eq_right (by omega)], by rw [ite_eq_right (by omega)]⟩ trivial
    have hc := ind_eq.1 hc
    have go {n : Nat} {rd : Nat → Loc → Prop} {e : Nat} (he : Differ hb V q' e) {ac id ke ac' id' ke' : Nat} (h1 : ac = (cand0 hb I V).ac q' ∧ id = (cand0 hb I V).id q' ∧ ke = (cand0 hb I V).ke q') (h2 : ac' = (cand0 hb I V).ac (q' + 1024) ∧ id' = (cand0 hb I V).id (q' + 1024) ∧ ke' = (cand0 hb I V).ke (q' + 1024)) :
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q' (Q1 q') (n + 1) [] (T2938 (t := th h (blk h hρ 0) q') F ab ac id ke e ac' id' ke') := by
      obtain ⟨rfl, rfl, rfl⟩ := h1; obtain ⟨rfl, rfl, rfl⟩ := h2
      rw [T2938_eq]
      exact Lw.stS h hρ (n := n) (o := 148096) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (.stop ⟨by simp only [lg]; rw [ite_eq_left (by omega)]; simp, by rw [ite_eq_left (by omega)]; exact ⟨e, he, rfl⟩⟩ rfl)
    have go21 {n e ac id ke : Nat} (he : ∀ b < 32, e.testBit b = false → q' < hb → (tk (V q')).testBit b = (tk (V 0)).testBit b) (h1 : ac = (cand0 hb I V).ac q' ∧ id = (cand0 hb I V).id q' ∧ ke = (cand0 hb I V).ke q') :
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬l ∈ wd (blk h hρ 0) 148096) q' (Q1 q') (n + 2) [] (T2921 (t := th h (blk h hρ 0) q') F ab hb (tk (V 0)) ac id ke e) := by
      rw [T2921_eq, hv2, c_geu h hρ (by omega) (by omega)]
      refine Lw.br' (fun hc => ?_) fun hc => (go (n := n) (e := e) ?_ h1 ?_).mono (by omega)
      · have hj : q' + 1024 < hb := by have := ind_eq.1 hc; omega
        obtain ⟨⟨i1, i2⟩, i3, i4⟩ := hws _ hj
        refine Lw.ws8 h hρ (n := n + 1) (g := q' + 1024) (by omega) a2 i3 i4 i1 i2 rmine fun a e1 e2 => ?_
        rw [e1, e2]
        refine go (fun b hb e0 j hj1 hj2 => ?_) h1 ?_
        · rw [a_or, Nat.testBit_mod_two_pow, Nat.testBit_or, decide_eq_true hb, Bool.true_and, Bool.or_eq_false_iff] at e0
          rcases hj1 with rfl | rfl
          · exact he b hb e0.2 hj2
          · exact xor_bit hb e0.1
        simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
      · intro b hb e0 j hj1 hj2
        rcases hj1 with rfl | rfl
        · exact he b hb e0 hj2
        · have := ind_ne.1 hc; omega
      · have hj : ¬q' + 1024 < hb := by have := ind_ne.1 hc; omega
        simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    obtain ⟨⟨-, z2⟩, -, z4⟩ := hws 0 (by omega)
    refine Lw.ws4 h hρ (n := B + 42) (g := 0) (by omega) a3 z4 z2 rmine ?_
    rw [hv, c_geu h hρ (by omega) (by omega)]
    refine Lw.br' (fun hc => ?_) fun hc => (go21 (fun _ _ _ hj => by have := ind_ne.1 hc; omega) ?_).mono (show B + 2 ≤ _ by omega)
    · have hj : q' < hb := by have := ind_eq.1 hc; omega
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := hws _ hj
      refine Lw.ws8 h hρ (n := B + 41) (g := q') (by omega) a1 i3 i4 i1 i2 rmine fun a e1 e2 => ?_
      rw [e1, e2]
      refine (go21 (n := B) (fun b hb e0 _ => xor_bit hb e0) ?_).mono (by omega)
      simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    · have hj : ¬q' < hb := by have := ind_ne.1 hc; omega
      simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
  · rw [hP.1]; intro e he; rw [hlg he]; exact ⟨wd_nodup, fun l hl => ⟨_, by omega, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      rw [hlg hx, hlg hy]; exact .inr ⟨rfl, rfl⟩
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · by_cases htot : 2048 < ab + hb
    swap
    · exact .inl ⟨fun q hq => by have := (hP q hq).2; rwa [ite_eq_right htot] at this, won (by omega) M' hM'⟩
    right
    have : ∀ q, ∃ e, q < 1024 → Differ hb V q e ∧ Ts' q = t2940 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e := fun q => by
      by_cases hq : q < 1024
      · have := (hP q hq).2; rw [ite_eq_left htot] at this
        obtain ⟨e, he⟩ := this; exact ⟨e, fun _ => he⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose e he using this
    refine ⟨⟨9705, fun q hq => ?_⟩, fun Ts'' hT'' => next htot M' Ts'' e hM' (fun j hj => hput 0 (by omega) (wd (blk h hρ 0) 148096) 0 (by rw [(hP 0 (by omega)).1]; simp only [lg]; rw [ite_eq_left htot]; exact .head _) j _ (by simp [wd, hj])) (fun q hq => (he q hq).1) fun q hq => ?_⟩
    · rw [(he q hq).2]; exact ⟨_, rfl⟩
    · rw [hT'' q hq, (he q hq).2]

/-- **All of block 0's phases**: at the end each of its threads is done, and the row is won. -/
theorem rank {F B b n ab hb : Nat} {Ts : Nat → Tree} {f I V : Nat → Nat} (hF : 6 ≤ F) (hhb : hb ≤ 2048) (hab : ab ≤ 2047) (htot : 2048 ≤ ab + hb) (hlen : 2048 ≤ len k ρ) (hM : Mid k d ρ (blk h hρ 0) M) (hA : HoldsV M (blk h hρ 0) nmA 0 ab) (hE : HoldsV M (blk h hρ 0) nmE 0 hb)
    (hld : Lead k d ρ ab f M) (hts : Ties k d ρ ab hb f I V) (hws : ∀ g < hb, M.Has (wsw k ρ g 0) (I g) ∧ M.Has (wsw k ρ g 1) (V g)) (hout : ∀ g < hb, ab + g < 2048 → M.Has (outw k ρ (ab + g)) (I g))
    (hT : ∀ q < 1024, Ts q = ((T2888 (t := th h (blk h hρ 0) q) F).next []).next []) : Solo h hρ (B + 46) (n + 32) b M Ts := by
  have hsm {g : Nat} (hg : g < hb) : I g < 2 ^ 32 ∧ V g < 2 ^ 32 := by
    have := hts.lt g hg; have := (len_le h hρ).2.1; have := sco_lt k d ρ (I g); have := hts.val g hg; omega
  refine many0 h hρ (n := n + 31) hhb hab hM hA hE (fun g hg => ⟨hsm hg, hws g hg⟩) hT (fun h2 M' hK => ?_) fun htot M1 T1 e1 hM1 hz1 hD1 hT1 => ?_
  · -- all ties have found room
    have := (hld.extend (M' := M) (P := fun j => j) (m := hb) hts (fun _ _ _ _ => rfl) (fun _ hj => hj) (fun _ _ _ _ e => e) (fun j hj => hout j hj (by omega)) fun j _ j' hj' hn => (hn j' hj' rfl).elim)
    rw [show ab + hb = 2048 by omega] at this
    exact (this.won hlen).mono fun i hi l hl b hb => (hK.out l (outw_mine h hρ hi l hl)).trans hb
  refine many1 h hρ (n := n + 30) hM1 hz1 hT1 fun M2 T2 X hM2 hz2 hX hXe hT2 => ?_
  obtain ⟨hPl, hK⟩ := hts.cand hhb
  refine many2 h hρ hF (fun f l => ⟨fun j _ => ?_, fun j _ => ?_, ?_, ?_, ?_⟩) hld hPl hK hM2 hz2 hX (fun b hb32 h0 i j hi hj => ?_) hT2
  · simp only [cand0]; split <;> omega
  · simp only [cand0]; split
    · exact (hsm ‹_›).1
    · decide
  · change ab + sb 2048 ab = 2048; rw [sb_eq (by omega) (by decide)]; omega
  · change 0 < sb 2048 ab; rw [sb_eq (by omega) (by decide)]; omega
  · rw [cand0_all hhb]; change sb 2048 ab ≤ _; rw [sb_eq (by omega) (by decide)]; omega
  · have key {i : Nat} (hi : i < 2048 ∧ (cand0 hb I V).ac i = 1) : ((cand0 hb I V).ke i).testBit b = (tk (V 0)).testBit b := by
      have hi' : i < hb := by obtain ⟨_, h⟩ := hi; simp only [cand0] at h; split at h <;> omega
      simp only [cand0]; rw [ite_eq_left hi']
      exact hD1 (i % 1024) (by omega) b hb32 (hXe _ (by omega) b hb32 (h0 _ (by omega))) i (by omega) hi'
    rw [key hi, key hj]

omit h hρ in
set_option maxRecDepth 100000 in
theorem still5 {t : Thread k} {e : Env Reg Loc} (F : Nat) : Still e (((T2888 (k := k) (t := t) F).next []).next []) := by
  rw [T2888_next]
  exact .br' (.act' rfl fun _ => .act' rfl fun _ => .br' (.act' rfl fun _ => .br' (.act' rfl fun _ => sl2921 _ _ _ _ _ _ _ _) (sl2921 _ _ _ _ _ _ _ _)) .done') .done'
end
end Far

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit h hρ in
theorem te4_full {ρ L b0 : Nat} (htot : tot k d ρ L b0 ≤ 2048) : pre (te4 k d ρ L b0) 8 = tot k d ρ L b0 := by
  unfold pre tot
  refine congrArg List.sum (List.map_congr_left fun R hR => Nat.min_eq_left (le_trans ?_ htot))
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨R, hR, rfl⟩)

set_option maxRecDepth 100000 in
/-- **The fifth step.** Block 0 finds the ties' last places by their bits; the others are done. -/
theorem step5 {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 6 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL3 : L = len k ρ) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : tot k d ρ L b0 ≤ 2048) (hM : Tm k d h hρ L b0 M)
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2888 (t := tb h hρ r q) F).next []).next []) : Row h hρ (N + 32) (B + 46) false (n + 1) M Ts := by
  classical
  have hTE := te4_full (k := k) (d := d) (ρ := ρ) htot
  have hTA := na4_sum (k := k) (d := d) (ρ := ρ) hL2.1 hb0 hbin
  have hall : 2048 ≤ pre (na4 k d ρ L b0) 8 + pre (te4 k d ρ L b0) 8 := by
    have := hbin.2; have := na4_full (k := k) (d := d) (ρ := ρ) hL2.1 hb0; have := cs3_succ (k := k) (d := d) (ρ := ρ) (L := L) (n := b0); omega
  have idle {r q : Nat} (hr : r < 8) (h0 : r ≠ 0) (hq : q < 1024) : Ts r q = .done := by
    rw [hT r hr q hq, Far.T2888_next]
    refine br_pos ?_ _ _
    rw [v31, show v0 k (tb h hρ r q) = r from blk_rk h hρ hr, a_ne, ind_ne]; omega
  have hmid : Far.Mid k d ρ (blk h hρ 0) M := ⟨hM.given, fun l hl => hl.elim (fun h1 => hM.plain 0 (by omega) l h1.1 h1.2) (hM.mine l)⟩
  obtain ⟨f, I, V, hld, hts, hws, hout⟩ := hM.lead
  have hO {l : Loc} (hl : Far.Own0 k ρ (blk h hρ 0) l) : Own0 k ρ (blk h hρ 0) l := Far.own0 h hl
  refine ⟨fun r l => r = 0 ∧ ¬Given k l, fun r l => r = 0 ∧ Far.Own0 k ρ (blk h hρ 0) l, fun _ _ => Gb, fun _ _ => [], false, fun r M' Ts => (∀ t < 1024, Ts t = .done) ∧ (r = 0 → Won k d ρ M'), ?_⟩
  constructor
  · refine ⟨_, fun r hr q hq => ?_, .inl fun _ _ _ h => h⟩
    by_cases h0 : r = 0
    · subst h0
      rw [hT 0 hr q hq]
      have hw := ((wh2888 (t := tb h hρ 0 q) h F).2.2 [] rfl).2.2 [] rfl
      exact Far.still5 F _ _ _ (hw.mono fun l hl => ⟨rfl, hl.2.1⟩)
    · rw [idle hr h0 hq]; trivial
  · right
    intro r hr l hl
    obtain ⟨rfl, hl⟩ := hl
    exact (rd0_own h (hO hl)).2.2.resolve_left (by simp)
  · intro r hr
    by_cases h0 : r = 0
    · subst h0
      rw [show (fun l => 0 = 0 ∧ Far.Own0 k ρ (blk h hρ 0) l) = Far.Own0 k ρ (blk h hρ 0) from funext fun l => by simp]
      simp only [forall_const]
      exact Far.rank h hρ hF (by omega) hTA hall (by omega) hmid (hM.ta 0 hr) (hM.tq 0 hr) hld hts (fun g hg => hws g (by omega)) hout (hT 0 hr)
    · have hd : ∀ t < 1024, Ts r t = .done := fun q hq => idle hr h0 hq
      exact .inl ⟨.inl hd, hd, fun h' => (h0 h').elim⟩
  · rintro r hr r' hr' hne l ⟨h1, -⟩ ⟨h2, -⟩; omega
  · intro Ms Ts' hF
    exact .inl ⟨rfl, fun r hr => (hF r hr).1, _, joined_ok _ Ms _, ((hF 0 (by omega)).2 rfl).mono fun i hi l hl b hb => joined_eq (fun r _ r' _ hne l ⟨h1, _⟩ ⟨h2, _⟩ => hne (h2.trans h1.symm)) (r := 0) (by omega) ⟨rfl, .inr (outw_mine h hρ hi l hl)⟩ hb⟩
end
end Lachesis.TopK
#print axioms Lachesis.TopK.step5
