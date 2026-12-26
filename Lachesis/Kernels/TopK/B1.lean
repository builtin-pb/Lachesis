import Kernels.TopK.Frame

/-! # A row of at most 16,384 scores: the zeros and the loads -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem a_les {x y : Nat} : AluOp.apply (.setp .le 32 true) [x, y] = ind (toInt 32 x ≤ toInt 32 y) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem c_le {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : AluOp.apply (.setp .le 32 true) [x, y] = ind (x ≤ y) := by
  rw [a_les, toInt_small hx, toInt_small hy]; unfold ind; simp
theorem c_gt {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : AluOp.apply (.setp .gt 32 true) [x, y] = ind (y < x) := by
  rw [a_gts, toInt_small hx, toInt_small hy]; unfold ind; simp
theorem c_or1 {p q : Prop} [Decidable p] [Decidable q] : AluOp.apply (.or 1) [ind p, ind q] = ind (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq, AluOp.apply]
theorem c_and1 {p q : Prop} [Decidable p] [Decidable q] : AluOp.apply (.and 1) [ind p, ind q] = ind (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq, AluOp.apply]


section
variable (h : Setup k d) (t : Thread k)
include h
theorem Setup.row57 : sbase k (rw_ k t.1) + 2 * stride k ≤ 2 ^ 64 ∧ 16 ∣ sbase k (rw_ k t.1) := by
  have h1 := h.row33 t; have h2 := h.arr_lt .scores; obtain ⟨h3, -⟩ := h.host.arrays .scores
  obtain ⟨m, hm⟩ := h.host.stride_.1
  replace h3 : 16 ∣ Arr.scores.addr k := h3
  simp only [Arr.size] at h2
  unfold sbase
  have : (rw_ k t.1 + 1) * (2 * stride k) ≤ rows k * (2 * stride k) := Nat.mul_le_mul_right _ h1.1
  refine ⟨by rw [Nat.succ_mul] at this; omega, ?_⟩
  rw [hm, show rw_ k t.1 * (2 * (8 * m)) = 16 * (rw_ k t.1 * m) by ring]
  exact Nat.dvd_add h3 (Nat.dvd_mul_right _ _)
theorem s54 : v54 k t = 4 * t.2.val := by
  have := h.tid t
  simp only [v54, v2, a_shl]; norm_num; omega
theorem s43 (hs : 0 < stride k) : v43 k t = sbase k (rw_ k t.1) ∧ v43 k t = sbase k (rw_ k t.1) := by
  have h1 := h.row33 t; have h2 := h.arr_lt .scores
  have h3 := h.row57 t
  have h4 := h.host.stride_.2
  simp only [v43, v9, v42, v9, v29, v28, v70006, v1, a_add64, a_shl64, a_cvt64, a_mul]
  change (Arr.scores.addr k + stride k * rw_ k t.1 % 2 ^ 32 % 2 ^ 32 * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = _ ∧ (Arr.scores.addr k + stride k * rw_ k t.1 % 2 ^ 32 % 2 ^ 32 * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = _
  unfold sbase at *
  have h5 : stride k * rw_ k t.1 ≤ 2 ^ 26 * 32 := Nat.mul_le_mul h4 (by omega)
  rw [show rw_ k t.1 * (2 * stride k) = 2 * (stride k * rw_ k t.1) by ring] at *
  generalize stride k * rw_ k t.1 = m at *
  omega
theorem s57 (hs : 0 < stride k) : v57 k t = (sbase k (rw_ k t.1) + 8 * t.2.val) % 2 ^ 64 := by
  have := h.tid t
  simp only [v57, v56, a_add64, a_mulWide, s54 h t, (s43 h t hs).1]
  omega
theorem s53 (hs : 0 < stride k) : v53 k t = 0 := by
  obtain ⟨m, hm⟩ := (h.row57 t).2
  simp only [v53, (s43 h t hs).2]
  simp only [AluOp.apply]
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem s76 : v76 k t = 4096 + 4 * t.2.val := by
  have := h.tid t
  simp only [v76, a_or, s54 h t]
  rw [Nat.or_comm, show 4096 = 2 ^ 12 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
theorem s116 : v116 k t = 12288 + 4 * t.2.val := by
  have := h.tid t
  simp only [v116, a_or, s76 h t]
  rw [Nat.or_comm, show 8192 = 2 ^ 13 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
theorem s60 (hs : 0 < stride k) : v60 k t = ind False := by simp only [v60, s53 h t hs]; rfl
theorem s80 (hs : 0 < stride k) : v80 k t = ind True := by simp only [v80, s53 h t hs]; rfl
theorem s61 : v61 k t = 4 * t.2.val + 3 := by have := h.tid t; simp only [v61, a_add, s54 h t]; omega
theorem s65 : v65 k t = 4 * t.2.val + 1 := by have := h.tid t; simp only [v65, a_add, s61 h t]; omega
theorem s69 : v69 k t = 4 * t.2.val + 2 := by have := h.tid t; simp only [v69, a_add, s61 h t]; omega
theorem s81 : v81 k t = 4 * t.2.val + 4099 := by have := h.tid t; simp only [v81, a_add, s76 h t]; omega
theorem s85 : v85 k t = 4 * t.2.val + 4097 := by have := h.tid t; simp only [v85, a_add, s76 h t]; omega
theorem s89 : v89 k t = 4 * t.2.val + 4098 := by have := h.tid t; simp only [v89, a_add, s76 h t]; omega
theorem s96 : v96 k t = 4 * t.2.val + 8192 := by have := h.tid t; simp only [v96, a_add, s76 h t]; omega
theorem s101 : v101 k t = 4 * t.2.val + 8195 := by have := h.tid t; simp only [v101, a_add, s76 h t]; omega
theorem s105 : v105 k t = 4 * t.2.val + 8193 := by have := h.tid t; simp only [v105, a_add, s76 h t]; omega
theorem s109 : v109 k t = 4 * t.2.val + 8194 := by have := h.tid t; simp only [v109, a_add, s76 h t]; omega
theorem s121 : v121 k t = 4 * t.2.val + 12291 := by have := h.tid t; simp only [v121, a_add, s76 h t]; omega
theorem s125 : v125 k t = 4 * t.2.val + 12289 := by have := h.tid t; simp only [v125, a_add, s76 h t]; omega
theorem s129 : v129 k t = 4 * t.2.val + 12290 := by have := h.tid t; simp only [v129, a_add, s76 h t]; omega

/-- A load of the row's scores: `m` words of `w` bytes, from score `i` on. -/
theorem score_elems {ρ i w m a : Nat} (hρ : ρ < rows k) (hwm : w * m = 2 ∨ w * m = 8) (hi : 2 * i + w * m ≤ 2 * len k ρ) (hal : 2 * i % (w * m) = 0) (ha : a = sbase k ρ + 2 * i) :
    ∃ fps, (env k d t).elems (.sp .global) w m a = some fps ∧ fps.length = m ∧ (∀ fp ∈ fps, ∀ l ∈ fp, Given k l) ∧ ∃ vs : List Nat, fps.mapM ((mem0 k d).word []) = some vs ∧ vs.length = m := by
  subst ha
  obtain ⟨h1, h2, h3⟩ := len_le h hρ
  obtain ⟨A, hA, h4, h5, h6⟩ := h3
  obtain ⟨g0, g1⟩ := h.host.arrays .scores
  obtain ⟨n, hn⟩ := h.host.stride_.1
  replace g0 : 16 ∣ Arr.scores.addr k := g0
  have hdv : 16 ∣ sbase k ρ := by
    unfold sbase; rw [hn, show ρ * (2 * (8 * n)) = 16 * (ρ * n) by ring]; exact Nat.dvd_add g0 (Nat.dvd_mul_right _ _)
  have hb : k.Buffer (sbase k ρ) (2 * len k ρ) := ⟨A, hA, h4, h5⟩
  have he := h.elems_gl t (w := w) (m := m) (a := sbase k ρ + 2 * i) hb (by omega) (by omega) (by rcases hwm with e | e <;> rw [e] at hal ⊢ <;> omega) (by omega)
  have hg : ∀ fp ∈ (List.range m).map fun i' => (List.range w).map fun j => gb k (sbase k ρ + 2 * i + i' * w + j), ∀ l ∈ fp, Given k l := by
    intro fp hf l hl
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have hj := List.mem_range.1 hj; have hi' := List.mem_range.1 hi'
    have : (i' + 1) * w ≤ m * w := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul, Nat.mul_comm m] at this
    exact ⟨_, .inr ⟨ρ, hρ, by unfold sbase; omega, by unfold sbase at *; omega⟩, rfl⟩
  refine ⟨_, he, by simp, hg, ?_⟩
  have each : ∀ fp ∈ (List.range m).map fun i' => (List.range w).map fun j => gb k (sbase k ρ + 2 * i + i' * w + j), ∃ v, (mem0 k d).word [] fp = some v := by
    intro fp hf
    have : ∀ (L : List Loc), (∀ l ∈ L, Given k l) → ∃ bs, L.mapM (fun l => (mem0 k d l).get []) = some bs := by
      intro L
      induction L with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons l L ih =>
        intro hL
        obtain ⟨bs, hbs⟩ := ih fun l hl => hL l (.tail _ hl)
        obtain ⟨b, hb⟩ := mem0_known h (hL l (.head _))
        exact ⟨b :: bs, by rw [List.mapM_cons, hbs, hb]; rfl⟩
    obtain ⟨bs, hbs⟩ := this fp (hg fp hf)
    exact ⟨_, by unfold Mem.word; rw [hbs]; rfl⟩
  have hlen : ((List.range m).map fun i' => (List.range w).map fun j => gb k (sbase k ρ + 2 * i + i' * w + j)).length = m := by simp
  revert each hlen
  generalize (List.range m).map (fun i' => (List.range w).map fun j => gb k (sbase k ρ + 2 * i + i' * w + j)) = L
  intro each hlen
  rw [← hlen]
  clear he hg hlen
  induction L with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons l L ih =>
    obtain ⟨vs, hvs, hl⟩ := ih fun l hl => each l (.tail _ hl)
    obtain ⟨v, hv⟩ := each l (.head _)
    exact ⟨v :: vs, by rw [List.mapM_cons, hvs, hv]; rfl, by simp [hl]⟩

omit h in
theorem Lw.br' {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {q : Nat} {Q : List Eff → Tree → Prop} {n w : Nat} {es : List Eff} {T0 T1 : Tree} (h0 : w = 0 → Lw e M rd q Q n es T0) (h1 : w ≠ 0 → Lw e M rd q Q n es T1) : Lw e M rd q Q n es (br w T0 T1) := by
  unfold br; split
  · exact h0 ‹_›
  · exact h1 ‹_›
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff}
include h hρ

/-- The length of a row that one block works on. -/
theorem long_len (hlo : ¬(16384 : Int) < toInt 32 (length k ρ)) (hhi : (2048 : Int) < toInt 32 (length k ρ)) :
    2048 < length k ρ ∧ length k ρ ≤ 16384 ∧ len k ρ = length k ρ ∧ 0 < stride k := by
  have h1 := (mem0_length h hρ).2
  have h2 : length k ρ < 2 ^ 31 := by
    by_contra hn
    rw [toInt] at hhi
    rw [Nat.mod_eq_of_lt h1] at hhi
    split at hhi <;> omega
  rw [toInt_small h2] at hlo hhi
  have h3 : len k ρ = length k ρ := by unfold len; rw [ite_eq_left h2]
  have h4 := (len_le h hρ).1
  omega
theorem hby_at (hM : ∀ l, Given k l → M l = mem0 k d l) {j : Nat} (hj : j < 2 * len k ρ) {ps : List Fp} : Given k (gb k (sbase k ρ + j)) ∧ (M (gb k (sbase k ρ + j))).get ps = some (hby k d (sbase k ρ + j)) := by
  have hg : Given k (gb k (sbase k ρ + j)) := ⟨_, .inr ⟨ρ, hρ, by unfold sbase; omega, by unfold sbase; omega⟩, rfl⟩
  refine ⟨hg, ?_⟩
  obtain ⟨b, hb⟩ := mem0_known h hg
  have hb2 : b < 256 := by
    rcases mem0_flat h (gb k (sbase k ρ + j)) with h1 | ⟨_, h1 | ⟨b', h2, h3, _⟩⟩
    · rw [h1] at hb; cases hb
    · rw [h1] at hb; cases hb
    · rw [h3] at hb; cases hb; exact h2
  rw [hM _ hg, hb]; unfold hby; rw [hb]; simp [Cell.get, Nat.mod_eq_of_lt hb2]

/-- One score is loaded. -/
theorem Lw.sco1 {c : Fin k.nctas} (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l ∧ ∀ x ∈ es, l ∉ x.locs) {i a : Nat} {K : List Nat → Tree} (hi : i < len k ρ) (ha : a = sbase k ρ + 2 * i)
    (hK : Lw (fun q => env k d (th h c q)) M rd q Q n es (K [sco k d ρ i])) : Lw (fun q => env k d (th h c q)) M rd q Q (n + 1) es (.act (.ld (.sp .global) 2 1 a) K) := by
  obtain ⟨fps, h1, -, h3, -⟩ := score_elems h (th h c q) hρ (w := 2) (m := 1) (i := i) (.inl rfl) (by omega) (by omega) ha
  have hg := h.elems_gl (th h c q) (w := 2) (m := 1) (a := a) (p := sbase k ρ) (n := 2 * len k ρ) (by obtain ⟨_, _, A, hA, h4, h5, _⟩ := len_le h hρ; exact ⟨A, hA, h4, h5⟩) (by omega) (by omega) (by
    obtain ⟨m, hm⟩ := (h.row57 (th h (blk h hρ 0) 0)).2
    rw [show rw_ k (th h (blk h hρ 0) 0).1 = ρ from blk_row h hρ 0] at hm; omega) (by omega)
  refine .ld hg (vs := [sco k d ρ i]) ?_ (fun fp hf l hl => hrd l ?_) hK
  · have e0 := (hby_at h hρ hM (j := 2 * i) (by omega) (ps := polled es)).2; have e1 := (hby_at h hρ hM (j := 2 * i + 1) (by omega) (ps := polled es)).2
    simp only [← Nat.add_assoc] at e0 e1
    subst ha
    simp only [show List.range 1 = [0] from rfl, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Mem.word, Nat.zero_mul, Nat.add_zero, e0, e1]
    simp [sco]
  · rw [hg] at h1; cases h1; exact h3 fp hf l hl
/-- Four are. -/
theorem Lw.sco4 {c : Fin k.nctas} (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l ∧ ∀ x ∈ es, l ∉ x.locs) {i a : Nat} {K : List Nat → Tree} (hi : i + 3 < len k ρ) (hi4 : i % 4 = 0) (ha : a = sbase k ρ + 2 * i)
    (hK : Lw (fun q => env k d (th h c q)) M rd q Q n es (K [sco k d ρ i + 65536 * sco k d ρ (i + 1), sco k d ρ (i + 2) + 65536 * sco k d ρ (i + 3)])) : Lw (fun q => env k d (th h c q)) M rd q Q (n + 1) es (.act (.ld (.sp .global) 4 2 a) K) := by
  obtain ⟨fps, h1, -, h3, -⟩ := score_elems h (th h c q) hρ (w := 4) (m := 2) (i := i) (.inr rfl) (by omega) (by omega) ha
  have hg := h.elems_gl (th h c q) (w := 4) (m := 2) (a := a) (p := sbase k ρ) (n := 2 * len k ρ) (by obtain ⟨_, _, A, hA, h4, h5, _⟩ := len_le h hρ; exact ⟨A, hA, h4, h5⟩) (by omega) (by omega) (by
    obtain ⟨m, hm⟩ := (h.row57 (th h (blk h hρ 0) 0)).2
    rw [show rw_ k (th h (blk h hρ 0) 0).1 = ρ from blk_row h hρ 0] at hm; omega) (by omega)
  refine .ld hg (vs := [sco k d ρ i + 65536 * sco k d ρ (i + 1), sco k d ρ (i + 2) + 65536 * sco k d ρ (i + 3)]) ?_ (fun fp hf l hl => hrd l ?_) hK
  · have e (j : Nat) (hj : j < 8) := (hby_at h hρ hM (j := 2 * i + j) (by omega) (ps := polled es)).2
    have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega); have e4 := e 4 (by omega); have e5 := e 5 (by omega); have e6 := e 6 (by omega); have e7 := e 7 (by omega)
    subst ha
    simp only [← Nat.add_assoc, Nat.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7
    simp only [show List.range 2 = [0, 1] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Mem.word, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.foldr_cons, List.foldr_nil, Option.some.injEq, List.cons.injEq, and_true, sco, Nat.mul_add, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]
    constructor <;> omega
  · rw [hg] at h1; cases h1; exact h3 fp hf l hl
end

/-- Word `b` holds scores `i` and `i + 1`, as far as the row has them. -/
def Duo (k : KLaunch) (d : KDecoded) (ρ L i b : Nat) : Prop := ∃ v0 < 65536, ∃ v1 < 65536, b = v0 + 65536 * v1 ∧ (i < L → v0 = sco k d ρ i) ∧ (i + 1 < L → v1 = sco k d ρ (i + 1))

section
variable {ρ L i x y u v : Nat}
theorem Duo.none (h : L ≤ i) : Duo k d ρ L i 0 := ⟨0, by decide, 0, by decide, rfl, fun _ => by omega, fun _ => by omega⟩
theorem Duo.two (hx : x = i) (hy : y = i + 1) : Duo k d ρ L i (sco k d ρ x + 65536 * sco k d ρ y) := by
  subst hx hy; exact ⟨_, sco_lt .., _, sco_lt .., rfl, fun _ => rfl, fun _ => rfl⟩
/-- Two halves put together, each a score or, behind the row's end, a filler. -/
theorem Duo.pair (hu : i < L ∧ (∃ x, x = i ∧ u = sco k d ρ x) ∨ L ≤ i ∧ u = 65408) (hv : i + 1 < L ∧ (∃ y, y = i + 1 ∧ v = AluOp.apply (.shl 32) [sco k d ρ y, 16]) ∨ L ≤ i + 1 ∧ v = 4286578688) : Duo k d ρ L i (AluOp.apply (.or 32) [v, u]) := by
  have s0 := sco_lt k d ρ i; have s1 := sco_lt k d ρ (i + 1)
  have hu' : u < 65536 ∧ (i < L → u = sco k d ρ i) := by
    rcases hu with ⟨h1, _, rfl, rfl⟩ | ⟨h1, rfl⟩
    · exact ⟨s0, fun _ => rfl⟩
    · exact ⟨by decide, by omega⟩
  obtain ⟨w, hw, rfl, h'⟩ : ∃ w < 65536, v = 2 ^ 16 * w ∧ (i + 1 < L → w = sco k d ρ (i + 1)) := by
    rcases hv with ⟨h1, _, rfl, rfl⟩ | ⟨h1, rfl⟩
    · exact ⟨_, s1, by rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; omega, fun _ => rfl⟩
    · exact ⟨65408, by decide, rfl, by omega⟩
  exact ⟨u, hu'.1, w, hw, by rw [a_or, Nat.or_comm, or_high hu'.1]; omega, hu'.2, h'⟩
theorem cvt_sco : AluOp.apply (.cvt 32 16 false) [sco k d ρ i] = sco k d ρ i := by have := sco_lt k d ρ i; simp [AluOp.apply]; omega
end

theorem Lw.mono {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {q : Nat} {Q : List Eff → Tree → Prop} {n : Nat} {es : List Eff} {T : Tree} (h : Lw e M rd q Q n es T) : ∀ {m}, n ≤ m → Lw e M rd q Q m es T := by
  induction h with
  | stop h hr => exact fun _ => .stop h hr
  | tau h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .tau (ih (by omega))
  | ld h1 h2 h3 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .ld h1 h2 h3 (ih (by omega))
  | st h1 h2 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .st h1 h2 (ih (by omega))
  | atom h1 h2 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .atom h1 h2 fun x hx => ih x hx (by omega)
  | pick h1 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .pick h1 fun x hx => ih x hx (by omega)
  | mapa h1 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .mapa h1 (ih (by omega))
  | mbInit h1 h2 h3 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .mbInit h1 h2 h3 (ih (by omega))
  | expect h1 h2 h3 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .expect h1 h2 h3 fun x => ih x (by omega)
  | copy h1 h2 h3 h4 h5 h6 h7 h8 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .copy h1 h2 h3 h4 h5 h6 h7 h8 (ih (by omega))
  | poll h1 h2 h3 h ih => intro m hm; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact .poll h1 h2 h3 (ih (by omega))

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff}
include h hρ
variable (hq : q < 1024) (hL : 2048 < length k ρ ∧ length k ρ ≤ 16384 ∧ len k ρ = length k ρ ∧ 0 < stride k) (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l ∧ ∀ x ∈ es, l ∉ x.locs) {F N : Nat}
include hq hL hM hrd

omit hM hrd in
/-- Where such a load is. -/
theorem at57 {off : Int} (h0 : 0 ≤ off) (hi : 8 * q + off.toNat + 2 ≤ 2 * length k ρ) (h2 : off.toNat % 2 = 0) : dis 64 (v57 k (th h (blk h hρ 0) q)) off = sbase k ρ + 2 * (4 * q + off.toNat / 2) := by
  obtain ⟨h1, h2', h3, hs⟩ := hL
  have hb := (h.row57 (th h (blk h hρ 0) q)).1
  have hw : rw_ k (th h (blk h hρ 0) q).1 = ρ := blk_row h hρ 0
  rw [hw] at hb
  have hlen := (len_le h hρ).1
  rw [s57 h _ hs, hw, th_val h hq, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨o, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at *
  rw [disp (by omega)]; omega

/-- Four loaded scores, relative to the thread's first; or one. -/
theorem word57 {off : Int} {m : Nat} {K : List Nat → Tree} (hm : m = 2) (h0 : 0 ≤ off) (hi : 4 * q + off.toNat / 2 + 3 < length k ρ) (h2 : off.toNat % 8 = 0)
    (hK : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (K [sco k d ρ (4 * q + off.toNat / 2) + 65536 * sco k d ρ (4 * q + off.toNat / 2 + 1), sco k d ρ (4 * q + off.toNat / 2 + 2) + 65536 * sco k d ρ (4 * q + off.toNat / 2 + 3)])) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.ld (.sp .global) 4 m (dis 64 (v57 k (th h (blk h hρ 0) q)) off)) K) := by
  subst hm; exact Lw.sco4 h hρ hM hrd (by rw [hL.2.2.1]; exact hi) (by omega) (at57 h hρ hq hL h0 (by omega) (by omega)) hK
theorem half57 {off : Int} {m : Nat} {K : List Nat → Tree} (hm : m = 1) (h0 : 0 ≤ off) (hi : 4 * q + off.toNat / 2 < length k ρ) (h2 : off.toNat % 2 = 0)
    (hK : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (K [sco k d ρ (4 * q + off.toNat / 2)])) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.ld (.sp .global) 2 m (dis 64 (v57 k (th h (blk h hρ 0) q)) off)) K) := by
  subst hm; exact Lw.sco1 h hρ hM hrd (by rw [hL.2.2.1]; exact hi) (at57 h hρ hq hL h0 (by omega) h2) hK

/-- The branches and loads of one vector of four scores. -/
macro "loads" h:ident hr:ident hK:ident hL:ident : tactic => `(tactic| repeat' (first
  | with_reducible refine Lw.mono ($hK _ _ ?_ ?_) (by omega)
  | (with_reducible refine Lw.br' (fun hb => ?_) (fun hb => ?_) <;> simp (disch := omega) only [s54 $h, s60 $h _ ($hL).2.2.2, s61 $h, s65 $h, s69 $h, s76 $h, s80 $h _ ($hL).2.2.2, s81 $h, s85 $h, s89 $h, s96 $h, s101 $h, s105 $h, s109 $h, s116 $h, s121 $h, s125 $h, s129 $h, th_val $h ‹_›, c_le, c_gt, c_or1, c_and1, ind_eq, ind_ne, not_le, not_lt, false_or, true_and, ne_eq, not_not] at hb)
  | with_reducible refine word57 $h $hr ‹_› $hL ‹_› ‹_› rfl (by decide) (by simp only [Int.reduceToNat]; omega) (by decide) ?_
  | with_reducible refine half57 $h $hr ‹_› $hL ‹_› ‹_› rfl (by decide) (by simp only [Int.reduceToNat]; omega) (by decide) ?_
  | unfold T84 | unfold T89 | unfold T94 | unfold T114 | unfold T119 | unfold T124 | unfold T146 | unfold T151 | unfold T156 | unfold T178 | unfold T183 | unfold T188
  | (try simp only [Int.reduceToNat, List.getD_cons_zero, List.getD_cons_succ, cvt_sco]
     first
     | (exfalso; omega)
     | with_reducible exact .none (by omega)
     | with_reducible exact .two (by omega) (by omega)
     | with_reducible (refine .pair ?_ ?_ <;> first
         | (refine .inl ⟨by omega, ?_⟩; refine ⟨_, ?_, rfl⟩; omega)
         | (refine .inr ⟨by omega, ?_⟩; rfl)))))

set_option maxRecDepth 4000 in
theorem g62 (hK : ∀ a b, Duo k d ρ (length k ρ) (4 * q) b → Duo k d ρ (length k ρ) (4 * q + 2) a → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (T97 (t := th h (blk h hρ 0) q) F (length k ρ) N a b)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 4) es (T62 (t := th h (blk h hρ 0) q) F (length k ρ) N) := by
  unfold T62
  loads h hρ hK hL
set_option maxRecDepth 4000 in
theorem g97 {a1 a2 : Nat} (hK : ∀ a b, Duo k d ρ (length k ρ) (4 * q + 4096) b → Duo k d ρ (length k ρ) (4 * q + 4096 + 2) a → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (T129 (t := th h (blk h hρ 0) q) F (length k ρ) N a1 a2 a b)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 4) es (T97 (t := th h (blk h hρ 0) q) F (length k ρ) N a1 a2) := by
  unfold T97
  loads h hρ hK hL
set_option maxRecDepth 4000 in
theorem g129 {a1 a2 a3 a4 : Nat} (hK : ∀ a b, Duo k d ρ (length k ρ) (4 * q + 8192) b → Duo k d ρ (length k ρ) (4 * q + 8192 + 2) a → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (T161 (t := th h (blk h hρ 0) q) F (length k ρ) N a1 a2 a3 a4 a b)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 4) es (T129 (t := th h (blk h hρ 0) q) F (length k ρ) N a1 a2 a3 a4) := by
  unfold T129
  loads h hρ hK hL
set_option maxRecDepth 4000 in
theorem g161 {a1 a2 a3 a4 a5 a6 : Nat} (hK : ∀ a b, Duo k d ρ (length k ρ) (4 * q + 12288) b → Duo k d ρ (length k ρ) (4 * q + 12288 + 2) a → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (T193 (t := th h (blk h hρ 0) q) F (length k ρ) N a1 a2 a3 a4 a5 a6 a b)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 4) es (T161 (t := th h (blk h hρ 0) q) F (length k ρ) N a1 a2 a3 a4 a5 a6) := by
  unfold T161
  loads h hρ hK hL
/-- **A thread's loads**: from the last store of its zeros to the first barrier, with its scores in hand, two a word. -/
theorem loads_all (hK : ∀ a1 a2 a3 a4 a5 a6 a7 a8, (∀ i < 8, Duo k d ρ (length k ρ) (4 * q + 4096 * (i / 2) + 2 * (i % 2)) ([a2, a1, a4, a3, a6, a5, a8, a7].getD i 0)) → Q es (T193 (t := th h (blk h hρ 0) q) F (length k ρ) N a1 a2 a3 a4 a5 a6 a7 a8)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q 16 es (T62 (t := th h (blk h hρ 0) q) F (length k ρ) N) :=
  g62 h hρ hq hL hM hrd fun _ _ d0 d1 => g97 h hρ hq hL hM hrd fun _ _ d2 d3 => g129 h hρ hq hL hM hrd fun _ _ d4 d5 => g161 h hρ hq hL hM hrd (n := 0) fun _ _ d6 d7 => .stop (hK _ _ _ _ _ _ _ _ fun i hi => by
    interval_cases i <;> assumption) rfl
end
end Lachesis.TopK
