import Kernels.MegaMoe.ProdA
import Kernels.MegaMoe.ProdT
import Kernels.MegaMoe.ProdU

/-! # What a product reads, place by place -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {t : Thread k}

/-- The pair's blocks, in their order, as the operations that span both name them. -/
theorem sides_at (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) : ∃ c : Nat → Lachesis.Side Loc, ss = [c 0, c 1] ∧ ∀ j < 2, (∀ q, 1024 ≤ q → q < 1024 + smBytes → (c j).sh ((env k d t).window + q) = some ((.cluster : Win), adr (ld t.1 + j) (q - 1024))) ∧ ∀ x y, (c j).tm (.cell t.1 x y) = some (.cell (ld t.1 + j) x y) := by
  obtain ⟨c0, c1, e, h0, h1⟩ := side_two h hs
  rw [h.sides_eq t] at hs
  refine ⟨fun j => if j = 0 then c0 else c1, by rw [e]; rfl, fun j hj => ⟨fun q h1 h2 => ?_, ?_⟩⟩
  · rw [e] at hs
    have e := List.cons.inj (Option.some.inj hs)
    have e' := (List.cons.inj e.2).1
    have := side_sh h t ⟨h1, h2⟩ hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change c0.sh _ = _; rw [← e.1]; exact this
    · change c1.sh _ = _; rw [← e']; exact this
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1

/-- **The rows that a descriptor names**, byte by byte. -/
theorem row_fp (h : Setup k d C) {c : Lachesis.Side Loc} {b : Nat} (hb : ld b = ld t.1) (hc : ∀ q, 1024 ≤ q → q < 1024 + smBytes → c.sh ((env k d t).window + q) = some ((.cluster : Win), adr b (q - 1024))) {lo m m' j e K : Nat} {P : Nat → Bool} (he : e = 1) (hK : K = 32) (hP : ∀ q < 32, P q = true)
    (hj : j < 4) (hm : m ≤ m') (hlo : lo + 128 * m' ≤ smBytes) (ht : rowIs lo m' = true) {ls : List Loc}
    (hl : ((Desc.of (rowV lo j)).bind fun dc => ((List.range m).flatMap fun r => ((List.range K).filter P).flatMap fun q => (List.range e).map fun j => (env k d t).window + dc.address false e r q + j).mapM fun a => do let (w, a) ← c.sh a; (env k d t).locate w 1 a) = some ls) :
    ∀ r < m, ∀ q < 32, ls[32 * r + q]? = some (sm b (lo + swung r (32 * j + q))) := by
  subst he hK
  intro r hr q hq
  obtain ⟨dc, hdc, ht⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 ht j (List.mem_range.2 hj))
  rw [hdc, Option.bind_some] at hl
  have hf : (List.range 32).filter P = List.range 32 := List.filter_eq_self.2 fun q hq => hP q (List.mem_range.1 hq)
  rw [hf] at hl
  have ha := List.all_eq_true.1 (List.all_eq_true.1 ht r (List.mem_range.2 (by omega))) q (List.mem_range.2 hq)
  rw [Nat.beq_eq] at ha
  have hget := (Front.mapM_getElem? hl).2 (32 * r + q)
  have hfl : ∀ r : Nat, ((List.range 32).flatMap fun q => (List.range 1).map fun j => (env k d t).window + dc.address false 1 r q + j) = (List.range 32).map fun q => (env k d t).window + dc.address false 1 r q := fun r => by
    generalize (env k d t).window = w
    simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.add_zero]
    exact List.map_eq_flatMap.symm
  simp only [hfl] at hget
  rw [flat_at (n := 32) (fun _ => by simp) hr hq, List.getElem?_map, List.getElem?_range hq, Option.map_some, Option.bind_some, ha] at hget
  have htu : swung r (32 * j + q) < 128 * m' := by
    have hx : (32 * j + q) ^^^ (16 * (r % 8)) < 2 ^ 7 := Nat.xor_lt_two_pow (by omega) (by omega)
    unfold swung; omega
  have hlt : lo + swung r (32 * j + q) < smBytes := by omega
  generalize lo + swung r (32 * j + q) = x at hget hlt ⊢
  rw [← hget, hc _ (Nat.le_add_right ..) (by omega), Nat.add_sub_cancel_left, Option.bind_eq_bind, Option.bind_some]
  exact h.both t hb (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem tm_list (h : Setup k d C) {f : Loc → Option Loc} {b : Nat} (hf : ∀ x y, f (.cell t.1 x y) = some (.cell b x y)) {as : List Nat} (ha : ∀ a ∈ as, a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 < 512) {cs : List Loc} (hm : (as.mapM ((env k d t).locate (.sp .tmem) 1)).bind (fun x => x.mapM f) = some cs) :
    cs = as.map fun a => .cell b (a / 2 ^ 16) (a % 2 ^ 16) := by
  have e1 : as.mapM ((env k d t).locate (.sp .tmem) 1) = some (as.map fun a => .cell t.1 (a / 2 ^ 16) (a % 2 ^ 16)) := mapM_all fun a h1 => h.cellAt t (ha a h1).1 (ha a h1).2
  rw [e1, Option.bind_some, List.mapM_map, mapM_all (g := fun a => .cell b (a / 2 ^ 16) (a % 2 ^ 16)) fun a _ => hf _ _] at hm
  exact (Option.some.inj hm).symm

/-- The sum's cells, row by row. -/
theorem sum_cells (h : Setup k d C) {f : Loc → Option Loc} {b : Nat} (hf : ∀ x y, f (.cell t.1 x y) = some (.cell b x y)) {va vx vb n ia ib j : Nat} {acc : Bool} (hva : va ≤ 240) (hn : n ≤ 240) {ds : List Loc} (hd : (env k d t).mmaCells (mmaX va vx vb n 1 ia ib acc) f 2 j = some ds) :
    ds = ((mmaX va vx vb n 1 ia ib acc).cells 2 j).map fun x => .cell b x.1 (va + x.2) := by
  unfold Env.mmaCells at hd
  rw [mapM_all (g := fun x : Nat × Nat => Loc.cell b x.1 (va + x.2)) fun x hx => ?_] at hd
  · exact (Option.some.inj hd).symm
  · obtain ⟨h1, h2⟩ : x.1 < 128 ∧ x.2 < n := by
      rw [mul_cells] at hx
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨r, hr, m, hm, rfl⟩ := hx; exact ⟨hr, hm⟩
    obtain ⟨r, m⟩ := x
    have e2 : tmemAt (mmaX va vx vb n 1 ia ib acc).d ((mmaX va vx vb n 1 ia ib acc).dAt r m 2).1 ((mmaX va vx vb n 1 ia ib acc).dAt r m 2).2 = tmemAt va r m := rfl
    have e : tmemAt va r m = 2 ^ 16 * r + (va + m) := by unfold tmemAt; simp only at h1 h2; omega
    have e3 : (2 ^ 16 * r + (va + m)) / 2 ^ 16 = r := by simp only at h2; omega
    have e4 : (2 ^ 16 * r + (va + m)) % 2 ^ 16 = va + m := by simp only at h2; omega
    simp only [e2, Option.bind_eq_bind]
    rw [e, h.cellAt t (by rw [e3]; exact h1) (by rw [e4]; simp only at h2; omega), e3, e4, Option.bind_some, hf]
theorem map_at {α β : Type} {l : List α} {q : Nat} {x : α} {y : β} {f : α → β} (h : l[q]? = some x) (hy : f x = y) : (l.map f)[q]? = some y := by rw [List.getElem?_map, h, Option.map_some, hy]

/-- The reads of a product's unit in block `c1` of the pair, whose first block is `c0`, whose operands are quarter `j` of stage `s`: rows of the matrix, rows of the tokens in both blocks, what it adds to, and the scales of both. -/
def Reads (c0 c1 s j va m : Nat) (acc : Bool) (rs : List (List Loc × AsyncOperand)) : Prop :=
  (∃ A : List Loc, rs[0]? = some (A, AsyncOperand.src) ∧ ∀ R < 128, ∀ q < 32, A[32 * R + q]? = some (sm c1 (114688 + 16384 * s + swung R (32 * j + q)))) ∧
  (∀ h < 2, ∃ B : List Loc, rs[1 + h]? = some (B, AsyncOperand.src) ∧ ∀ M < m, ∀ q < 32, B[32 * M + q]? = some (sm (c0 + h) (37888 + 15360 * s + swung M (32 * j + q)))) ∧
  (acc = true → ∃ D : List Loc, rs[3]? = some (D, AsyncOperand.acc) ∧ (∀ R < 128, ∀ M < 2 * m, D[2 * m * R + M]? = some (.cell c1 R (va + M))) ∧ ∀ l ∈ D, ∃ x < 128, ∃ y < 2 * m, l = .cell c1 x (va + y)) ∧
  (∃ A : List Loc, rs[3 + acc.toNat]? = some (A, AsyncOperand.tmem) ∧ (∀ R < 128, A[R]? = some (.cell c1 R (488 + R / 32))) ∧ ∀ l ∈ A, ∃ a ∈ scA ++ scB (2 * m), l = .cell c1 (a / 2 ^ 16) (a % 2 ^ 16)) ∧
  ∃ B : List Loc, rs[4 + acc.toNat]? = some (B, AsyncOperand.tmem) ∧ (∀ p < 4, ∀ M < 2 * m, B[p * (2 * m) + M]? = some (.cell c1 (32 * p + M % 32) (480 + M / 32))) ∧ ∀ l ∈ B, ∃ a ∈ scA ++ scB (2 * m), l = .cell c1 (a / 2 ^ 16) (a % 2 ^ 16)

theorem mul_reads (h : Setup k d C) {c : Nat → Lachesis.Side Loc} (hc : ∀ j < 2, (∀ q, 1024 ≤ q → q < 1024 + smBytes → (c j).sh ((env k d t).window + q) = some ((.cluster : Win), adr (ld t.1 + j) (q - 1024))) ∧ ∀ x y, (c j).tm (.cell t.1 x y) = some (.cell (ld t.1 + j) x y))
    {va m s j i : Nat} {acc : Bool} (hva : va ≤ 240) (hm0 : 0 < m) (hm : m ≤ 120) (hs : s < 5) (hj : j < 4) (hi : i < 2) {rs : List (List Loc × AsyncOperand)} (hr : (env k d t).mmaReads (mmaX va (rowV (114688 + 16384 * s) j) (rowV (37888 + 15360 * s) j) (2 * m) 1 j j acc) [c 0, c 1] i = some rs) :
    Reads (ld t.1) (ld t.1 + i) s j va m acc rs := by
  have hsm : smBytes = 205940 := rfl
  have hci : [c 0, c 1][i]? = some (c i) := by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  have hld : ∀ i < 2, ld (ld t.1 + i) = ld t.1 := fun i hi => by unfold ld; omega
  unfold Env.mmaReads at hr
  replace hr := bind_iff.1 hr; obtain ⟨c', hc', hr⟩ := hr
  obtain rfl := Option.some.inj (hci.symm.trans hc')
  replace hr := bind_iff.1 hr; obtain ⟨as, has, hr⟩ := hr
  replace hr := bind_iff.1 hr; obtain ⟨bs, hbs, hr⟩ := hr
  have hbytes : MmaKind.bytes .mxf8f6f4 = 1 := by decide
  have hK : MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32 := by decide
  have hP : ∀ q < 32, decide (q * MmaKind.bytes .mxf8f6f4 % 16 * MmaKind.bits .mxf8f6f4 < 16 * MmaKind.width .mxf8f6f4 0) = true := by decide +kernel
  obtain ⟨A, h1, rfl⟩ := Option.map_eq_some_iff.1 has
  have hA := row_fp h (hld i hi) (hc i hi).1 hbytes hK hP hj (m := 256 / 2) (m' := 128) (by decide) (by omega) (List.all_eq_true.1 rows_a s (List.mem_range.2 hs)) h1
  have hB : ∀ h < 2, ∃ B, bs[h]? = some (B, AsyncOperand.src) ∧ ∀ M < m, ∀ q < 32, B[32 * M + q]? = some (sm (ld t.1 + h) (37888 + 15360 * s + swung M (32 * j + q))) := fun h' hh => by
    have h2 := (Front.mapM_getElem? hbs).2 h'
    have e : [c 0, c 1][h']? = some (c h') := by rcases (show h' = 0 ∨ h' = 1 by omega) with rfl | rfl <;> rfl
    rw [e, Option.bind_some] at h2
    obtain ⟨p, hp⟩ : ∃ p, bs[h']? = some p := by
      have := (Front.mapM_getElem? hbs).1
      exact ⟨_, List.getElem?_eq_getElem (by rw [this]; exact hh)⟩
    rw [hp] at h2
    obtain ⟨B, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    refine ⟨B, hp, fun M hM q hq => ?_⟩
    exact row_fp h (hld h' hh) (hc h' hh).1 hbytes hK hP hj (m := 2 * m / 2) (m' := 120) (by omega) (by omega) (List.all_eq_true.1 rows_b s (List.mem_range.2 hs)) h3 M (by omega) q hq
  obtain ⟨B0, b0, hB0⟩ := hB 0 (by decide)
  obtain ⟨B1, b1, hB1⟩ := hB 1 (by decide)
  have hbl : bs = [(B0, .src), (B1, .src)] := by
    have := (Front.mapM_getElem? hbs).1
    match bs, this, b0, b1 with
    | [x, y], _, b0, b1 => simp at b0 b1; rw [b0, b1]
  subst hbl
  have tail : ∀ {cs : List (List Loc × AsyncOperand)}, (do
      let A' ← (scA.mapM ((env k d t).locate (.sp .tmem) 1)).bind (fun x => x.mapM (c i).tm)
      let B' ← ((scB (2 * m)).mapM ((env k d t).locate (.sp .tmem) 1)).bind (fun x => x.mapM (c i).tm)
      pure ((A, AsyncOperand.src) :: [(B0, AsyncOperand.src), (B1, AsyncOperand.src)] ++ cs ++ [(A', AsyncOperand.tmem), (B', AsyncOperand.tmem)]) : Option (List (List Loc × AsyncOperand))) = some rs →
      (if acc then ∃ D, cs = [(D, AsyncOperand.acc)] ∧ (∀ R < 128, ∀ M < 2 * m, D[2 * m * R + M]? = some (.cell (ld t.1 + i) R (va + M))) ∧ ∀ l ∈ D, ∃ x < 128, ∃ y < 2 * m, l = .cell (ld t.1 + i) x (va + y) else cs = []) → Reads (ld t.1) (ld t.1 + i) s j va m acc rs := fun {cs} h9 hcs => by
    replace h9 := bind_iff.1 h9; obtain ⟨A', hA', h9⟩ := h9
    replace h9 := bind_iff.1 h9; obtain ⟨B', hB', h9⟩ := h9
    have h9 := (Option.some.inj h9).symm
    have eA := tm_list h (hc i hi).2 (fun a ha => by have := scA_at a ha; omega) hA'
    have eB := tm_list h (hc i hi).2 (fun a ha => by have := scB_at a (scB_sub (by omega) a ha); omega) hB'
    have fA : ∀ R < 128, A'[R]? = some (.cell (ld t.1 + i) R (488 + R / 32)) := fun R hR => by
      have h3 := congrArg (·[R]?) scA_list
      simp only [List.getElem?_map, List.getElem?_range hR, Option.map_some, Option.map_map] at h3
      obtain ⟨a, h4, h5⟩ := Option.map_eq_some_iff.1 h3
      simp only [Prod.mk.injEq] at h5
      rw [eA, List.getElem?_map, h4, Option.map_some, h5.1, h5.2]
    have fB : ∀ p < 4, ∀ M < 2 * m, B'[p * (2 * m) + M]? = some (.cell (ld t.1 + i) (32 * p + M % 32) (480 + M / 32)) := fun p hp M hM => by
      obtain ⟨h4, h5⟩ := scB_cell p hp M (by omega)
      rw [eB, List.getElem?_map, scB, Nat.mul_comm p, flat_at (n := 2 * m) (fun _ => by simp) hp hM, List.getElem?_map, List.getElem?_range hM, Option.map_some, Option.map_some, h4, h5]
    have lA : ∀ l ∈ A', ∃ a ∈ scA ++ scB (2 * m), l = .cell (ld t.1 + i) (a / 2 ^ 16) (a % 2 ^ 16) := fun l hl => by
      rw [eA] at hl; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl; exact ⟨a, List.mem_append_left _ ha, rfl⟩
    have lB : ∀ l ∈ B', ∃ a ∈ scA ++ scB (2 * m), l = .cell (ld t.1 + i) (a / 2 ^ 16) (a % 2 ^ 16) := fun l hl => by
      rw [eB] at hl; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl; exact ⟨a, List.mem_append_right _ ha, rfl⟩
    have a0 : ∃ A, rs[0]? = some (A, .src) ∧ ∀ R < 128, ∀ q < 32, A[32 * R + q]? = some (sm (ld t.1 + i) (114688 + 16384 * s + swung R (32 * j + q))) := ⟨A, by rw [h9]; rfl, hA⟩
    have a1 : ∀ h < 2, ∃ B, rs[1 + h]? = some (B, .src) ∧ ∀ M < m, ∀ q < 32, B[32 * M + q]? = some (sm (ld t.1 + h) (37888 + 15360 * s + swung M (32 * j + q))) := fun h hh => by
      rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
      · exact ⟨B0, by rw [h9]; rfl, hB0⟩
      · exact ⟨B1, by rw [h9]; rfl, hB1⟩
    cases acc with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hcs
      subst hcs
      exact ⟨a0, a1, by simp, ⟨A', by rw [h9]; rfl, fA, lA⟩, ⟨B', by rw [h9]; rfl, fB, lB⟩⟩
    | true =>
      simp only [ite_true] at hcs
      obtain ⟨D, rfl, hD⟩ := hcs
      exact ⟨a0, a1, fun _ => ⟨D, by rw [h9]; rfl, hD⟩, ⟨A', by rw [h9]; rfl, fA, lA⟩, ⟨B', by rw [h9]; rfl, fB, lB⟩⟩
  have hm2 : (mmaX va (rowV (114688 + 16384 * s) j) (rowV (37888 + 15360 * s) j) (2 * m) 1 j j acc).m / [c 0, c 1].length = 128 := by change 256 / 2 = 128; decide
  simp only [hm2] at hr
  clear hm2
  cases acc with
  | false => exact tail (cs := []) hr (by simp)
  | true =>
    replace hr : (((env k d t).mmaCells (mmaX va (rowV (114688 + 16384 * s) j) (rowV (37888 + 15360 * s) j) (2 * m) 1 j j true) (c i).tm 2 i).map fun ds => if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]) >>= _ = some rs := hr
    replace hr := bind_iff.1 hr; obtain ⟨cs, hcs, hr⟩ := hr
    refine tail (cs := cs) hr ?_
    obtain ⟨ds, h1, rfl⟩ := Option.map_eq_some_iff.1 hcs
    have hD : ∀ R < 128, ∀ M < 2 * m, ds[2 * m * R + M]? = some (.cell (ld t.1 + i) R (va + M)) := fun R hR M hM => by rw [sum_cells h (hc i hi).2 hva (by omega) h1]; exact map_at (mul_cell hR hM) rfl
    have hne : ds.isEmpty = false := by
      cases ds with
      | nil => have := hD 0 (by decide) 0 (by omega); simp at this
      | cons => rfl
    simp only [hne, Bool.false_eq_true, ite_false, ite_true]
    refine ⟨ds, rfl, hD, fun l hl => ?_⟩
    rw [sum_cells h (hc i hi).2 hva (by omega) h1, mul_cells] at hl
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    obtain ⟨_, ⟨r, hr, y, hy, rfl⟩, rfl⟩ := hl
    exact ⟨r, hr, y, hy, rfl⟩
end Lachesis.MegaMoe
