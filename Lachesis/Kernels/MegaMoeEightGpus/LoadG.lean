import Kernels.MegaMoeEightGpus.LoadF
import Kernels.MegaMoeEightGpus.UnitV
import Kernels.MegaMoeEightGpus.Smsp
import Kernels.MegaMoeEightGpus.Spec

/-! # What the matrix unit reads of the stages -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem adr_pair {t c' i o o' : Nat} (h : ld c' = ld t) (hi : i < 2) (ho : o < smBytes) (ho' : o' < smBytes) (e : adr (ld t + i) o = adr c' o') : c' = ld t + i ∧ o' = o := by
  have hsm : smBytes = 229764 := rfl
  rw [adr_def, adr_def] at e; unfold ld at *; omega

/-- The bytes of a matrix that a side reads are of one block, each in its row, and among 16 at a place that the elements' width lets through. -/
theorem side_rows (h : Setup k C) {t : Thread k} {cc : Lachesis.Side Loc} (hc : ∃ i < 2, ∀ q, 1024 ≤ q → q < 1024 + smBytes → cc.sh ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) {v m m' e K lo : Nat} {P : Nat → Bool} (he : e = 1) (hK : K = 32) (hb : lo + 128 * m' ≤ smBytes) (hlo : lo % 128 = 0)
    (hv : ∃ dc, Desc.of v = some dc ∧ ∀ r, ∀ q < 32, 1024 + lo + 128 * r ≤ dc.address false 1 r q ∧ dc.address false 1 r q < 1024 + lo + 128 * r + 128 ∧ dc.address false 1 r q % 16 = q % 16) (hm : m ≤ m') {ls : List Loc}
    (hl : ((Desc.of v).bind fun dc => ((List.range m).flatMap fun r => ((List.range K).filter P).flatMap fun q => (List.range e).map fun j => (env k t).window + dc.address false e r q + j).mapM fun a => do let (w, a) ← cc.sh a; (env k t).locate w 1 a) = some ls) :
    ∃ i < 2, ∀ l ∈ ls, ∃ o, l = sm k (ld t.1 + i) o ∧ lo ≤ o ∧ o < lo + 128 * m ∧ ∃ q < 32, P q = true ∧ o % 16 = q % 16 := by
  subst he hK
  obtain ⟨i, hi, hc⟩ := hc
  refine ⟨i, hi, fun l hll => ?_⟩
  obtain ⟨dc, hdc, hv⟩ := hv
  rw [hdc, Option.bind_some] at hl
  obtain ⟨x, hx, hx2⟩ := mapM_mem hl l hll
  obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 hx
  obtain ⟨q, h3, h4⟩ := List.mem_flatMap.1 h2
  obtain ⟨j, h5, rfl⟩ := List.mem_map.1 h4
  have h1 := List.mem_range.1 h1
  obtain ⟨h3, hP⟩ := List.mem_filter.1 h3
  have h3 := List.mem_range.1 h3
  obtain rfl : j = 0 := by have := List.mem_range.1 h5; omega
  have h6 := hv r q h3
  have hsm : smBytes = 229764 := rfl
  generalize dc.address false 1 r q = v at *
  rw [Nat.add_zero, hc v (by omega) (by omega)] at hx2
  obtain ⟨⟨w', a'⟩, h7, hx2⟩ := bind_iff.1 hx2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h7)
  obtain ⟨c', o', h10, -, h8, h9, rfl⟩ := h.both_inv t hx2
  obtain ⟨rfl, rfl⟩ := adr_pair h10 hi (by omega) h8 h9
  exact ⟨_, rfl, by omega, by omega, q, h3, hP, by omega⟩

/-- What a product reads of shared memory: rows of its weights, or of its tokens. -/
theorem mma_rows (h : Setup k C) {t : Thread k} {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {at' va qa qb n code ia ib j la lb : Nat} {acc : Bool} (hn : n / 2 ≤ 96) (ha : la + 16384 ≤ smBytes) (hb : lb + 12288 ≤ smBytes) (hx : rowsOk la = true) (hy : rowsOk lb = true) (hqa : qa < 4) (hqb : qb < 4)
    {rs : List (List Loc × AsyncOperand)} (hr : (env k t).mmaReads (mmaX at' va (rowV la qa) (rowV lb qb) n code ia ib acc) ss j = some rs) {p : List Loc × AsyncOperand} (hp : p ∈ rs) {c o : Nat} (hm : sm k c o ∈ p.1) :
    ld t.1 = ld c ∧ (∀ l ∈ p.1, ∃ o', l = sm k c o') ∧ (la ≤ o ∧ o < la + 16384 ∧ (at' = 5 → o % 16 < 8) ∨ lb ≤ o ∧ o < lb + 128 * (n / 2)) := by
  have hla : la % 128 = 0 := by unfold rowsOk at hx; rw [Bool.and_eq_true, Nat.beq_eq] at hx; exact hx.1
  have hlb : lb % 128 = 0 := by unfold rowsOk at hy; rw [Bool.and_eq_true, Nat.beq_eq] at hy; exact hy.1
  obtain ⟨hlen, hsd⟩ := side_of h hs
  have one : ∀ {ls : List Loc} {lo m : Nat}, ∀ {P : Nat → Bool}, (∃ i < 2, ∀ l ∈ ls, ∃ o, l = sm k (ld t.1 + i) o ∧ lo ≤ o ∧ o < lo + 128 * m ∧ ∃ q < 32, P q = true ∧ o % 16 = q % 16) → sm k c o ∈ ls → ld t.1 = ld c ∧ (∀ l ∈ ls, ∃ o', l = sm k c o') ∧ lo ≤ o ∧ o < lo + 128 * m ∧ ∃ q < 32, P q = true ∧ o % 16 = q % 16 := fun {ls lo m P} ⟨i, hi, h1⟩ h2 => by
    obtain ⟨o1, h3, h4⟩ := h1 _ h2
    obtain ⟨rfl, rfl⟩ := sm_inj h3
    exact ⟨by unfold ld; omega, fun l hl => let ⟨o2, h5, _⟩ := h1 l hl; ⟨o2, h5⟩, h4⟩
  unfold Env.mmaReads at hr
  obtain ⟨cc, hcc, hr⟩ := bind_iff.1 hr
  have hcm := List.mem_of_getElem? hcc
  obtain ⟨as, has, hr⟩ := bind_iff.1 hr
  obtain ⟨bs, hbs, hr⟩ := bind_iff.1 hr
  have tms : ∀ {ts : List Nat} {ls : List Loc}, ((ts.mapM ((env k t).locate (.sp .tmem) 1)).bind fun x => x.mapM cc.tm) = some ls → sm k c o ∈ ls → False := fun h1 h2 => by
    obtain ⟨xs, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨l0, h5, h6⟩ := mapM_mem h4 _ h2
    obtain ⟨_, -, h7⟩ := mapM_mem h3 _ h5
    exact side_ns h hs hcm h6 (tmem_ns h h7) _ _ rfl
  have mats : p ∈ as :: bs → ld t.1 = ld c ∧ (∀ l ∈ p.1, ∃ o', l = sm k c o') ∧ (la ≤ o ∧ o < la + 16384 ∧ (at' = 5 → o % 16 < 8) ∨ lb ≤ o ∧ o < lb + 128 * (n / 2)) := fun hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 has
      rw [hlen] at h1
      have := one (side_rows h (hsd cc hcm) (e := (mmaX at' va (rowV la qa) (rowV lb qb) n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) (m' := 128) (by omega) hla (row_at hx hqa) (m := 256 / 2) (by decide) h1) hm
      obtain ⟨r1, r2, r3, r4, q, r5, r6, r7⟩ := this
      refine ⟨r1, r2, .inl ⟨r3, r4, fun h5 => ?_⟩⟩
      subst h5
      have r6 := of_decide_eq_true r6
      change q * MmaKind.bytes .mxf8f6f4 % 16 * MmaKind.bits .mxf8f6f4 < 16 * MmaKind.width .mxf8f6f4 5 at r6
      rw [show MmaKind.bytes .mxf8f6f4 = 1 by decide, show MmaKind.bits .mxf8f6f4 = 8 by decide, show MmaKind.width .mxf8f6f4 5 = 4 by decide +kernel] at r6
      omega
    · obtain ⟨c', hc', h0⟩ := mapM_mem hbs _ hp
      obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
      rw [hlen] at h1
      have := one (side_rows h (hsd c' hc') (e := (mmaX at' va (rowV la qa) (rowV lb qb) n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) (m' := 96) (by omega) hlb (row_at hy hqb) (m := n / 2) hn h1) hm
      exact ⟨this.1, this.2.1, .inr ⟨this.2.2.1, this.2.2.2.1⟩⟩
  cases acc
  all_goals
    dsimp only [mmaX] at hr
    simp only [ite_true, Bool.false_eq_true, ite_false] at hr
    obtain ⟨cs, hcs, hr⟩ := bind_iff.1 hr
    obtain ⟨f1, h1, hr⟩ := bind_iff.1 hr
    obtain ⟨f2, h2, hr⟩ := bind_iff.1 hr
    cases hr
    rcases List.mem_append.1 hp with hp | hp
    swap
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact tms h1 hm
      · exact tms h2 hm
    rcases List.mem_append.1 hp with hp | hp
    · exact mats hp
  · cases hcs; cases hp
  · exfalso
    obtain ⟨ds, h1, rfl⟩ := Option.map_eq_some_iff.1 hcs
    split at hp
    · cases hp
    · rw [List.mem_singleton.1 hp] at hm
      obtain ⟨⟨r1, n1⟩, -, h8⟩ := mapM_mem h1 _ hm
      obtain ⟨l1, h9, h8⟩ := bind_iff.1 h8
      exact side_ns h hs hcm h8 (tmem_ns h h9) _ _ rfl

end Lachesis.MegaMoeEightGpus
