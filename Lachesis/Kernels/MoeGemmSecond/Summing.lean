import Kernels.MoeGemmSecond.Follow0
import Kernels.MoeGemmSecond.Scaling

/-! # The sums in the cells

By induction on a tile's 64 products: each one's operands are the host's numbers, its scales the turned ones, and what it adds to is what the product before left. So the last leaves, in the cell of a row of weight and a token, their whole sum.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-! ## One product -/

/-- A run of `K` adjacent `w`-bit slices is the vector cut from their enclosing slice. -/
theorem parts_of {v : Val} {w K r : Nat} {a : Nat → Nat} (hK : 0 < K)
    (h : ∀ k < K, v.part w (K*r+k) = some (a k)) :
    ∃ y, v.part (K*w) r = some y ∧
      (⟨(List.range K).map fun k => bits y (w*k) w,Numerics.operand_length⟩ :
        { xs : List Nat // xs.length = K }) = ⟨(List.range K).map a,Numerics.operand_length⟩ := by
  have hv := h 0 hK
  cases v <;> try contradiction
  rename_i n
  refine ⟨_,rfl,Subtype.ext ?_⟩
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hw : w*k+w ≤ K*w := by
    rw [← Nat.mul_succ,Nat.mul_comm K w]
    exact Nat.mul_le_mul_left w hk
  have he := h k hk
  simp only [Val.part,bits,Option.some.injEq] at he ⊢
  rw [bits_mod _ _ _ _ hw,Nat.div_div_eq_div_mul,← pow_add,
    show K*w*r+w*k = w*(K*r+k) by ring]
  exact he

section
variable {u : Nat}
theorem kind_k : MmaKind.mxf8f6f4.k = 32 := by decide +kernel
theorem prod_k (s i u a acc) : (prodOf s i u a acc).kind.k = path.k := kind_k
theorem arith_dot (s i u a acc) : (prodOf s i u a acc).arith Env.b300 = some fun sa sb x y c => Numerics.dot path Numerics.blackwell sa sb ⟨x.1, x.2.trans (prod_k s i u a acc)⟩ ⟨y.1, y.2.trans (prod_k s i u a acc)⟩ c := by
  have : (prodOf 0 0 0 0 false).arith Env.b300 = some fun sa sb x y c => Numerics.dot path Numerics.blackwell sa sb ⟨x.1, x.2.trans (prod_k 0 0 0 0 false)⟩ ⟨y.1, y.2.trans (prod_k 0 0 0 0 false)⟩ c := by rfl
  exact this
theorem width_8 : MmaKind.mxf8f6f4.width 0 = 8 := by decide +kernel
theorem block_1 : MmaKind.mxf8f6f4.k / MmaKind.mxf8f6f4.block.getD 1 = 1 := by decide +kernel
/-- One element of a paired product with scales, from the reads' parts. -/
theorem outs_scaled {x : Mma} (hk : x.kind = .mxf8f6f4) (hat : x.atype = 0) (hbt : x.btype = 0) (hn : x.n = 128) (hsc : x.scales = some ⟨260, 256, 1, u, u⟩) {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat} {vs : List Val} {h R M : Nat} (hR : R < 128) (hM : M < 128)
    (hcell : (x.cells 2 h)[128 * R + M]? = some (R, M)) {A B SA SB : Val} {xs ys : Nat → Nat} {c wa wb : Nat}
    (hA : vs[0]? = some A) (hB : vs[1 + M / 64]? = some B) (hx : ∀ i < 32, A.part 8 (32 * x.aRow R M 2 + i) = some (xs i)) (hy : ∀ i < 32, B.part 8 (32 * (M % 64) + i) = some (ys i))
    (hC : (if x.accumulate then vs[3]?.bind (·.part 32 (128 * R + M)) else some 0) = some c) (hSA : vs[3 + x.accumulate.toNat]? = some SA) (hSB : vs[4 + x.accumulate.toNat]? = some SB) (ha : SA.part 32 R = some wa) (hb : SB.part 32 (R / 32 * 128 + M) = some wb) :
    (x.outs f vs 2 h)[128 * R + M]? = some (f [bits wa (8 * u) 8] [bits wb (8 * u) 8] ⟨(List.range x.kind.k).map xs, Numerics.operand_length⟩ ⟨(List.range x.kind.k).map ys, Numerics.operand_length⟩ c) := by
  obtain ⟨⟨dt, a_t, b_t, tA, tB, n, m, sat⟩, kind, aT, d, a, b, acc, masks, scales⟩ := x
  simp only at hk hat hbt hn hsc hx hC hSA hSB
  subst hk hat hbt hn hsc
  have hK : (0 : Nat) < MmaKind.mxf8f6f4.k := by rw [kind_k]; decide
  obtain ⟨ya, hya, ea⟩ := parts_of (K := MmaKind.mxf8f6f4.k) (w := 8) (r := _) (a := xs) hK (by rw [kind_k]; exact hx)
  obtain ⟨yb, hyb, eb⟩ := parts_of (K := MmaKind.mxf8f6f4.k) (w := 8) (r := M % 64) (a := ys) hK (by rw [kind_k]; exact hy)
  unfold Mma.outs
  simp only [List.getElem?_map, List.getElem?_zipIdx, hcell, Option.map_some, Nat.zero_add, width_8, block_1, hA, Option.bind_eq_bind, Option.bind_some, show 128 / 2 = 64 from rfl, hya, show ∀ q, 1 + 2 + q + 0 = 3 + q from fun q => by omega, show ∀ q, 1 + 2 + q + 1 = 4 + q from fun q => by omega, hB, hyb, hSA, hSB, ha, hb, Option.map_some, Option.getD_some, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.add_zero]
  rw [ea, eb]
  cases acc with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hC ⊢; cases hC; rfl
  | true =>
    simp only [↓reduceIte] at hC ⊢
    obtain ⟨V, h1, h2⟩ := Option.bind_eq_some_iff.1 hC
    rw [h1, Option.bind_some, h2]; rfl
end

theorem part_packed {ws : List Nat} {os : List (Option Nat)} {j n : Nat} (hlen : ws.length = os.length) (hz : ∀ p ∈ os.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) (ho : os[j]? = some (some n)) :
    (Val.num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)).part 32 j = some n := by
  have hb : ∀ w ∈ ws, w < 2 ^ 32 := by
    intro w hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
    have hi' : i < os.length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    exact (hz (os[i], w) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hi', hi⟩))).1
  have hj : j < ws.length := hlen.symm ▸ (List.getElem?_eq_some_iff.1 ho).1
  have hw := List.getElem?_eq_getElem hj
  have he := (hz (some n, ws[j]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨ho, hw⟩))).2
  simp only [Option.all_some, beq_iff_eq] at he
  simp only [Val.part, bits_pack ws hb _ _ hw, he]

theorem prod_cell {s i u a : Nat} {acc : Bool} {h R M : Nat} (hR : R < 128) (hM : M < 128) : ((prodOf s i u a acc).cells 2 h)[128 * R + M]? = some (R, M) := by
  have e : (prodOf s i u a acc).cells 2 h = (List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q) := by
    unfold Mma.cells
    have : ∀ l, (prodOf s i u a acc).on h l = true := fun l => by simp [Mma.on, prodOf]
    simp only [this, List.filter_true]; rw [(prod_half s i u a acc).1, show (prodOf s i u a acc).n = 128 from rfl]
  rw [e, range_flatMap_at (n := 128) (fun _ => by simp) hR hM]; simp [hM]

theorem accFp_get {c a R M : Nat} (hR : R < 128) (hM : M < 128) : (accFp c a)[128 * R + M]? = some (.cell c R (128 * a + M)) := by
  unfold accFp
  rw [List.getElem?_map, range_flatMap_at (n := 128) (fun _ => by simp) hR hM]; simp [hM]
theorem scaleA_get {c R : Nat} (hR : R < 128) : (scaleA c)[R]? = some (.cell c R (260 + R / 32)) := by unfold scaleA; simp [hR]
theorem scaleB_get {c p M : Nat} (hp : p < 4) (hM : M < 128) : (scaleB c)[128 * p + M]? = some (.cell c (32 * p + M % 32) (256 + M / 32)) := by
  unfold scaleB; rw [range_flatMap_at (n := 128) (fun _ => by simp) hp hM]; simp [hM]

/-! ## The two blocks of a pair have one expert's tokens -/

theorem tile_pair (h : Setup k d) {i i' : Nat} (hp : i / 2 = i' / 2) (hi : i < tiles k) : expertOf k i = expertOf k i' ∧ rowOf k i = rowOf k i' ∧ tileY k i = tileY k i' := by
  obtain ⟨G, hG⟩ := exists_here (k := k) (i := i) 32 hi (Nat.le_refl _)
  have hG' : Here k i' G := ⟨hG.lt, by have := hG.lo; omega, by have := hG.hi; omega⟩
  have e1 := hG.expert; have e2 := hG'.expert
  have e3 : rowOf k i = rowOf k i' := by
    have := hG.lo; have := hG'.lo
    have a : (i - 56 * pre k G) / 2 = (i' - 56 * pre k G) / 2 := by omega
    have b (r : Nat) : r / (16 * mbs k G) = r / 2 / (8 * mbs k G) := by rw [Nat.div_div_eq_div_mul]; congr 1; omega
    have w : widOf k i = widOf k i' := by unfold widOf inExpert; rw [e1, e2, b, b, a]
    obtain ⟨v, hv⟩ : ∃ v, widOf k i = 2 * v := ⟨widOf k i / 2, by unfold widOf; omega⟩
    have c (r : Nat) : r % (16 * mbs k G) / (2 * v) = r / 2 % (8 * mbs k G) / v := by
      rw [← Nat.div_div_eq_div_mul, show 16 * mbs k G = 2 * (8 * mbs k G) by omega, Nat.mod_mul_right_div_self]
    unfold rowOf inExpert; rw [← w, hv, e1, e2]; exact (c _).trans ((congrArg (fun x => x % (8 * mbs k G) / v) a).trans (c _).symm)
  exact ⟨e1.trans e2.symm, e3, by unfold tileY; rw [e1, e2, e3]⟩

/-- The sum over the first `32 q` numbers for the row of weight `R` and the token `m` of tile `i`. -/
noncomputable def sumAt (k : KLaunch) (i R m q : Nat) : Option Nat := sum k (expertOf k i) (128 * rowOf k i + m) (tileX k i + R) q

namespace Over
variable {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (O : Over k d runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p q g g' β κ κ' : Nat} {x x' : Entry} {rc : Rec} {e e' a b w r f i0 i1 : E} {src : E} {y y' : Ev Loc} {l : Loc} {fp : Fp} {v : Val}
include O

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- A product's read of a stage lies in one block. -/
theorem src_block {cb p0 : Nat} (h : InProd k d runs P ts H c g j r ⟨fp, .read .weak (.feed .src) v⟩) (h0 : sm cb p0 ∈ fp) : fp ≠ [] ∧ ∀ l ∈ fp, ∃ p, l = sm cb p := by
  refine ⟨List.ne_nil_of_mem h0, ?_⟩
  obtain ⟨t, x, i', i0, D, hw, hl, hct, hg, hn, he⟩ := h
  obtain ⟨rc, u, jj, b0, hwk⟩ := O.work D he
  have hop := O.W.act_of O.X hwk.seen D.ev
  have hac := hwk.acc
  unfold Act.op at hop
  split at hop <;> simp at hop
  rename_i ha
  rw [ha] at hac
  cases hac with
  | mma hh hU hj =>
    obtain ⟨rs, ds, n, rfl, -, -, hrs, -⟩ := hU.parts
    rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
    · obtain ⟨op, v', h1, -, h2⟩ := hrs _ hj
      have h3 := hwk.read _ _ _ h1
      simp only [Op.read.injEq, Use.feed.injEq, true_and] at h3
      obtain ⟨rfl, -⟩ := h3
      rcases h2 with ⟨-, cb', -, h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
      · have hf := hwk.fp; simp only at hf
        rw [← hf] at h2
        obtain ⟨_, h4, -⟩ := h2 _ h0
        intro l hl'
        obtain ⟨p, h5, -⟩ := h2 l hl'
        exact ⟨p, by rw [h5, (Play.sm_inj h4).1]⟩
      · cases h2
      · cases h2
    · obtain rfl := List.mem_singleton.1 hj
      have := hwk.write _ _ rfl; cases this

/-- What a product's read of 32 numbers of a row gets. -/
theorem operand (h : InProd k d runs P ts H c g j r ⟨fp, .read .weak (.feed .src) v⟩) {cb R : Nat} (hcb : cb < 148) (hld : ld cb = ld c) (hβ : β = 5 ∨ β = 6) (hj : j < 4) (hR : R < (matOf β).box.2.1)
    (hrow : β = 5 → 128 * rowOf k (cb + 148 * (g / 16)) + 64 * (cb % 2) + R < count k (expertOf k (cb + 148 * (g / 16))))
    (hfp : ∀ i < 32, fp[32 * R + i]? = some (sm cb (offB β (g % 8) + (matOf β).spot R (32 * j + i) 0))) : ∀ i < 32, v.part 8 (32 * R + i) = some ((matOf β).byte k ((srcOf k cb g (matOf β)).2.2 + R) (128 * (g % 16) + (32 * j + i)) 0) := by
  intro i hi
  obtain ⟨hne, hsm⟩ := O.src_block h (List.mem_of_getElem? (hfp 0 (by decide)))
  obtain ⟨t, x, i', i0, D, hw, hl, hct, hg, hn, he⟩ := h
  have hrd : H.Reads r := by simp [Exec.Reads, acc?, he, Op.reads]
  have hob : H.obj r = false := by simp [Exec.obj, acc?, he, Op.obj]
  have hrv : H.rv r = v := by simp [Exec.rv, acc?, he, Op.rv?]
  have hg' : g < 16 * its k cb := by rw [O.W.its_ld hld]; exact hg
  have hst : Play.Stg k d runs P ts H cb g β 3 r := .use D ⟨rfl, rfl, rfl⟩ (hct.trans hld.symm) hw hl ⟨hn.1, by omega, by omega⟩ (fun h => by omega) he hne hsm
  have h0 : 32 * j + i < (matOf β).box.1 := by rcases hβ with rfl | rfl <;> (change _ < 128; omega)
  have h1 : 0 < (matOf β).elem := by rcases hβ with rfl | rfl <;> decide
  have hR' : Rg β (g % 8) (offB β (g % 8) + (matOf β).spot R (32 * j + i) 0) := by
    refine ⟨Nat.mod_lt _ (by decide), by omega, by omega, ?_⟩
    have := (matOf β).spot_lt hR h0 h1
    have e : (matOf β).box.2.1 * ((matOf β).box.1 * (matOf β).elem) = lenB β := by rcases hβ with rfl | rfl <;> rfl
    omega
  have hfr : (H.fp r)[32 * R + i]? = some (sm cb (offB β (g % 8) + (matOf β).spot R (32 * j + i) 0)) := by simp only [Exec.fp, he]; exact hfp i hi
  obtain ⟨w', hrf⟩ := O.ha.wf.rf_total r _ hrd (List.mem_of_getElem? hfr)
  have hw0 := O.stage_from hst (.inr rfl) hcb hg' hR' (List.mem_of_getElem? hfr) hrf
  rw [ite_eq_right (by omega)] at hw0
  have := O.gets hrf (O.fill hw0 hcb hg' (by omega) hR h0 h1 (by omega) hrow) hfr hob
  rw [O.bits_sm, hrv] at this
  rw [this]
  have e : (srcOf k cb g (matOf β)).2.1 = 128 * (g % 16) := by rcases hβ with rfl | rfl <;> rfl
  rw [e]

/-- What it gets as scale factors. -/
theorem factor {β R : Nat} (h : InProd k d runs P ts H c g j r ⟨fp, .read .weak (.feed .tmem) v⟩) (hc : c < 148) (hR : R < 128) (hβ : β = 2 ∨ β = 3) (hq : q < 4) (hfp : fp[p]? = some (.cell c R (Play.colOfB β + q))) (hrow : β = 2 → 128 * rowOf k (c + 148 * (g / 16)) + (32 * q + R % 32) < count k (expertOf k (c + 148 * (g / 16)))) :
    ∃ W, v.part 32 p = some W ∧ ∀ b < 4, bits W (8 * b) 8 = scaleOf k c (4 * (g / 4)) β (32 * q + R % 32) b := by
  have hg : g < 16 * its k c := by obtain ⟨_, _, _, _, -, -, -, -, hg, -⟩ := h; exact hg
  obtain ⟨i0, he⟩ : ∃ i0, H.ev r = .unit i0 ⟨fp, .read .weak (.feed .tmem) v⟩ := by obtain ⟨_, _, _, _, -, -, -, -, -, -, he⟩ := h; exact ⟨_, he⟩
  have hrd : H.Reads r := by simp [Exec.Reads, acc?, he, Op.reads]
  have hob : H.obj r = false := by simp [Exec.obj, acc?, he, Op.obj]
  have hrv : H.rv r = v := by simp [Exec.rv, acc?, he, Op.rv?]
  have hfr : (H.fp r)[p]? = some (.cell c R (Play.colOfB β + q)) := by simp only [Exec.fp, he]; exact hfp
  obtain ⟨w', hrf⟩ := O.ha.wf.rf_total r _ hrd (List.mem_of_getElem? hfr)
  have hw := O.scale_from hc hR h rfl (List.mem_of_getElem? hfr) hβ (by omega) hrf
  obtain ⟨W, h1, h2⟩ := O.scale_cell hw hc hβ hq (O.ha.wf.rf_wf _ _ _ hrf).2.2.1 (by rw [show 4 * (g / 4) / 16 = g / 16 by omega]; exact hrow)
  have := O.gets hrf h1 hfr hob
  rw [O.bits_cell, hrv] at this
  exact ⟨W, this, h2⟩

/-- One product adds its 32 numbers to what it found. -/
theorem sum_step (hc : c < 148) (hj : j < 4) (hS : SumW k d runs P ts H c g j w) {R m c0 s : Nat} (hR : R < 128) (hm : m < 128) (hrow : 128 * rowOf k (c + 148 * (g / 16)) + m < count k (expertOf k (c + 148 * (g / 16)))) (h0 : sumAt k (c + 148 * (g / 16)) R m (4 * (g % 16) + j) = some c0) (h1 : sumAt k (c + 148 * (g / 16)) R m (4 * (g % 16) + j + 1) = some s)
    (hacc : 4 * (g % 16) + j ≠ 0 → ∀ r v, InProd k d runs P ts H c g j r ⟨accFp c (g / 16 % 2), .read .weak (.feed .acc) v⟩ → v.part 32 (128 * R + m) = some c0) : Leaves H w (.cell c R (128 * (g / 16 % 2) + m)) s := by
  obtain ⟨b1, ⟨t, x, i, i0, D, hw, hlead, hct, hg, hn, he⟩, ⟨n, hop⟩, hf⟩ := id hS
  -- its record
  obtain ⟨t', a1, a2, a3, hmem⟩ := O.prod_mem hc hg hj
  obtain rfl : t = t' := O.W.lead_ext hlead a3 (hct.trans a1.symm) (hw.trans a2.symm)
  have hx := O.entry D hmem hn.1 hn.2.1
  have hact : x.act = .mma (g % 8) (g / 16 % 2) (decide (4 * (g % 16) + j ≠ 0)) (4 * (g % 16) + j) := by rw [hx]
  obtain ⟨rc, u, jj, b0, hwk⟩ := O.work D he
  have hu : c = ld t.1 + u := by
    have hac := hwk.acc
    rw [hact] at hac
    refine O.W.uacc_mma (r1 := 0) (q1 := 128 * (g / 16 % 2) + 0) hac ?_
    rw [← hwk.fp]; exact (hf _).2 ⟨0, by decide, 0, by decide, rfl⟩
  have hu2 : u < 2 := by rw [hct, ld_idem] at hu; unfold ld at hu; omega
  have hd := hwk.seen.is
  unfold Is at hd; rw [hact] at hd
  obtain ⟨U, hU, hown, hV⟩ : ∃ U, rc.unit[u]? = some U ∧ (rc.own[0]?).bind (·[u]?) = some (.issue (.mma (128 * (g / 16 % 2)) (256, 128))) ∧ MmaSum (ld t.1) c u (g % 8) (g / 16 % 2) (decide (4 * (g % 16) + j ≠ 0)) (4 * (g % 16) + j) U := by
    cases hd with
    | mma h0 h1 hv0 hv1 =>
      obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      · exact ⟨_, rfl, rfl, by rw [hu]; exact hv0⟩
      · exact ⟨_, rfl, rfl, by rw [hu]; exact hv1⟩
  obtain ⟨A, B0, B1, vs, ws, F, hF, hUe, hvl, hwl, hz, pA, pB0, pB1⟩ := hV
  generalize hq : 4 * (g % 16) + j = q at *
  have hq4 : q % 4 = j ∧ q / 4 = g % 16 := by omega
  rw [hq4.1] at pA pB0 pB1
  generalize hacc' : decide (q ≠ 0) = acc at *
  -- its reads
  have rd {id : Nat} {fp : Fp} {op : AsyncOperand} (hi : (readList A B0 B1 c (g / 16 % 2) acc)[id]? = some (fp, op)) : ∃ v e, vs[id]? = some v ∧ InProd k d runs P ts H c g j e ⟨fp, .read .weak (.feed op) v⟩ := by
    have hid := (List.getElem?_eq_some_iff.1 hi).1
    have hv := List.getElem?_eq_getElem (show id < vs.length by omega)
    refine ⟨vs[id], ?_⟩
    have hUi : (rc.unit[u]?).bind (·[id]?) = some ⟨fp, .read .weak (.feed op) vs[id]⟩ := by
      rw [hU, Option.bind_some, hUe, List.getElem?_append_left (by simp; omega), List.getElem?_map, (List.getElem?_zip_eq_some (z := ((fp, op), vs[id]))).2 ⟨hi, hv⟩]; rfl
    obtain ⟨e, i1, b, he1, hi1, name, hb⟩ := O.X.unit_event (t := t) (n := i) (O.W.in_runs hwk.seen.rec_) hUi (x := .issue (.mma (128 * (g / 16 % 2)) (256, 128))) (by simp only [ownAt, O.W.in_runs hwk.seen.rec_, Option.bind_some]; exact hown)
    obtain ⟨fp', op'⟩ := b
    simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, hb⟩ := hb
    have : op' = .read .weak (.feed op) vs[id] := by cases op' <;> simp [Op.mapR] at hb ⊢; exact hb
    subst this
    exact ⟨e, hv, t, x, i, i1, ⟨⟨_, hwk.seen⟩, hi1⟩, hw, hlead, hct, hg, hn, he1⟩
  -- the write is the unit's last
  have hsum : b1.op = .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0) ∧ b1.fp = accFp c (g / 16 % 2) := by
    have hat := hwk.at_
    rw [hU, Option.bind_some, hUe] at hat
    rcases List.mem_append.1 (List.mem_of_getElem? hat) with h | h
    · obtain ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩ := List.mem_map.1 h
      have := hwk.read _ _ _ rfl; rw [hop] at this; cases this
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨hwk.write _ _ rfl, hwk.fp⟩
  -- the operands
  have hr0 : (readList A B0 B1 c (g / 16 % 2) acc)[0]? = some (A, .src) := rfl
  have hr1 : (readList A B0 B1 c (g / 16 % 2) acc)[1]? = some (B0, .src) := rfl
  have hr2 : (readList A B0 B1 c (g / 16 % 2) acc)[2]? = some (B1, .src) := rfl
  have hr3 : (readList A B0 B1 c (g / 16 % 2) acc)[3 + acc.toNat]? = some (scaleA c, .tmem) := by cases acc <;> rfl
  have hr4 : (readList A B0 B1 c (g / 16 % 2) acc)[4 + acc.toNat]? = some (scaleB c, .tmem) := by cases acc <;> rfl
  have hc' : c < 148 := hc
  have hg56 : g % 16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨vA, eA, hvA, hA⟩ := rd hr0
  have xA := O.operand hA (cb := c) (β := 6) hc rfl (.inr rfl) hj (R := R) hR (by omega) (fun i hi => pA R hR i hi)
  -- the token's half
  have hmm : m / 64 < 2 := by omega
  obtain ⟨B, hrB, pB⟩ : ∃ B, (readList A B0 B1 c (g / 16 % 2) acc)[1 + m / 64]? = some (B, .src) ∧ ∀ r < 64, ∀ i < 32, B[32 * r + i]? = some (sm (ld c + m / 64) (tokAt (g % 8) + Mat.tokens.spot r (32 * j + i) 0)) := by
    have hlc : ld t.1 = ld c := by rw [hct, ld_idem]
    rw [hlc] at pB0 pB1
    rcases (show m / 64 = 0 ∨ m / 64 = 1 by omega) with h | h <;> rw [h]
    · exact ⟨B0, hr1, pB0⟩
    · exact ⟨B1, hr2, pB1⟩
  obtain ⟨vB, eB, hvB, hB⟩ := rd hrB
  have hp := tile_pair O.W.set (i := ld c + m / 64 + 148 * (g / 16)) (i' := c + 148 * (g / 16)) (by unfold ld; omega) (by
    have hld : ld (ld c + m / 64) = ld c := by unfold ld; omega
    have := O.W.its_ld (k := k) hld
    exact its_lt.1 (by omega))
  obtain ⟨pG, pM, pY⟩ := hp
  have xB := O.operand hB (cb := ld c + m / 64) (β := 5) (by unfold ld; omega) (by unfold ld; omega) (.inl rfl) hj (R := m % 64) (Nat.mod_lt _ (by decide)) (by rw [pM, pG]; unfold ld; omega) (fun i hi => pB (m % 64) (Nat.mod_lt _ (by decide)) i hi)
  obtain ⟨vSA, eSA, hvSA, hSA⟩ := rd hr3
  obtain ⟨wa, ha1, ha2⟩ := O.factor hSA hc (R := R) (q := R / 32) (p := R) (β := 3) hR (.inr rfl) (by omega) (scaleA_get hR) (by omega)
  obtain ⟨vSB, eSB, hvSB, hSB⟩ := rd hr4
  obtain ⟨wb, hb1, hb2⟩ := O.factor hSB hc (R := 32 * (R / 32) + m % 32) (q := m / 32) (p := 128 * (R / 32) + m) (β := 2) (by omega) (.inl rfl) (by omega) (scaleB_get (by omega) hm) (by omega)
  have hC : (if acc then vs[3]?.bind (·.part 32 (128 * R + m)) else some 0) = some c0 := by
    cases hacc'' : acc with
    | false =>
      have hq0 : q = 0 := by rw [hacc''] at hacc'; simpa using hacc'
      subst hq0
      unfold sumAt sum at h0; simpa using h0
    | true =>
      have hq0 : q ≠ 0 := by rw [hacc''] at hacc'; simpa using hacc'
      obtain ⟨vC, eC, hvC, hC⟩ := rd (id := 3) (fp := accFp c (g / 16 % 2)) (op := .acc) (by rw [hacc'']; rfl)
      simp only [↓reduceIte]
      rw [hvC, Option.bind_some]; exact hacc hq0 _ _ hC
  have hout := outs_scaled (u := q / 4 % 4) (x := prodOf (g % 8) (q % 4) (q / 4 % 4) (g / 16 % 2) acc) rfl rfl rfl rfl rfl (f := F) (vs := vs) (h := u) hR hm (prod_cell hR hm) hvA hvB xA xB hC hvSA hvSB ha1 (by rw [Nat.mul_comm]; exact hb1)
  have hF' := (arith_dot (g % 8) (q % 4) (q / 4 % 4) (g / 16 % 2) acc).symm.trans hF
  obtain rfl := Option.some.inj hF'
  have hs1 := h1
  unfold sumAt sum at h1
  unfold sumAt at h0
  rw [h0, Option.bind_some] at h1
  refine ⟨128 * R + m, by simp only [Exec.fp, he, hsum.2]; exact accFp_get hR hm, ?_⟩
  rw [O.bits_cell, show H.wv w = .num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0) by simp [Exec.wv, acc?, he, hsum.1]]
  refine part_packed hwl hz ?_
  rw [hout, ← h1]
  have hg0 : 4 * (g / 4) / 16 = g / 16 ∧ 4 * (g / 4) % 16 / 4 = q / 4 / 4 := by omega
  have e1 : bits wa (8 * (q / 4 % 4)) 8 = weightScale k (expertOf k (c + 148 * (g / 16))) (tileX k (c + 148 * (g / 16)) + R) (q / 4) := by
    rw [ha2 _ (Nat.mod_lt _ (by decide))]
    change Mat.weightScales.byte k (4 * expertOf k (c + 148 * (4 * (g / 4) / 16)) + 4 * (g / 4) % 16 / 4) (tileX k (c + 148 * (4 * (g / 4) / 16)) + (32 * (R / 32) + R % 32)) (q / 4 % 4) = _
    rw [hg0.1, hg0.2, Nat.div_add_mod]; rfl
  have e2 : bits wb (8 * (q / 4 % 4)) 8 = tokenScale k (expertOf k (c + 148 * (g / 16))) (128 * rowOf k (c + 148 * (g / 16)) + m) (q / 4) := by
    rw [hb2 _ (Nat.mod_lt _ (by decide))]
    change Mat.tokenScales.byte k (4 * expertOf k (c + 148 * (4 * (g / 4) / 16)) + 4 * (g / 4) % 16 / 4) (128 * rowOf k (c + 148 * (4 * (g / 4) / 16)) + (32 * (m / 32) + (32 * (R / 32) + m % 32) % 32)) (q / 4 % 4) = _
    rw [hg0.1, hg0.2, show 32 * (m / 32) + (32 * (R / 32) + m % 32) % 32 = m by omega]; rfl
  rw [e1, e2]
  congr 1
  refine congrFun (congrArg₂ _ (Subtype.ext ?_) (Subtype.ext ?_)) c0
  · dsimp only [chunk]
    rw [show (prodOf (g % 8) (q % 4) (q / 4 % 4) (g / 16 % 2) acc).kind.k = 32 from kind_k]
    refine List.map_congr_left fun i hi => ?_
    change Mat.weights.byte k (7168 * expertOf k (c + 148 * (g / 16)) + tileX k (c + 148 * (g / 16)) + R) (128 * (g % 16) + (32 * j + i)) 0 = Mat.weights.byte k (expertOf k (c + 148 * (g / 16)) * 7168 + (tileX k (c + 148 * (g / 16)) + R)) (32 * q + i) 0
    congr 1 <;> omega
  · dsimp only [chunk]
    rw [show (prodOf (g % 8) (q % 4) (q / 4 % 4) (g / 16 % 2) acc).kind.k = 32 from kind_k]
    refine List.map_congr_left fun i hi => ?_
    change Mat.tokens.byte k (tileY k (ld c + m / 64 + 148 * (g / 16)) + 64 * ((ld c + m / 64) % 2) + m % 64) (128 * (g % 16) + (32 * j + i)) 0 = Mat.tokens.byte k (expertOf k (c + 148 * (g / 16)) * M k + (128 * rowOf k (c + 148 * (g / 16)) + m)) (32 * q + i) 0
    rw [pY, show (ld c + m / 64) % 2 = m / 64 by unfold ld; omega]
    unfold tileY
    congr 1 <;> omega

/-- **The running sums**: a tile's product number `q` leaves, for each row of weight and token, the sum over their first `32 (q + 1)` numbers, where there is one. -/
theorem sums (hc : c < 148) : ∀ q g j, 4 * (g % 16) + j = q → j < 4 → ∀ w, SumW k d runs P ts H c g j w → ∀ R < 128, ∀ m < 128, 128 * rowOf k (c + 148 * (g / 16)) + m < count k (expertOf k (c + 148 * (g / 16))) → ∀ s, sumAt k (c + 148 * (g / 16)) R m (q + 1) = some s → Leaves H w (.cell c R (128 * (g / 16 % 2) + m)) s := by
  have pred {i R m q s : Nat} (h : sumAt k i R m (q + 1) = some s) : ∃ c0, sumAt k i R m q = some c0 := by
    unfold sumAt sum at h; obtain ⟨c0, h, -⟩ := Option.bind_eq_some_iff.1 h; exact ⟨c0, h⟩
  intro q
  induction q with
  | zero =>
    intro g j hq hj w hw R hR m hm hrow s hs
    exact O.sum_step hc hj hw hR hm hrow (c0 := 0) (by rw [hq]; rfl) (by rw [hq]; exact hs) fun h => (h hq).elim
  | succ q ih =>
    intro g j hq hj w hw R hR m hm hrow s hs
    obtain ⟨c0, h0⟩ := pred hs
    refine O.sum_step hc hj hw hR hm hrow (c0 := c0) (by rw [hq]; exact h0) (by rw [hq]; exact hs) fun _ r v hr => ?_
    have hfr : (accFp c (g / 16 % 2))[128 * R + m]? = some (.cell c R (128 * (g / 16 % 2) + m)) := accFp_get hR hm
    obtain ⟨i0, he⟩ : ∃ i0, H.ev r = .unit i0 ⟨accFp c (g / 16 % 2), .read .weak (.feed .acc) v⟩ := by obtain ⟨_, _, _, _, -, -, -, -, -, -, he⟩ := hr; exact ⟨_, he⟩
    have hrd : H.Reads r := by simp [Exec.Reads, acc?, he, Op.reads]
    have hob : H.obj r = false := by simp [Exec.obj, acc?, he, Op.obj]
    have hrv : H.rv r = v := by simp [Exec.rv, acc?, he, Op.rv?]
    have hfr' : (H.fp r)[128 * R + m]? = some (.cell c R (128 * (g / 16 % 2) + m)) := by simp only [Exec.fp, he]; exact hfr
    obtain ⟨w', hrf⟩ := O.ha.wf.rf_total r _ hrd (List.mem_of_getElem? hfr')
    obtain ⟨g', j', e1, e2, e3⟩ : ∃ g' j', 4 * g' + j' + 1 = 4 * g + j ∧ g' / 16 = g / 16 ∧ j' < 4 := ⟨(4 * g + j - 1) / 4, (4 * g + j - 1) % 4, by omega, by omega, by omega⟩
    have hs' := O.acc_from hc hR hr rfl (List.mem_of_getElem? hfr') (by omega) ⟨e1, e2, e3⟩ hrf
    have := O.gets hrf (by have := ih g' j' (by omega) e3 w' hs' R hR m hm (by rw [e2]; exact hrow) c0 (by rw [e2]; exact h0); rwa [e2] at this) hfr' hob
    rwa [O.bits_cell, hrv] at this
end Over
end Lachesis.MoeGemmSecond
