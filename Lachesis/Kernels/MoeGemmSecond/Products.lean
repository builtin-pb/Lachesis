import Kernels.MoeGemmSecond.Copies

/-! # The rules for products, the copies of scales into Tensor Memory, and commits -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {env : Env Reg Loc} {s : State}

theorem commit_step {a cm : Src Reg} {A : Nat} {m0 m1 : Fp} {A0 A1 : Nat} (ha : s.val env a = some A) (hc : s.val env cm = some 3) (hin : (env.locate .cluster 1 A).isSome) (h0 : env.mapa A 0 = some A0) (h1 : env.mapa A 1 = some A1)
    (hm0 : env.mbar .cluster A0 = some m0) (hm1 : env.mbar .cluster A1 = some m1) :
    ∀ told pick, Instr.step env s told pick (.commit a (some cm)) = some (⟨[[.issue .commit, .issue .commit]], [[.signal m0 (.mb 1 0) (told.unit 0 0)], [.signal m1 (.mb 1 0) (told.unit 1 0)]]⟩, s.adv) := by
  have hd : env.dests .cluster (some 3) = [(.cluster, fun n => (guard (env.locate .cluster 1 n).isSome : Option Unit).bind fun _ => env.mapa n 0), (.cluster, fun n => (guard (env.locate .cluster 1 n).isSome : Option Unit).bind fun _ => env.mapa n 1)] := rfl
  intro told pick
  simp [Instr.step, ha, hc, hd, hin, h0, h1, hm0, hm1]

theorem range_flatMap_at {α : Type} {f : Nat → List α} {m n i j : Nat}
    (hl : ∀ r, (f r).length = n) (hi : i < m) (hj : j < n) :
    ((List.range m).flatMap f)[n*i+j]? = (f i)[j]? := by
  rw [List.flatMap_def, flatten_getElem? _ hj, List.getElem?_map, List.getElem?_range hi]
  · rfl
  · rintro _ h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact hl r

theorem zipIdx_told {α β γ : Type} (xs : List α) (g : Nat → β) (f : α × β → γ) : (xs.zipIdx.map fun p => f (p.1, g p.2)) = (xs.zip ((List.range xs.length).map g)).map f :=
  List.ext_getElem (by simp) (by intros; simp)

/-- The words that a product writes are its elements, where it has them. -/
theorem words_fit {x : Mma} {arch : Nat} {f} (hf : x.arith arch = some f) {vs : List Val} {k i : Nat} (g : Nat → Nat) :
    ∀ p ∈ (x.outs f vs k i).zip ((x.outs f vs k i).zipIdx.map fun (e, j) => e.getD (g j) % 2 ^ 32), p.2 < 2 ^ 32 ∧ p.1.all (· == p.2) := by
  rintro ⟨e, w⟩ hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
  simp only [List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at hj
  obtain ⟨he, e', he', rfl⟩ := hj
  cases he.symm.trans he'
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  cases e with
  | none => rfl
  | some v => exact beq_iff_eq.2 (Nat.mod_eq_of_lt (Mma.word_of_out hf (List.mem_of_getElem? he))).symm

/-- A product's step, from its descriptor, its operands' places and its cells. -/
theorem mma_step {kd : MmaKind} {o0 : Nat} {dd aa bb ii en : Src Reg} {sc : Option ((Src Reg × Nat) × (Src Reg × Nat))} {x : Mma} {s0 s1 : Side Loc} {R0 R1 : List (Fp × AsyncOperand)} {D0 D1 : Fp}
    (hx : env.mmaOf s kd dd o0 aa none bb ii [] sc en = some x) (hs : env.sides = some [s0, s1]) (hok : x.ok 2 = true) (hf : (x.arith env.arch).isSome)
    (hR0 : env.mmaReads x [s0, s1] 0 = some R0) (hR1 : env.mmaReads x [s0, s1] 1 = some R1) (hD0 : env.mmaCells x s0.tm 2 0 = some D0) (hD1 : env.mmaCells x s1.tm 2 1 = some D1) (hn0 : D0 ≠ []) (hn1 : D1 ≠ []) :
    ∀ told pick, ∃ f vs0 ws0 vs1 ws1, x.arith env.arch = some f ∧ vs0.length = R0.length ∧ vs1.length = R1.length ∧ (ws0.length = (x.outs f vs0 2 0).length ∧ ∀ p ∈ (x.outs f vs0 2 0).zip ws0, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) ∧ (ws1.length = (x.outs f vs1 2 1).length ∧ ∀ p ∈ (x.outs f vs1 2 1).zip ws1, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) ∧
      Instr.step env s told pick (.mma kd dd o0 aa none bb ii [] sc en) = some (⟨[[.issue (.mma x.d (x.m, x.n)), .issue (.mma x.d (x.m, x.n))]], [(R0.zip vs0).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)) ++ [⟨D0, .write .weak (ws0.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩],
          (R1.zip vs1).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)) ++ [⟨D1, .write .weak (ws1.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]]⟩, s.adv) := by
  intro told pick
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
  have e0 : D0.isEmpty = false := by cases D0 <;> simp_all
  have e1 : D1.isEmpty = false := by cases D1 <;> simp_all
  refine ⟨f, _, _, _, _, hf, by simp, by simp, ⟨by simp, words_fit hf (vs := (List.range R0.length).map (told.unit 0)) (k := 2) (i := 0) fun i => pick.num (Nat.pair 0 i)⟩, ⟨by simp, words_fit hf (vs := (List.range R1.length).map (told.unit 1)) (k := 2) (i := 1) fun i => pick.num (Nat.pair 1 i)⟩, ?_⟩
  rw [← zipIdx_told R0 (told.unit 0), ← zipIdx_told R1 (told.unit 1)]
  simp only [Instr.step, hx, hs, hf, Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, show (guard (x.ok 2 = true) : Option Unit) = some () from ite_eq_left hok, show List.range 2 = [0, 1] from rfl, List.mapM_cons, List.mapM_nil,
    show ([s0, s1] : List (Side Loc))[0]? = some s0 from rfl, show ([s0, s1] : List (Side Loc))[1]? = some s1 from rfl, hR0, hR1, hD0, hD1, e0, e1, Bool.false_eq_true, ↓reduceIte]
  rfl

end

/-! ## The products of the text -/

/-- The four instruction descriptors, by the byte of a cell that holds the scales. -/
def iDesc (u : Nat) : Nat := [278921216, 815792144, 1352663072, 1889534000].getD u 0

deriving instance DecidableEq for IDesc, Desc

theorem scaled_eq : ∀ u < 4, IDesc.scaled (iDesc u) = some (⟨1, 0, 0, false, false, 128, 256, false⟩, 1, u, u) := by decide +kernel
theorem prod_ok : ∀ s < 8, ∀ i < 4, ∀ u < 4, ∀ a < 2, ∀ acc, (prodOf s i u a acc).ok 2 = true := by decide +kernel
theorem prod_arith (s i u a acc) : ((prodOf s i u a acc).arith Env.b300).isSome = true := by
  have : ((prodOf 0 0 0 0 false).arith Env.b300).isSome = true := by decide +kernel
  exact this

/-- Where a product reads of its two operands in shared memory. -/
theorem desc_eq : ∀ s < 8, ∀ i < 4, Desc.of ((4672 + 1024 * s + 2 * i) + 2 ^ 32 * hiDesc) = some ⟨16 * (4672 + 1024 * s + 2 * i), 0, 1024, 0, 128⟩ ∧ Desc.of ((576 + 512 * s + 2 * i) + 2 ^ 32 * hiDesc) = some ⟨16 * (576 + 512 * s + 2 * i), 0, 1024, 0, 128⟩ := by decide +kernel

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

/-- Where the `q`-th byte of a row lies, from a matrix at a multiple of 1,024 bytes. -/
theorem address_spot {st O r q : Nat} (hq : q < 32) (hst : st / 128 * 128 = 1024 + O) (hO : O % 1024 = 0) (h96 : st % 128 ≤ 96 ∧ st % 16 = 0) (a : Mat) (ha : a = .tokens ∨ a = .weights) :
    (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q = 1024 + (O + a.spot r (st % 128 + q) 0) := by
  have e : (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q = (st + 1024 * (r / 8) + 128 * (r % 8) + 1 * q) ^^^ (16 * (((st + 1024 * (r / 8) + 128 * (r % 8) + 1 * q) / 128 + 8 - 0) % (128 / 16))) := rfl
  have e2 : a.spot r (st % 128 + q) 0 = (r * 128 + (st % 128 + q)) ^^^ (r * 128 + (st % 128 + q)) / 128 % 8 * 16 := by
    have : r * (128 * 1) + (st % 128 + q) * 1 + 0 = r * 128 + (st % 128 + q) := by omega
    rcases ha with rfl | rfl <;> (simp only [Mat.spot, Mat.box, Mat.elem]; rw [this])
  have e3 := xor_past (A := 1024 + O) (b := r * 128 + (st % 128 + q)) (S := 8) (by omega) (.inl ⟨rfl, by omega⟩)
  rw [e, e2, show st + 1024 * (r / 8) + 128 * (r % 8) + 1 * q = 1024 + O + (r * 128 + (st % 128 + q)) by omega, ← Nat.add_assoc 1024 O, ← e3]
  congr 1
  change 16 * (((1024 + O + (r * 128 + (st % 128 + q))) / 128 + 8 - 0) % 8) = _
  omega

theorem address_row {st r q : Nat} (hq : q < 32) (h4 : st % 128 + q < 128) (hst : st % 16 = 0) :
    ∃ u < 128, (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q = (st / 128 + r) * 128 + u := by
  have e : (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q = (st + 1024 * (r / 8) + 128 * (r % 8) + 1 * q) ^^^ (16 * (((st + 1024 * (r / 8) + 128 * (r % 8) + 1 * q) / 128 + 8 - 0) % (128 / 16))) := rfl
  rw [e]
  generalize hL : st + 1024 * (r / 8) + 128 * (r % 8) + 1 * q = L
  have hd : L / 128 = st / 128 + r := by omega
  have hm : 16 * ((L / 128 + 8 - 0) % (128 / 16)) < 2 ^ 7 := by omega
  have e2 : (L ^^^ 16 * ((L / 128 + 8 - 0) % (128 / 16))) / 128 = L / 128 := by
    change _ / 2 ^ 7 = L / 2 ^ 7
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hm, Nat.xor_zero]
  refine ⟨(L ^^^ 16 * ((L / 128 + 8 - 0) % (128 / 16))) % 128, Nat.mod_lt _ (by decide), ?_⟩
  have e3 := e2.trans hd
  clear e e2 hm hL
  omega

/-- A shared operand's bytes, as `Env.mmaReads` has them. -/
def opFp (env : Env Reg Loc) (kd : MmaKind) (c : Side Loc) (d : Nat) (tr : Bool) (m code : Nat) : Option Fp := (Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
  ((List.range (kd.k * kd.bits / 8 / kd.bytes)).filter fun z => z * kd.bytes % 16 * kd.bits < 16 * kd.width code).flatMap fun z => (List.range kd.bytes).map fun j => env.window + dc.address tr kd.bytes r z + j).mapM fun a => (c.sh a).bind fun p => env.locate p.1 1 p.2

theorem reads_of {env : Env Reg Loc} {x : Mma} {s0 s1 c : Side Loc} {j : Nat} {A B0 B1 D SA SB : Fp} {sc : Scales} (hj : ([s0, s1] : List (Side Loc))[j]? = some c) (ht : x.aTmem = false) (hsc : x.scales = some sc)
    (hA : opFp env x.kind c x.a x.transA (x.m / 2) x.atype = some A) (hB0 : opFp env x.kind s0 x.b x.transB (x.n / 2) x.btype = some B0) (hB1 : opFp env x.kind s1 x.b x.transB (x.n / 2) x.btype = some B1)
    (hD : env.mmaCells x c.tm 2 j = some D) (hne : D.isEmpty = false) (hSA : (((List.range (x.m / 2)).map fun r => tmemAt sc.a r (r / 32)).mapM (env.locate (.sp .tmem) 1)).bind (·.mapM c.tm) = some SA)
    (hSB : (((List.range 4).flatMap fun p => (List.range x.n).map fun j => tmemAt sc.b (32 * p + j % 32) (j / 32)).mapM (env.locate (.sp .tmem) 1)).bind (·.mapM c.tm) = some SB) :
    env.mmaReads x [s0, s1] j = some ((A, .src) :: [(B0, .src), (B1, .src)] ++ (if x.accumulate then [(D, .acc)] else []) ++ [(SA, .tmem), (SB, .tmem)]) := by
  unfold opFp at hA hB0 hB1
  unfold Env.mmaReads
  simp only [hj, ht, hsc, Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte, hA, Option.map_some, List.mapM_cons, List.mapM_nil, hB0, hB1, Option.pure_def, hD, hne, hSA, hSB]
  cases x.accumulate <;> rfl

/-- What a product reads of a matrix in one block's shared memory. -/
theorem shared_read (h : Setup k d) {σ : Side Loc} {c' : Nat} (hc : ld c' = ld t.1) (hσ : ∀ o < 213820, σ.sh (adr t.1 o) = some (.cluster, adr c' o)) {st O R : Nat} (hR : 0 < R) (hst : st / 128 * 128 = 1024 + O) (h96 : st % 128 ≤ 96 ∧ st % 16 = 0) (hO : O + 128 * R ≤ 213820) (hO' : O % 1024 = 0) (a : Mat) (ha : a = .tokens ∨ a = .weights) :
    ∃ fp : Fp, (((List.range R).flatMap fun r => ((List.range (MmaKind.mxf8f6f4.k * MmaKind.mxf8f6f4.bits / 8 / MmaKind.mxf8f6f4.bytes)).filter fun z => z * MmaKind.mxf8f6f4.bytes % 16 * MmaKind.mxf8f6f4.bits < 16 * MmaKind.mxf8f6f4.width 0).flatMap fun z => (List.range MmaKind.mxf8f6f4.bytes).map fun j =>
      (env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false MmaKind.mxf8f6f4.bytes r z + j).mapM fun a => (σ.sh a).bind fun p => (env k d t).locate p.1 1 p.2) = some fp ∧ fp ≠ [] ∧ (∀ l ∈ fp, ∃ o, l = sm c' o ∧ O ≤ o ∧ o < O + 128 * R) ∧ ∀ r < R, ∀ i < 32, fp[32 * r + i]? = some (sm c' (O + a.spot r (st % 128 + i) 0)) := by
  have e1 : ((List.range (MmaKind.mxf8f6f4.k * MmaKind.mxf8f6f4.bits / 8 / MmaKind.mxf8f6f4.bytes)).filter fun z => z * MmaKind.mxf8f6f4.bytes % 16 * MmaKind.mxf8f6f4.bits < 16 * MmaKind.mxf8f6f4.width 0) = List.range 32 := by decide +kernel
  rw [e1, show MmaKind.mxf8f6f4.bytes = 1 from rfl, show List.range 1 = [0] from rfl]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  have key (r q : Nat) (hr : r < R) (hq : q < 32) : ∃ o, O ≤ o ∧ o < O + 128 * R ∧ ((σ.sh ((env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q)).bind fun p => (env k d t).locate p.1 1 p.2) = some (sm c' o) := by
    obtain ⟨u, hu, e⟩ := address_row (st := st) (r := r) hq (by omega) h96.2
    refine ⟨O + 128 * r + u, by omega, by omega, ?_⟩
    have e2 : (env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q = adr t.1 (O + 128 * r + u) := by rw [e, h.window t, adr_own]; omega
    rw [e2, hσ _ (by omega), Option.bind_some]
    exact h.both t hc (by change _ < 213820; omega) (Nat.mod_one _) (Nat.mod_one _)
  have mem (a : Nat) (ha : a ∈ (List.range R).flatMap fun r => (List.range 32).flatMap fun q => [(env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q]) :
      ∃ o, O ≤ o ∧ o < O + 128 * R ∧ ((σ.sh a).bind fun p => (env k d t).locate p.1 1 p.2) = some (sm c' o) := by
    obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
    obtain rfl := List.mem_singleton.1 ha
    exact key r q (List.mem_range.1 hr) (List.mem_range.1 hq)
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (f := fun a => (σ.sh a).bind fun p => (env k d t).locate p.1 1 p.2) fun a ha => by obtain ⟨o, -, -, e⟩ := mem a ha; rw [e]; rfl)
  refine ⟨fp, hfp, fun e => ?_, fun l hl => ?_, fun r hr i hi => ?_⟩
  · have := (Front.mapM_getElem? hfp).1
    rw [e, List.length_nil] at this
    have hm : (env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 0 0 ∈ (List.range R).flatMap fun r => (List.range 32).flatMap fun q => [(env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q] :=
      List.mem_flatMap.2 ⟨0, List.mem_range.2 hR, List.mem_flatMap.2 ⟨0, by simp, by simp⟩⟩
    rw [List.length_eq_zero_iff.1 this.symm] at hm; cases hm
  · obtain ⟨a, ha, hl⟩ := mapM_mem hfp l hl
    obtain ⟨o, h1, h2, e⟩ := mem a ha
    rw [e] at hl; cases hl; exact ⟨o, rfl, h1, h2⟩
  · have g1 : ((List.range R).flatMap fun r => (List.range 32).flatMap fun q => [(env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q])[32 * r + i]? = some ((env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r i) := by
      rw [range_flatMap_at (n := 32) (fun r => by simp) hr hi, show i = 1 * i + 0 by omega, range_flatMap_at (n := 1) (fun _ => rfl) hi Nat.one_pos]; first | rfl | simp
    obtain ⟨u, hu, e⟩ := address_row (st := st) (r := r) hi (by omega) h96.2
    have e1 := address_spot (r := r) hi hst hO' h96 a ha
    have e2 : (env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r i = adr t.1 (O + a.spot r (st % 128 + i) 0) := by rw [e1, h.window t, adr_own, ← Nat.add_assoc]
    have hlt : O + a.spot r (st % 128 + i) 0 < 213820 := by omega
    rw [← (Front.mapM_getElem? hfp).2, g1, Option.bind_some, e2, hσ _ hlt, Option.bind_some]
    exact h.both t hc (by change _ < 213820; omega) (Nat.mod_one _) (Nat.mod_one _)

theorem tmem_at {a r q : Nat} (hr : r < 128) (hq : a + q < 512) : (env k d t).locate (.sp .tmem) 1 (tmemAt a r q) = some (.cell t.1 r (a + q)) := by
  have e1 : tmemAt a r q = r * 2 ^ 16 + (a + q) := by unfold tmemAt; omega
  have e2 : tmemLane (r * 2 ^ 16 + (a + q)) = r := by unfold tmemLane; omega
  have e3 : tmemCol (r * 2 ^ 16 + (a + q)) = a + q := by unfold tmemCol; omega
  rw [e1]
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _
  simp only [Vars.locateIn, e2, e3]
  rw [ite_eq_left (by unfold tmemLanes tmemCols; omega)]

theorem prod_half (s i u a acc) : (prodOf s i u a acc).m / 2 = 128 ∧ (prodOf s i u a acc).n / 2 = 64 := by simp [prodOf]

theorem prod_cells {σ : Side Loc} {c' : Nat} (hσ : ∀ r q, σ.tm (.cell t.1 r q) = some (.cell c' r q)) {s i u a : Nat} (ha : a < 2) (acc : Bool) (j : Nat) : (env k d t).mmaCells (prodOf s i u a acc) σ.tm 2 j = some (accFp c' a) := by
  have e : (prodOf s i u a acc).cells 2 j = (List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q) := by
    unfold Mma.cells
    have : ∀ l, (prodOf s i u a acc).on j l = true := fun l => by simp [Mma.on, prodOf]
    simp only [this, List.filter_true]
    rw [show (prodOf s i u a acc).n = 128 from rfl, (prod_half s i u a acc).1]
  unfold Env.mmaCells accFp
  rw [e]
  refine mapM_all fun p hp => ?_
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hr hq
  have ed : (prodOf s i u a acc).dAt r q 2 = (r, q) := rfl
  change ((env k d t).locate (.sp .tmem) 1 (tmemAt (128 * a) ((prodOf s i u a acc).dAt r q 2).1 ((prodOf s i u a acc).dAt r q 2).2)).bind σ.tm = _
  rw [ed, tmem_at hr (by omega), Option.bind_some, hσ]

theorem scale_reads {σ : Side Loc} {c' : Nat} (hσ : ∀ r q, σ.tm (.cell t.1 r q) = some (.cell c' r q)) :
    (((List.range 128).map fun r => tmemAt 260 r (r / 32)).mapM ((env k d t).locate (.sp .tmem) 1)).bind (·.mapM σ.tm) = some (scaleA c') ∧
      (((List.range 4).flatMap fun p => (List.range 128).map fun j => tmemAt 256 (32 * p + j % 32) (j / 32)).mapM ((env k d t).locate (.sp .tmem) 1)).bind (·.mapM σ.tm) = some (scaleB c') := by
  constructor
  · have : (List.range 128).mapM (((env k d t).locate (.sp .tmem) 1) ∘ fun r => tmemAt 260 r (r / 32)) = some ((List.range 128).map fun r => Loc.cell t.1 r (260 + r / 32)) :=
      mapM_all fun r hr => tmem_at (List.mem_range.1 hr) (by have := List.mem_range.1 hr; omega)
    rw [List.mapM_map, this, Option.bind_some, List.mapM_map, scaleA]
    exact mapM_all fun r _ => hσ _ _
  · have e {α : Type} (f : Nat → Nat → α) : ((List.range 4).flatMap fun p => (List.range 128).map fun j => f (32 * p + j % 32) (j / 32)) = ((List.range 4).flatMap fun p => (List.range 128).map fun j => (32 * p + j % 32, j / 32)).map fun z => f z.1 z.2 := by
      rw [List.map_flatMap]; simp only [List.map_map]; rfl
    let zs := (List.range 4).flatMap fun p => (List.range 128).map fun j => (32 * p + j % 32, j / 32)
    have : zs.mapM (((env k d t).locate (.sp .tmem) 1) ∘ fun z => tmemAt 256 z.1 z.2) = some (zs.map fun z => Loc.cell t.1 z.1 (256 + z.2)) := mapM_all fun z hz => by
      obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      rw [List.mem_range] at hp hj
      exact tmem_at (by simp only; omega) (by simp only; omega)
    rw [e (tmemAt 256), List.mapM_map, this, Option.bind_some, List.mapM_map, scaleB, e fun r q => Loc.cell c' r (256 + q)]
    exact mapM_all fun r _ => hσ _ _

theorem prod_reads (h : Setup k d) {s0 s1 : Side Loc} (h0 : ∀ o < 213820, s0.sh (adr t.1 o) = some (.cluster, adr (ld t.1) o)) (h1 : ∀ o < 213820, s1.sh (adr t.1 o) = some (.cluster, adr (ld t.1 + 1) o))
    {j c' : Nat} {σ : Side Loc} (hj : ([s0, s1] : List (Side Loc))[j]? = some σ) (hc : ld c' = ld t.1) (hsh : ∀ o < 213820, σ.sh (adr t.1 o) = some (.cluster, adr c' o)) (hσ : ∀ r q, σ.tm (.cell t.1 r q) = some (.cell c' r q))
    {s i u a : Nat} (hs : s < 8) (hi : i < 4) (ha : a < 2) (acc : Bool) : ∃ A B0 B1 : Fp, (env k d t).mmaReads (prodOf s i u a acc) [s0, s1] j =
      some ((A, .src) :: [(B0, .src), (B1, .src)] ++ (if acc then [(accFp c' a, .acc)] else []) ++ [(scaleA c', .tmem), (scaleB c', .tmem)]) ∧
      ((∀ r < 128, ∀ x < 32, A[32 * r + x]? = some (sm c' (wtAt s + Mat.weights.spot r (32 * i + x) 0))) ∧ (∀ r < 64, ∀ x < 32, B0[32 * r + x]? = some (sm (ld t.1) (tokAt s + Mat.tokens.spot r (32 * i + x) 0))) ∧ ∀ r < 64, ∀ x < 32, B1[32 * r + x]? = some (sm (ld t.1 + 1) (tokAt s + Mat.tokens.spot r (32 * i + x) 0))) ∧
      (A ≠ [] ∧ ∀ l ∈ A, ∃ o, l = sm c' o ∧ wtAt s ≤ o ∧ o < wtAt s + 16384) ∧ (B0 ≠ [] ∧ ∀ l ∈ B0, ∃ o, l = sm (ld t.1) o ∧ tokAt s ≤ o ∧ o < tokAt s + 8192) ∧ (B1 ≠ [] ∧ ∀ l ∈ B1, ∃ o, l = sm (ld t.1 + 1) o ∧ tokAt s ≤ o ∧ o < tokAt s + 8192) := by
  obtain ⟨d0, d1⟩ := desc_eq s hs i hi
  have ew : wtAt s = 73728 + 16384 * s := rfl
  have et : tokAt s = 8192 + 8192 * s := rfl
  obtain ⟨A, hA, nA, mA, pA⟩ := shared_read h hc hsh (st := 16 * (4672 + 1024 * s + 2 * i)) (O := wtAt s) (R := 128) (by decide) (by omega) (by omega) (by omega) (by omega) .weights (.inr rfl)
  obtain ⟨B0, hB0, nB0, mB0, pB0⟩ := shared_read h (c' := ld t.1) (by unfold ld; omega) h0 (st := 16 * (576 + 512 * s + 2 * i)) (O := tokAt s) (R := 64) (by decide) (by omega) (by omega) (by omega) (by omega) .tokens (.inl rfl)
  obtain ⟨B1, hB1, nB1, mB1, pB1⟩ := shared_read h (c' := ld t.1 + 1) (by unfold ld; omega) h1 (st := 16 * (576 + 512 * s + 2 * i)) (O := tokAt s) (R := 64) (by decide) (by omega) (by omega) (by omega) (by omega) .tokens (.inl rfl)
  rw [show 16 * (4672 + 1024 * s + 2 * i) % 128 = 32 * i by omega] at pA
  rw [show 16 * (576 + 512 * s + 2 * i) % 128 = 32 * i by omega] at pB0 pB1
  refine ⟨A, B0, B1, ?_, ⟨pA, pB0, pB1⟩, ⟨nA, mA⟩, ⟨nB0, mB0⟩, ⟨nB1, mB1⟩⟩
  obtain ⟨q1, q2⟩ := scale_reads (k := k) (d := d) hσ
  have hcells := prod_cells (k := k) (d := d) (t := t) hσ (s := s) (i := i) (u := u) ha acc j
  have hne : (accFp c' a).isEmpty = false := List.isEmpty_eq_false_iff.2 (acc_ne _ _)
  have w (c : Side Loc) (dv st m : Nat) (hd : Desc.of dv = some ⟨st, 0, 1024, 0, 128⟩) {fp : Fp} (hf : (((List.range m).flatMap fun r => ((List.range (MmaKind.mxf8f6f4.k * MmaKind.mxf8f6f4.bits / 8 / MmaKind.mxf8f6f4.bytes)).filter fun z => z * MmaKind.mxf8f6f4.bytes % 16 * MmaKind.mxf8f6f4.bits < 16 * MmaKind.mxf8f6f4.width 0).flatMap fun z => (List.range MmaKind.mxf8f6f4.bytes).map fun j =>
      (env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false MmaKind.mxf8f6f4.bytes r z + j).mapM fun a => (c.sh a).bind fun p => (env k d t).locate p.1 1 p.2) = some fp) : opFp (env k d t) .mxf8f6f4 c dv false m 0 = some fp := by
    unfold opFp; rw [hd, Option.bind_some]; exact hf
  exact reads_of (x := prodOf s i u a acc) hj rfl rfl (by rw [(prod_half s i u a acc).1]; exact w _ _ _ _ d0 hA) (by rw [(prod_half s i u a acc).2]; exact w _ _ _ _ d1 hB0) (by rw [(prod_half s i u a acc).2]; exact w _ _ _ _ d1 hB1) hcells hne (by rw [(prod_half s i u a acc).1]; exact q1) q2

end
end Lachesis.MoeGemmSecond
