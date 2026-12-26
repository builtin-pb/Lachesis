import Kernels.SparseScores.RulesSeg
import Kernels.SparseScores.RulesMeet

/-! # The products, and the copies of scales into Tensor Memory -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

/-- The upper half of the descriptors: rows of 128 bytes, eight of them 1,024 bytes apart, swizzled. -/
def hiDesc : Nat := 1073758272
/-- The four instruction descriptors, by the byte of a cell that holds the scales. -/
def iDesc (u : Nat) : Nat := [144703488, 681574416, 1218445344, 1755316272].getD u 0

/-- The product of 32 of the 128 numbers of the queries in stage `sq` with the `g`-th 128 keys in stage `sk`, the `i`-th 32. -/
def prodOf (sq sk g i : Nat) (acc : Bool) : Mma :=
  { kind := .mxf8f6f4, aTmem := false, d := 128 * g, a := (3136 + 3072 * sk + 1024 * g + 2 * i) + 2 ^ 32 * hiDesc, b := (64 + 1024 * sq + 2 * i) + 2 ^ 32 * hiDesc,
    dtype := 1, atype := 0, btype := 0, transA := false, transB := false, n := 128, m := 128, sat := false, accumulate := acc, masks := [], scales := some ⟨396 + 12 * sk + 4 * g, 384 + 4 * sq, 1, i, i⟩ }

deriving instance DecidableEq for IDesc, Desc

theorem scaled_eq : ∀ u < 4, IDesc.scaled (iDesc u) = some (⟨1, 0, 0, false, false, 128, 128, false⟩, 1, u, u) := by decide +kernel
theorem prod_ok : ∀ sq < 3, ∀ sk < 3, ∀ g < 3, ∀ i < 4, ∀ acc, (prodOf sq sk g i acc).ok 1 = true := by decide +kernel
theorem prod_arith (sq sk g i acc) : ((prodOf sq sk g i acc).arith Env.b300).isSome = true := by
  have : ((prodOf 0 0 0 0 false).arith Env.b300).isSome = true := by decide +kernel
  exact this
theorem desc_a : ∀ sk < 3, ∀ g < 3, ∀ i < 4, Desc.of ((3136 + 3072 * sk + 1024 * g + 2 * i) + 2 ^ 32 * hiDesc) = some ⟨16 * (3136 + 3072 * sk + 1024 * g + 2 * i), 0, 1024, 0, 128⟩ := by decide +kernel
theorem desc_b : ∀ sq < 3, ∀ i < 4, Desc.of ((64 + 1024 * sq + 2 * i) + 2 ^ 32 * hiDesc) = some ⟨16 * (64 + 1024 * sq + 2 * i), 0, 1024, 0, 128⟩ := by decide +kernel

/-- The upper half of a scale's descriptor. -/
def cpHi : Nat := 70403103916032
theorem sfq_desc {s : Nat} (hs : s < 3) : Desc.of (12352 + 32 * s + cpHi) = some ⟨16 * (12352 + 32 * s), 0, 128, 0, 0⟩ := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  all_goals decide +kernel
theorem sfk_desc {s a : Nat} (hs : s < 3) (ha : a < 3) : Desc.of (12448 + 96 * s + 32 * a + cpHi) = some ⟨16 * (12448 + 96 * s + 32 * a), 0, 128, 0, 0⟩ := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  all_goals obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals decide +kernel

/-- The cells that a product writes. -/
def accFp (c g : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 128).map fun q => .cell c r (128 * g + q)
theorem mem_acc {c a : Nat} {l : Loc} : l ∈ accFp c a ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * a + q) := by
  simp only [accFp, List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, q, hq, rfl⟩; exact ⟨r, hr, q, hq, rfl⟩
  · rintro ⟨r, hr, q, hq, rfl⟩; exact ⟨r, hr, q, hq, rfl⟩
theorem acc_ne (c a : Nat) : accFp c a ≠ [] := fun e => by
  have := (mem_acc (c := c) (a := a) (l := .cell c 0 (128 * a + 0))).2 ⟨0, by decide, 0, by decide, rfl⟩
  rw [e] at this; cases this
attribute [irreducible] accFp
theorem scaleA_ne (c sk g : Nat) : scaleA c sk g ≠ [] := by unfold scaleA; exact List.ne_nil_of_mem (List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩)
theorem scaleB_ne (c sq : Nat) : scaleB c sq ≠ [] := by unfold scaleB; exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨0, List.mem_range.2 (by decide), List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩⟩)

theorem mapM_some' {α : Type} : ∀ l : List α, l.mapM some = some l
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_some' l]; rfl

/-- A shared operand's bytes, as `Env.mmaReads` has them. -/
def opFp (env : Env Reg Loc) (kd : MmaKind) (d : Nat) (tr : Bool) (m code : Nat) : Option Fp := (Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
  ((List.range (kd.k * kd.bits / 8 / kd.bytes)).filter fun z => z * kd.bytes % 16 * kd.bits < 16 * kd.width code).flatMap fun z => (List.range kd.bytes).map fun j => env.window + dc.address tr kd.bytes r z + j).mapM fun a => env.locate (.sp .shared) 1 a

theorem reads_of {env : Env Reg Loc} {x : Mma} {A B D SA SB : Fp} {sc : Scales} (ht : x.aTmem = false) (hsc : x.scales = some sc)
    (hA : opFp env x.kind x.a x.transA x.m x.atype = some A) (hB : opFp env x.kind x.b x.transB x.n x.btype = some B)
    (hD : env.mmaCells x some 1 0 = some D) (hne : D.isEmpty = false) (hSA : (((List.range x.m).map fun r => tmemAt sc.a r (r / 32)).mapM (env.locate (.sp .tmem) 1)) = some SA)
    (hSB : (((List.range 4).flatMap fun p => (List.range x.n).map fun j => tmemAt sc.b (32 * p + j % 32) (j / 32)).mapM (env.locate (.sp .tmem) 1)) = some SB) :
    env.mmaReads x [.own] 0 = some ((A, .src) :: [(B, .src)] ++ (if x.accumulate then [(D, .acc)] else []) ++ [(SA, .tmem), (SB, .tmem)]) := by
  unfold opFp at hA hB
  unfold Env.mmaReads
  simp only [List.getElem?_cons_zero, ht, hsc, Option.bind_eq_bind, Option.bind_some, List.length_singleton, Nat.div_one, Bool.false_eq_true, ↓reduceIte, hA, Option.map_some, List.mapM_cons, List.mapM_nil, hB, Option.pure_def, hD, hne, hSA, hSB, mapM_some']
  cases x.accumulate <;> rfl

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

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m ph q mm : Nat} {b : Regs} {F : List Entry}

/-- What a product reads of a matrix in shared memory. -/
theorem shared_read (h : Setup k d) (t : Thread k) {dv st O : Nat} (hd : Desc.of dv = some ⟨st, 0, 1024, 0, 128⟩) (hst : st / 128 * 128 = 1024 + O) (h96 : st % 128 ≤ 96 ∧ st % 16 = 0) (hO : O + 16384 ≤ 203776) :
    ∃ fp : Fp, opFp (env k d t) .mxf8f6f4 dv false 128 0 = some fp ∧ fp ≠ [] ∧ ∀ l ∈ fp, ∃ o, l = sm t.1 o ∧ O ≤ o ∧ o < O + 16384 := by
  have e1 : ((List.range (MmaKind.mxf8f6f4.k * MmaKind.mxf8f6f4.bits / 8 / MmaKind.mxf8f6f4.bytes)).filter fun z => z * MmaKind.mxf8f6f4.bytes % 16 * MmaKind.mxf8f6f4.bits < 16 * MmaKind.mxf8f6f4.width 0) = List.range 32 := by decide +kernel
  unfold opFp
  rw [hd, Option.bind_some, e1, show MmaKind.mxf8f6f4.bytes = 1 from rfl, show List.range 1 = [0] from rfl]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  have mem (a : Nat) (ha : a ∈ (List.range 128).flatMap fun r => (List.range 32).flatMap fun q => [(env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q]) :
      ∃ o, O ≤ o ∧ o < O + 16384 ∧ (env k d t).locate (.sp .shared) 1 a = some (sm t.1 o) := by
    obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
    obtain rfl := List.mem_singleton.1 ha
    have hr := List.mem_range.1 hr; have hq := List.mem_range.1 hq
    obtain ⟨u, hu, e⟩ := address_row (st := st) (r := r) hq (by omega) h96.2
    refine ⟨O + 128 * r + u, by omega, by omega, ?_⟩
    have e2 : (env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q = adr (O + 128 * r + u) := by rw [e, h.window t, adr_eq]; omega
    rw [e2]
    exact h.own t (.inl rfl) (by change _ < 203776; omega) (Nat.mod_one _) (Nat.mod_one _)
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (f := fun a => (env k d t).locate (.sp .shared) 1 a) fun a ha => by obtain ⟨o, -, -, e⟩ := mem a ha; rw [e]; rfl)
  refine ⟨fp, hfp, fun e => ?_, fun l hl => ?_⟩
  · have := (Front.mapM_getElem? hfp).1
    rw [e, List.length_nil] at this
    have hm : (env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 0 0 ∈ (List.range 128).flatMap fun r => (List.range 32).flatMap fun q => [(env k d t).window + (⟨st, 0, 1024, 0, 128⟩ : Desc).address false 1 r q] :=
      List.mem_flatMap.2 ⟨0, by simp, List.mem_flatMap.2 ⟨0, by simp, by simp⟩⟩
    rw [List.length_eq_zero_iff.1 this.symm] at hm; cases hm
  · obtain ⟨a, ha, hl⟩ := mapM_mem hfp l hl
    obtain ⟨o, h1, h2, e⟩ := mem a ha
    rw [e] at hl; cases hl; exact ⟨o, rfl, h1, h2⟩

theorem tmem_from {a r c : Nat} (hr : r < 128) (hc : a + c < 512) : (env k d t).locate (.sp .tmem) 1 (tmemAt a r c) = some (.cell t.1 r (a + c)) := by
  rw [show tmemAt a r c = r * 2 ^ 16 + (a + c) by unfold tmemAt; omega]; exact tmem_at hr hc

theorem prod_cells {sq sk g i : Nat} (hg : g < 3) (acc : Bool) : (env k d t).mmaCells (prodOf sq sk g i acc) some 1 0 = some (accFp t.1 g) := by
  have e : (prodOf sq sk g i acc).cells 1 0 = (List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q) := by
    unfold Mma.cells
    have : ∀ l, (prodOf sq sk g i acc).on 0 l = true := fun l => by simp [Mma.on, prodOf]
    simp only [this, List.filter_true]
    rw [show (prodOf sq sk g i acc).n = 128 from rfl, show (prodOf sq sk g i acc).m / 1 = 128 from Nat.div_one _]
  unfold Env.mmaCells
  rw [e, accFp, show ((List.range 128).flatMap fun r => (List.range 128).map fun q => Loc.cell t.1 r (128 * g + q)) = ((List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q)).map fun p => Loc.cell t.1 p.1 (128 * g + p.2) by simp only [List.map_flatMap, List.map_map]; rfl]
  refine mapM_all fun p hp => ?_
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hr hq
  change ((env k d t).locate (.sp .tmem) 1 (tmemAt (128 * g) r q)).bind some = _
  rw [tmem_from hr (by omega)]; rfl

theorem scale_reads {sq sk g : Nat} (hs : sq < 3 ∧ sk < 3 ∧ g < 3) :
    (((List.range 128).map fun r => tmemAt (396 + 12 * sk + 4 * g) r (r / 32)).mapM ((env k d t).locate (.sp .tmem) 1)) = some (scaleA t.1 sk g) ∧
      (((List.range 4).flatMap fun p => (List.range 128).map fun j => tmemAt (384 + 4 * sq) (32 * p + j % 32) (j / 32)).mapM ((env k d t).locate (.sp .tmem) 1)) = some (scaleB t.1 sq) := by
  constructor
  · rw [List.mapM_map, scaleA]
    exact mapM_all fun r hr => tmem_from (List.mem_range.1 hr) (by have := List.mem_range.1 hr; omega)
  · have e {α : Type} (f : Nat → Nat → α) : ((List.range 4).flatMap fun p => (List.range 128).map fun j => f (32 * p + j % 32) (j / 32)) = ((List.range 4).flatMap fun p => (List.range 128).map fun j => (32 * p + j % 32, j / 32)).map fun z => f z.1 z.2 := by
      rw [List.map_flatMap]; simp only [List.map_map]; rfl
    rw [e (tmemAt (384 + 4 * sq)), List.mapM_map, scaleB, e fun r q => Loc.cell t.1 r (384 + 4 * sq + q)]
    refine mapM_all fun z hz => ?_
    obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
    rw [List.mem_range] at hp hj
    exact tmem_from (by simp only; omega) (by simp only; omega)

theorem prod_reads (h : Setup k d) (t : Thread k) {sq sk g i : Nat} (hs : sq < 3 ∧ sk < 3 ∧ g < 3 ∧ i < 4) (acc : Bool) : ∃ A B : Fp, (env k d t).mmaReads (prodOf sq sk g i acc) [.own] 0 =
      some ((A, .src) :: [(B, .src)] ++ (if acc then [(accFp t.1 g, .acc)] else []) ++ [(scaleA t.1 sk g, .tmem), (scaleB t.1 sq, .tmem)]) ∧
      (A ≠ [] ∧ ∀ l ∈ A, ∃ o, l = sm t.1 o ∧ kvAt sk + 16384 * g ≤ o ∧ o < kvAt sk + 16384 * g + 16384) ∧ (B ≠ [] ∧ ∀ l ∈ B, ∃ o, l = sm t.1 o ∧ qAt sq ≤ o ∧ o < qAt sq + 16384) := by
  have ew : kvAt sk = 49152 + 49152 * sk := rfl
  have et : qAt sq = 16384 * sq := rfl
  obtain ⟨A, hA, nA⟩ := shared_read h t (O := kvAt sk + 16384 * g) (desc_a sk hs.2.1 g hs.2.2.1 i hs.2.2.2) (by omega) (by omega) (by omega)
  obtain ⟨B, hB, nB⟩ := shared_read h t (O := qAt sq) (desc_b sq hs.1 i hs.2.2.2) (by omega) (by omega) (by omega)
  obtain ⟨q1, q2⟩ := scale_reads (k := k) (d := d) (t := t) (sq := sq) (sk := sk) (g := g) ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hcells := prod_cells (k := k) (d := d) (t := t) (sq := sq) (sk := sk) (i := i) hs.2.2.1 acc
  exact ⟨A, B, reads_of (x := prodOf sq sk g i acc) rfl rfl hA hB hcells (List.isEmpty_eq_false_iff.2 (acc_ne _ _)) q1 q2, nA, nB⟩

theorem unit_of {c sq sk g : Nat} {acc : Bool} {A B : Fp} {f : Nat → Val} {n : Nat} (hA : A ≠ [] ∧ ∀ l ∈ A, ∃ o, l = sm c o ∧ kvAt sk + 16384 * g ≤ o ∧ o < kvAt sk + 16384 * g + 16384) (hB : B ≠ [] ∧ ∀ l ∈ B, ∃ o, l = sm c o ∧ qAt sq ≤ o ∧ o < qAt sq + 16384) :
    MmaUnit c sq sk g acc ((((A, AsyncOperand.src) :: [(B, AsyncOperand.src)] ++ (if acc then [(accFp c g, AsyncOperand.acc)] else []) ++ [(scaleA c sk g, AsyncOperand.tmem), (scaleB c sq, AsyncOperand.tmem)] : List (Fp × AsyncOperand)).zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (f j)⟩ : Access Loc Nat .unit))) ++ [⟨accFp c g, .write .weak n⟩]) := by
  have nA := scaleA_ne c sk g
  have nB := scaleB_ne c sq
  refine ⟨_, _, _, rfl, acc_ne _ _, fun l => mem_acc, ?_⟩
  intro x hx
  obtain ⟨⟨⟨fp, op⟩, j⟩, hz, rfl⟩ := List.mem_map.1 hx
  have hm := List.fst_mem_of_mem_zipIdx hz
  refine ⟨op, f j, rfl, ?_⟩
  dsimp only
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hA.1, .inl ⟨rfl, fun l hl => let ⟨o, h1, h2⟩ := hA.2 l hl; ⟨o, h1, .inr h2⟩⟩⟩
  · exact ⟨hB.1, .inl ⟨rfl, fun l hl => let ⟨o, h1, h2⟩ := hB.2 l hl; ⟨o, h1, .inl h2⟩⟩⟩
  · cases acc with
    | false => simp at hm
    | true =>
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨acc_ne _ _, .inr (.inl ⟨rfl, rfl, fun _ => Iff.rfl⟩)⟩
  · exact ⟨nA, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
  · exact ⟨nB, .inr (.inr ⟨rfl, .inr rfl⟩)⟩

theorem Go.mma (h : Setup k d) {D0 i g g' sq sk sq' sk' A B I e : Nat} {acc : Bool} {dd aa bb ii en sa sb : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .mma .mxf8f6f4 dd 0 aa none bb ii [] (some ((sa, 0), sb, 0)) en)) (hm : mm = m)
    (hd : opd 0 b dd = some D0) (hD0 : D0 % 2 ^ 32 = 128 * g) (hA : opd 0 b aa = some A) (hB : opd 0 b bb = some B) (hI : opd 0 b ii = some I) (he : opd 0 b en = some e)
    (hsa : opd 0 b sa = some (396 + 12 * sk + 4 * g)) (hsb : opd 0 b sb = some (384 + 4 * sq)) (eA : A = (3136 + 3072 * sk + 1024 * g + 2 * i) + 2 ^ 32 * hiDesc) (eB : B = (64 + 1024 * sq + 2 * i) + 2 ^ 32 * hiDesc) (hs : sq < 3 ∧ sk < 3 ∧ g < 3 ∧ i < 4) (eI : I = iDesc i)
    (e1 : sq' = sq) (e2 : sk' = sk) (e3 : g' = g) (e4 : acc = (e != 0)) (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .mma sq' sk' g' acc⟩ :: F) := by
  subst e1 e2 e3 e4 eA eB eI
  obtain ⟨X, Y, hR, nX, nY⟩ := prod_reads (d := d) h t hs (e != 0)
  have hD := prod_cells (k := k) (d := d) (t := t) (sq := sq') (sk := sk') (i := i) hs.2.2.1 (e != 0)
  have harch : (env k d t).arch = Env.b300 := h.host.arch
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (prod_arith sq' sk' g' i (e != 0))
  have t0 (y : Nat) (hy : y < 2 ^ 32) : tmemAt y 0 0 = y := by unfold tmemAt; omega
  have hx (s : State) (hs' : At s pc m b) : (env k d t).mmaOf s .mxf8f6f4 dd 0 aa none bb ii [] (some ((sa, 0), sb, 0)) en = some (prodOf sq' sk' g' i (e != 0)) := by
    simp only [Env.mmaOf, hs'.kn.opd (h.text t) hd, hs'.kn.opd (h.text t) hA, hs'.kn.opd (h.text t) hB, hs'.kn.opd (h.text t) hI, hs'.kn.opd (h.text t) he, hs'.kn.opd (h.text t) hsa, hs'.kn.opd (h.text t) hsb, scaled_eq i hs.2.2.2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil,
      show tmemAt D0 0 0 = 128 * g' by unfold tmemAt; omega, t0 (396 + 12 * sk' + 4 * g') (by omega), t0 (384 + 4 * sq') (by omega)]
    rfl
  have hne : (accFp t.1 g').isEmpty = false := List.isEmpty_eq_false_iff.2 (acc_ne _ _)
  have key (s : State) (hs' : At s pc m b) (told : Told) (pick : Pick) : ∃ w, Instr.step (env k d t) s told pick (.mma .mxf8f6f4 dd 0 aa none bb ii [] (some ((sa, 0), sb, 0)) en) = some (⟨[[.issue (.mma (128 * g') (128, 128))]],
      [(((X, AsyncOperand.src) :: [(Y, AsyncOperand.src)] ++ (if (e != 0) = true then [(accFp t.1 g', AsyncOperand.acc)] else []) ++ [(scaleA t.1 sk' g', AsyncOperand.tmem), (scaleB t.1 sq', AsyncOperand.tmem)] : List (Fp × AsyncOperand)).zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (told.unit 0 j)⟩ : Access Loc Nat .unit))) ++ [⟨accFp t.1 g', .write .weak w⟩]]⟩, s.adv) := by
    let RL : List (Fp × AsyncOperand) := (X, AsyncOperand.src) :: [(Y, AsyncOperand.src)] ++ (if (e != 0) = true then [(accFp t.1 g', AsyncOperand.acc)] else []) ++ [(scaleA t.1 sk' g', AsyncOperand.tmem), (scaleB t.1 sq', AsyncOperand.tmem)]
    refine ⟨(((prodOf sq' sk' g' i (e != 0)).outs f ((List.range RL.length).map (told.unit 0)) 1 0).zipIdx.map fun (e, i) => e.getD (pick.num (Nat.pair 0 i)) % 2 ^ 32).foldr (fun w acc => w + 2 ^ 32 * acc) 0, ?_⟩
    simp only [Instr.step, hx s hs', sides_eq h, harch, hf, hR, hD, Option.bind_eq_bind, Option.bind_some, List.length_singleton, show (guard ((prodOf sq' sk' g' i (e != 0)).ok 1 = true) : Option Unit) = some () from ite_eq_left (prod_ok _ hs.1 _ hs.2.1 _ hs.2.2.1 _ hs.2.2.2 _), show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil,
      show ([Side.own] : List (Side Loc))[0]? = some Side.own from rfl, show (Side.own : Side Loc).tm = some from rfl, hne, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine .one h hp hc hm rfl (fun s hs' => let ⟨_, e⟩ := key s hs' .all .all; ⟨.all, .all, _, _, e⟩) fun s r z hs' ⟨told, pick, hr⟩ => ?_
  obtain ⟨w, hw⟩ := key s hs' told pick
  cases hw.symm.trans hr
  exact ⟨.mma (unit_of nX nY), _, hs'.next, cont⟩

/-! ## The copies of scales -/

abbrev words : List (Nat × Nat) := (List.range 32).flatMap fun r => (List.range 4).map (r, ·)
theorem mem_words {p : Nat × Nat} (hp : p ∈ words) : p.1 < 32 ∧ p.2 < 4 := by
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  exact ⟨List.mem_range.1 hr, List.mem_range.1 hj⟩

def cpUnits (env : Env Reg Loc) (dc : Desc) (a : Nat) (x : (Side Loc × Nat) × Val) : Option (List (Access Loc Nat .unit)) :=
  ((words.mapM fun p => (x.1.1.sh (env.window + dc.address false 4 p.1 p.2)).bind fun z => env.bytes z.1 4 4 z.2).map List.flatten).bind fun ls =>
    ((words.map fun p => tmemAt a (32 * x.1.2 + p.1) p.2).mapM (env.locate (.sp .tmem) 1)).bind fun u => (u.mapM x.1.1.tm).bind fun cs => some [⟨ls, .read .weak (.feed .src) x.2⟩, ⟨cs, .copy 0⟩]

theorem Go.cp (h : Setup k d) {o o' col col' st V : Nat} {dd ss : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .tcCp .s32x128b dd 0 ss)) (hm : mm = m) (hd : opd 0 b dd = some col) (hv : opd 0 b ss = some V)
    (hdc : Desc.of V = some ⟨st, 0, 128, 0, 0⟩) (hst : st = 1024 + o) (ho : o + 512 ≤ 203776 ∧ o % 4 = 0) (hcol : col + 4 ≤ 512 ∧ col % 4 = 0) (e1 : o' = o) (e2 : col' = col)
    (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .cp o' col'⟩ :: F) := by
  subst e1 e2
  have e0 : tmemAt col' 0 0 = col' := by unfold tmemAt; omega
  have hsh : ∀ a, (Side.own : Side Loc).sh a = some (.sp .shared, a) := fun _ => rfl
  have hr : words.mapM (fun p => ((Side.own : Side Loc).sh ((env k d t).window + (⟨st, 0, 128, 0, 0⟩ : Desc).address false 4 p.1 p.2)).bind fun z => (env k d t).bytes z.1 4 4 z.2) = some (words.map fun p => by_ t.1 (o' + 16 * p.1 + 4 * p.2) 4) := mapM_all fun p hp => by
    obtain ⟨h1, h2⟩ := mem_words hp
    have e : (⟨st, 0, 128, 0, 0⟩ : Desc).address false 4 p.1 p.2 = 1024 + (o' + 16 * p.1 + 4 * p.2) := by
      change st + 128 * (p.1 / 8) + 16 * (p.1 % 8) + 0 * (4 * p.2 / 16) + 4 * p.2 % 16 = _; omega
    rw [hsh, Option.bind_some, e, h.window t, Nat.zero_add, ← adr_eq, by_]
    exact h.bytesOwn t (.inl rfl) (by change _ ≤ 203776; omega) (by decide) (by omega) (by decide)
  have hw (q : Nat) (hq : q < 4) : (words.map fun p => tmemAt col' (32 * q + p.1) p.2).mapM ((env k d t).locate (.sp .tmem) 1) = some (words.map fun p => Loc.cell t.1 (32 * q + p.1) (col' + p.2)) := by
    rw [List.mapM_map]
    exact mapM_all fun p hp => by
      obtain ⟨h1, h2⟩ := mem_words hp
      exact tmem_from (by omega) (by omega)
  let S : Fp := (words.map fun p => by_ t.1 (o' + 16 * p.1 + 4 * p.2) 4).flatten
  have f (q : Nat) (hq : q < 4) (v : Val) : cpUnits (env k d t) ⟨st, 0, 128, 0, 0⟩ col' ((Side.own, q), v) = some (cpUnit t.1 col' q v S) := by
    unfold cpUnits
    rw [hr, Option.map_some, Option.bind_some, hw q hq, Option.bind_some, show (Side.own : Side Loc).tm = some from rfl, mapM_some', Option.bind_some]
    rfl
  have hS : S ≠ [] ∧ ∀ l ∈ S, l ∈ by_ t.1 o' 512 := by
    constructor
    · exact List.ne_nil_of_mem (a := sm t.1 o') (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨(0, 0), by decide, rfl⟩, mem_by.2 ⟨o', rfl, by simp only; omega, by simp only; omega⟩⟩)
    · intro l hl
      obtain ⟨fp, hfp, hl⟩ := List.mem_flatten.1 hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hfp
      obtain ⟨h1, h2⟩ := mem_words hp
      obtain ⟨q, rfl, h3, h4⟩ := mem_by.1 hl
      exact mem_by.2 ⟨q, rfl, by omega, by omega⟩
  have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.tcCp .s32x128b dd 0 ss) = some (⟨[[cpUnit t.1 col' 0 (told.unit 0 0) S, cpUnit t.1 col' 1 (told.unit 1 0) S, cpUnit t.1 col' 2 (told.unit 2 0) S, cpUnit t.1 col' 3 (told.unit 3 0) S].map fun _ => .issue (.tcCp true)],
      [cpUnit t.1 col' 0 (told.unit 0 0) S, cpUnit t.1 col' 1 (told.unit 1 0) S, cpUnit t.1 col' 2 (told.unit 2 0) S, cpUnit t.1 col' 3 (told.unit 3 0) S]⟩, s.adv) := fun s hs told pick => by
    have hU : Instr.step (env k d t) s told pick (.tcCp .s32x128b dd 0 ss) = (s.val (env k d t) dd).bind fun D => (s.val (env k d t) ss).bind fun V => (Desc.of V).bind fun dc =>
        (guard (tmemCol (tmemAt D 0 0) % 4 = 0) : Option Unit).bind fun _ => ((env k d t).sides.bind fun ss =>
        ((ss.flatMap fun c => CpShape.s32x128b.copies.map (c, ·)).zipIdx).mapM fun x => cpUnits (env k d t) dc (tmemAt D 0 0) (x.1, told.unit x.2 0)).bind fun us => some (⟨[us.map fun _ => .issue (.tcCp true)], us⟩, s.adv) := by
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_assoc]; rfl
    have hg : (guard (tmemCol (tmemAt col' 0 0) % 4 = 0) : Option Unit) = some () := ite_eq_left (by unfold tmemAt tmemCol; omega)
    rw [hU, hs.kn.opd (h.text t) hd, Option.bind_some, hs.kn.opd (h.text t) hv, Option.bind_some, hdc, Option.bind_some, hg, Option.bind_some, sides_eq h, Option.bind_some,
      show (([Side.own].flatMap fun c => CpShape.s32x128b.copies.map (c, ·)).zipIdx) = [((Side.own, 0), 0), ((Side.own, 1), 1), ((Side.own, 2), 2), ((Side.own, 3), 3)] from rfl, e0]
    simp only [List.mapM_cons, List.mapM_nil, f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine .one h hp hc hm rfl (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  cases (key s hs told pick).symm.trans hr
  refine ⟨.cp (us := [_, _, _, _]) rfl fun q hq => ?_, _, hs.next, cont⟩
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals exact ⟨_, S, rfl, hS⟩

end
end Lachesis.SparseScores.Pf.Trip
