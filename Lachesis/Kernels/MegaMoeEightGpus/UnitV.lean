import Kernels.MegaMoeEightGpus.UTab
import Kernels.MegaMoeEightGpus.Quiet
import Kernels.MegaMoeEightGpus.Inst
import Kernels.MegaMoeEightGpus.Tm
import Kernels.MegaMoeEightGpus.Commit

/-! # The matrix unit's lines have their step -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls}

/-- A place in the window of a block of the pair, by the leader's or the other's rank. -/
theorem side_sh (h : Setup k C) (t : Thread k) {q i : Nat} (hq : 1024 ≤ q ∧ q < 1024 + smBytes) (hi : i < 2) :
    ((env k t).mapa ((env k t).window + q) (Lachesis.route true (t.1.val % 2) i)).map (.cluster, ·) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024)) := by
  have hsm : smBytes = 229764 := rfl
  have hr : Lachesis.route true (t.1.val % 2) i = i := by unfold Lachesis.route; rw [ite_eq_left rfl]; omega
  rw [hr, h.window t, h.mapa t (c := t.1.val) (x := q) (by omega) hi, Option.map_some, adr_def, show (ld t.1.val + i) % 2 = i by unfold ld; omega, show i * 2 ^ 24 + 1024 + (q - 1024) = i * 2 ^ 24 + q by omega]

theorem side_byte (h : Setup k C) (t : Thread k) {q i al : Nat} (hq : 1024 ≤ q ∧ q < 1024 + smBytes) (hi : i < 2) (ha : q % al = 0) (hal : 1024 % al = 0) :
    ((env k t).locate .cluster al (adr (ld t.1 + i) (q - 1024))).isSome := by
  rw [h.both t (by unfold ld; omega) (by omega) (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hal))) hal]; rfl

/-- The cells that a side names. -/
theorem side_tm (h : Setup k C) {t : Thread k} {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {c : Lachesis.Side Loc} (hc : c ∈ ss) {l : List Nat} (hl : ∀ a ∈ l, a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 < 512) :
    ∃ cs, l.mapM ((env k t).locate (.sp .tmem) 1) = some cs ∧ (cs.mapM c.tm).isSome := by
  obtain ⟨b, -, hb⟩ := h.side_cells t hs c hc
  refine ⟨l.map fun a => k.own (.cell t.1 (a / 2 ^ 16) (a % 2 ^ 16)), mapM_all fun a ha => Setup.cellAt t (hl a ha).1 (hl a ha).2, Front.mapM_isSome fun x hx => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  rw [hb]; rfl

theorem isSome_bind {α β : Type} {x : Option α} {f : α → Option β} (h : x.isSome) (g : ∀ a, x = some a → (f a).isSome) : (x >>= f).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h
  exact g a rfl

/-- Four bytes that a side reads. -/
theorem side_word (h : Setup k C) (t : Thread k) {q i : Nat} (hq : 1024 ≤ q) (hq' : q + 4 ≤ 1024 + smBytes) (h4 : q % 4 = 0) (hi : i < 2) {f : Nat → Option (Win × Nat)} (hf : f ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) :
    ((f ((env k t).window + q)).bind fun p => (env k t).bytes p.1 4 4 p.2).isSome := by
  have hsm : smBytes = 229764 := rfl
  rw [hf, Option.bind_some]
  have := h.bytesBoth t (c := ld t.1 + i) (al := 4) (n := 4) (o := q - 1024) (by unfold ld; omega) (by omega) (by decide) (by omega) (by decide)
  exact Option.isSome_iff_exists.2 ⟨_, this⟩

/-- A side of the pair, by the leader's rank 0 or the other's. -/
theorem side_of (h : Setup k C) {t : Thread k} {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) : ss.length = 2 ∧ ∀ c ∈ ss, ∃ i < 2, ∀ q, 1024 ≤ q → q < 1024 + smBytes → c.sh ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024)) := by
  obtain ⟨c0, c1, e, s0, s1, -⟩ := h.sides_eq t
  rw [e] at hs
  cases hs
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, by decide, fun q h1 h2 => (s0 _).trans (side_sh h t ⟨h1, h2⟩ (by decide))⟩
  · exact ⟨1, by decide, fun q h1 h2 => (s1 _).trans (side_sh h t ⟨h1, h2⟩ (by decide))⟩

/-- **A copy of scales into Tensor Memory steps.** -/
theorem cp_step (h : Setup k C) {t : Thread k} {s : State} {a b : Src Nat} {va vb : Nat} (h1 : s.val (env k t) a = some va) (h2 : s.val (env k t) b = some vb) (ha : va = 384 ∨ va = 388 ∨ va = 392) (hb : cpIn vb = true) :
    ∃ q, (Instr.tcCp .s32x128b a 0 b).step (env k t) s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
  unfold cpIn at hb
  split at hb
  swap
  · cases hb
  rename_i dc hdc
  have hcol : tmemAt va 0 0 = va := by unfold tmemAt; omega
  simp only [Instr.step]
  obtain ⟨ss, hs⟩ : ∃ ss, (env k t).sides = some ss := by obtain ⟨_, _, e, -⟩ := h.sides_eq t; exact ⟨_, e⟩
  refine bind_ex h1 (bind_ex h2 (bind_ex hdc (bind_ex (a := ()) (guard_iff.2 (by rw [hcol]; rcases ha with rfl | rfl | rfl <;> decide)) (bind_ex hs (bind_some_ex (Front.mapM_isSome fun x hx => ?_) fun _ => ⟨_, rfl⟩)))))
  obtain ⟨⟨c, q⟩, u⟩ := x
  have h3 := List.fst_mem_of_mem_zipIdx hx
  obtain ⟨c', hc, h4⟩ := List.mem_flatMap.1 h3
  obtain ⟨q', hq, h5⟩ := List.mem_map.1 h4
  cases h5
  have hq4 : q < 4 := List.mem_range.1 (show q ∈ List.range 4 from hq)
  obtain ⟨i, hi2, hsh⟩ := (side_of h hs).2 c hc
  refine isSome_bind ?_ fun ls _ => ?_
  · rw [Option.isSome_map]
    refine Front.mapM_isSome fun x hx => ?_
    obtain ⟨r, j⟩ := x
    have h6 := List.all_eq_true.1 hb _ hx
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq, Nat.beq_eq] at h6
    refine side_word h t (q := dc.address false 4 r j) (i := i) (f := c.sh) h6.1.1 h6.1.2 h6.2 hi2 ?_
    exact hsh _ h6.1.1 (by have hsm : smBytes = 229764 := rfl; omega)
  · obtain ⟨cs, e2, e3⟩ := side_tm h hs hc (l := CpShape.s32x128b.words.map fun (r, j) => tmemAt (tmemAt va 0 0) (CpShape.s32x128b.lane q r) j) fun a hm => by
      obtain ⟨⟨r, j⟩, h6, rfl⟩ := List.mem_map.1 hm
      obtain ⟨r', h7, h8⟩ := List.mem_flatMap.1 h6
      obtain ⟨j', h9, h10⟩ := List.mem_map.1 h8
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
      have h7 : r' < 32 := List.mem_range.1 h7
      have h9 : j' < 4 := List.mem_range.1 h9
      rw [hcol]
      simp only [CpShape.lane, tmemAt]
      rcases ha with rfl | rfl | rfl <;> omega
    exact isSome_bind (by rw [e2]; rfl) fun a ha => by
      rw [e2] at ha; cases ha
      exact isSome_bind e3 fun _ _ => rfl

/-- The matrix product that a line of the text asks for. -/
def mmaX (at' va vx vb n code ia ib : Nat) (acc : Bool) : Mma := { dtype := 1, atype := at', btype := 0, transA := false, transB := false, n := n, m := 256, sat := false, kind := .mxf8f6f4, aTmem := false, d := va, a := vx, b := vb, accumulate := acc, masks := [], scales := some ⟨392, 384, code, ia, ib⟩ }
theorem mma_ok : ∀ at' ∈ [0, 5], ∀ n < 193, ∀ ia < 4, ∀ ib < 4, ∀ va ∈ [0, 192], 16 ≤ n → n % 16 = 0 → (mmaX at' va 0 0 n 1 ia ib false).ok 2 = true := by decide +kernel
theorem mma_arith : ∀ at' ∈ [0, 5], ((mmaX at' 0 0 0 0 1 0 0 false).arith Env.b300).isSome = true := by decide +kernel

variable {t : Thread k}

theorem side_one (h : Setup k C) {q i : Nat} (hq : 1024 ≤ q) (hq' : q < 1024 + smBytes) (hi : i < 2) {f : Nat → Option (Win × Nat)} (hf : f ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) :
    ((f ((env k t).window + q)).bind fun p => (env k t).locate p.1 1 p.2).isSome := by
  rw [hf, Option.bind_some]
  exact side_byte h t ⟨hq, hq'⟩ hi (Nat.mod_one _) (Nat.mod_one _)

/-- The cells of the product. -/
theorem cells_some (h : Setup k C) {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {c : Lachesis.Side Loc} (hc : c ∈ ss) {at' va vx vb n code ia ib i : Nat} {acc : Bool} (hva : va = 0 ∨ va = 192) (hn : n ≤ 192) :
    ((env k t).mmaCells (mmaX at' va vx vb n code ia ib acc) c.tm 2 i).isSome := by
  obtain ⟨b, -, hb⟩ := h.side_cells t hs c hc
  unfold Env.mmaCells
  refine Front.mapM_isSome fun x hx => ?_
  obtain ⟨r, m⟩ := x
  unfold Mma.cells at hx
  obtain ⟨r', hr, h1⟩ := List.mem_flatMap.1 hx
  obtain ⟨m', hm, h2⟩ := List.mem_map.1 h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  have hr : r' < 256 / 2 := List.mem_range.1 hr
  have hm : m' < n := List.mem_range.1 (List.mem_filter.1 hm).1
  have e : tmemAt va r' m' = 2 ^ 16 * r' + (va + m') := by unfold tmemAt; rcases hva with rfl | rfl <;> omega
  have e1 : (env k t).locate (.sp .tmem) 1 (tmemAt va r' m') = some (k.own (.cell t.1 (tmemAt va r' m' / 2 ^ 16) (tmemAt va r' m' % 2 ^ 16))) := Setup.cellAt t (by rw [e]; rcases hva with rfl | rfl <;> omega) (by rw [e]; rcases hva with rfl | rfl <;> omega)
  have e2 : tmemAt (mmaX at' va vx vb n code ia ib acc).d ((mmaX at' va vx vb n code ia ib acc).dAt r' m' 2).1 ((mmaX at' va vx vb n code ia ib acc).dAt r' m' 2).2 = tmemAt va r' m' := rfl
  simp only [e2, e1, Option.bind_eq_bind, Option.bind_some]
  rw [hb]; rfl

/-- The bytes of a matrix that a side reads. -/
theorem sh_some (h : Setup k C) {c : Lachesis.Side Loc} (hc : ∃ i < 2, ∀ q, 1024 ≤ q → q < 1024 + smBytes → c.sh ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) {v m e K : Nat} {P : Nat → Bool} (he : e = 1) (hK : K = 32) (hv : rowsIn v 128 = true) (hm : m ≤ 128) :
    ((Desc.of v).bind fun dc => ((List.range m).flatMap fun r => ((List.range K).filter P).flatMap fun q => (List.range e).map fun j => (env k t).window + dc.address false e r q + j).mapM fun a => do let (w, a) ← c.sh a; (env k t).locate w 1 a).isSome := by
  subst he hK
  obtain ⟨i, hi, hc⟩ := hc
  unfold rowsIn at hv
  split at hv
  swap
  · cases hv
  rename_i dc hdc
  rw [hdc, Option.bind_some]
  refine Front.mapM_isSome fun x hx => ?_
  obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 hx
  obtain ⟨q, h3, h4⟩ := List.mem_flatMap.1 h2
  obtain ⟨j, h5, rfl⟩ := List.mem_map.1 h4
  have h1 := List.mem_range.1 h1
  have h3 := (List.mem_filter.1 h3).1
  have h5 : j = 0 := by have := List.mem_range.1 h5; omega
  subst h5
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 hv r (List.mem_range.2 (by omega))) q h3
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h6
  rw [Nat.add_zero]
  exact side_one h h6.1 h6.2 hi (hc _ h6.1 h6.2)

/-- Everything that one side's unit reads is there. -/
theorem reads_some (h : Setup k C) {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {at' va vx vb n code ia ib i : Nat} {acc : Bool} (hi : i < 2) (hva : va = 0 ∨ va = 192) (hn : n ≤ 192) (hx : rowsIn vx 128 = true) (hb : rowsIn vb 128 = true) :
    ((env k t).mmaReads (mmaX at' va vx vb n code ia ib acc) ss i).isSome := by
  obtain ⟨hlen, hsd⟩ := side_of h hs
  obtain ⟨c, hc⟩ : ∃ c, ss[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hcm := List.mem_of_getElem? hc
  unfold Env.mmaReads
  refine isSome_bind (by rw [hc]; rfl) fun c' hc' => ?_
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have scale : ∀ {l : List Nat}, (∀ a ∈ l, a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 < 512) → ((l.mapM ((env k t).locate (.sp .tmem) 1)).bind fun x => x.mapM c.tm).isSome := fun hl => by
    obtain ⟨cs, e1, e2⟩ := side_tm h hs hcm hl
    rw [e1]; exact e2
  refine isSome_bind ?_ fun as _ => isSome_bind ?_ fun bs _ => ?_
  · rw [Option.isSome_map, hlen]
    exact sh_some h (hsd c hcm) (e := (mmaX at' va vx vb n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) hx (m := 256 / 2) (by decide)
  · refine Front.mapM_isSome fun c' hc' => ?_
    rw [Option.isSome_map, hlen]
    exact sh_some h (hsd c' hc') (e := (mmaX at' va vx vb n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) hb (m := n / 2) (by omega)
  · have key : ∀ cs : List (List Loc × AsyncOperand), ((((List.range ((mmaX at' va vx vb n code ia ib acc).m / ss.length)).map fun r => tmemAt 392 r (r / 32)).mapM ((env k t).locate (.sp .tmem) 1)).bind fun x => x.mapM c.tm).isSome ∧
        ((((List.range 4).flatMap fun p => (List.range n).map fun j => tmemAt 384 (32 * p + j % 32) (j / 32)).mapM ((env k t).locate (.sp .tmem) 1)).bind fun x => x.mapM c.tm).isSome := fun _ => by
      constructor
      · refine scale fun a ha => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
        have hr : r < 256 / 2 := by have := List.mem_range.1 hr; rwa [hlen] at this
        have e : tmemAt 392 r (r / 32) = 2 ^ 16 * r + (392 + r / 32) := by unfold tmemAt; omega
        have h3 : r / 32 ≤ 3 := by omega
        rw [e]; generalize r / 32 = g at *; omega
      · refine scale fun a ha => ?_
        obtain ⟨p, hp, h1⟩ := List.mem_flatMap.1 ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1
        rw [List.mem_range] at hp hj
        have e : tmemAt 384 (32 * p + j % 32) (j / 32) = 2 ^ 16 * (32 * p + j % 32) + (384 + j / 32) := by unfold tmemAt; omega
        have h3 : j / 32 ≤ 7 := by omega
        have h4 : 32 * p + j % 32 < 128 := by omega
        rw [e]; generalize j / 32 = g at *; generalize 32 * p + j % 32 = l at *; omega
    dsimp only
    split
    · refine isSome_bind ?_ fun cs _ => ?_
      · rw [Option.isSome_map, hlen]; exact cells_some h hs hcm hva hn
      · obtain ⟨k1, k2⟩ := key cs
        exact isSome_bind k1 fun _ _ => isSome_bind k2 fun _ _ => rfl
    · obtain ⟨k1, k2⟩ := key []
      refine isSome_bind rfl fun cs _ => ?_
      exact isSome_bind k1 fun _ _ => isSome_bind k2 fun _ _ => rfl

/-- **A matrix product steps.** -/
theorem mma_step (h : Setup k C) {s : State} {a x b i en sa sb : Src Nat} {va vx vb vi ve : Nat} (h1 : s.val (env k t) a = some va) (h2 : s.val (env k t) x = some vx) (h3 : s.val (env k t) b = some vb) (h4 : s.val (env k t) i = some vi) (h5 : s.val (env k t) en = some ve)
    (h6 : s.val (env k t) sa = some 392) (h7 : s.val (env k t) sb = some 384) (ha : va = 0 ∨ va = 192) (hx : rowsIn vx 128 = true) (hb : rowsIn vb 128 = true) (hi : isInst vi = true) :
    ∃ q, (Instr.mma .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en).step (env k t) s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
  unfold isInst at hi
  split at hi
  swap
  · cases hi
  rename_i q code ia ib hq
  obtain ⟨dt, at', bt, tA, tB, n, m, sat⟩ := q
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true'] at hi
  simp only [Bool.or_eq_true, Nat.beq_eq] at hi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hat, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hia⟩, hib⟩, hn1⟩, hn2⟩, hn3⟩ := hi
  have e0 : tmemAt va 0 0 = va := by unfold tmemAt; rcases ha with rfl | rfl <;> decide
  have hX : (env k t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some (mmaX at' va vx vb n 1 ia ib (ve != 0)) := by
    unfold Env.mmaOf
    refine bind_eq h2 (bind_eq h4 ?_)
    simp only [hq, h1, h3, h5, h6, h7, e0, show tmemAt 392 0 0 = 392 by decide, show tmemAt 384 0 0 = 384 by decide, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil]
    rfl
  have hok : (mmaX at' va vx vb n 1 ia ib (ve != 0)).ok 2 = true := mma_ok at' (by simpa using hat) n (by omega) ia hia ib hib va (by simp [ha]) hn1 hn3
  obtain ⟨f, hf⟩ : ∃ f, (mmaX at' va vx vb n 1 ia ib (ve != 0)).arith (env k t).arch = some f := by
    have e1 : (env k t).arch = Env.b300 := (env_arch t).trans h.host.arch
    rw [e1]; exact Option.isSome_iff_exists.1 (mma_arith at' (by simpa using hat))
  obtain ⟨ss, hs⟩ : ∃ ss, (env k t).sides = some ss := by obtain ⟨_, _, e, -⟩ := h.sides_eq t; exact ⟨_, e⟩
  simp only [Instr.step]
  obtain ⟨hlen, -⟩ := side_of h hs
  refine bind_ex hX (bind_ex hs (bind_ex (a := ()) (guard_iff.2 (by rw [hlen]; exact hok)) (bind_ex hf (bind_some_ex (Front.mapM_isSome fun j hj => ?_) fun _ => ⟨_, rfl⟩))))
  have hj2 : j < 2 := by have := List.mem_range.1 hj; rwa [hlen] at this
  refine isSome_bind (reads_some h hs hj2 ha hn2 hx hb) fun rs _ => ?_
  have hj' : j < ss.length := by omega
  refine isSome_bind (by rw [List.getElem?_eq_getElem hj']; rfl) fun c hc => ?_
  refine isSome_bind ?_ fun _ _ => rfl
  rw [hlen]
  exact cells_some h hs (List.mem_of_getElem? hc) ha hn2

variable {W : World k C}

namespace World
/-- **Every copy of scales has its step.** -/
theorem cp_valid {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {g : Guard Nat} {sh : CpShape} {a b : Src Nat} {o : Nat} (hl : line (W.pc t i) = (g, .tcCp sh a o b)) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 units_ok _ (List.mem_range.2 N.lt)
  change unitOk (W.pc t i) = true at h
  unfold unitOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, h24⟩, hlt⟩, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
  obtain ⟨ta, a1, a2⟩ := (Option.any_eq_true _ _).1 h1
  obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h2
  obtain ⟨_, a3, -⟩ := tried hi hp ⟨h24, hlt⟩ a2
  obtain ⟨_, b3, -⟩ := tried hi hp ⟨h24, hlt⟩ b2
  simp only [Bool.or_eq_true, Nat.beq_eq, or_assoc] at a3
  obtain ⟨v, b4, b5⟩ := List.any_eq_true.1 b3
  rw [Nat.beq_eq] at b5
  obtain ⟨q, hq⟩ := cp_step W.set (rd_ok N.win N.lt32 N.on.2 a1) (rd_ok N.win N.lt32 N.on.2 b1) a3 (b5 ▸ List.all_eq_true.1 cps_in v b4)
  exact N.takes (N.valid_of hl hq)

/-- **Every matrix product has its step.** -/
theorem mma_valid {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hh : Height W t i) {g : Guard Nat} {kd : MmaKind} {a x b i' en : Src Nat} {o : Nat} {aT : Option Nat} {ms : List (Src Nat)} {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} (hl : line (W.pc t i) = (g, .mma kd a o x aT b i' ms sc en)) :
    Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hh := hh ⟨_, _, _, _, _, _, _, _, _, _, congrArg Prod.snd hl⟩
  have h := List.all_eq_true.1 units_ok _ (List.mem_range.2 N.lt)
  change unitOk (W.pc t i) = true at h
  unfold unitOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h24⟩, hlt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, hreg⟩, h5⟩ := h
  split at h5
  swap
  · cases h5
  rename_i sa oa sb ob
  simp only [Bool.and_eq_true, Nat.beq_eq] at h5
  obtain ⟨⟨⟨rfl, rfl⟩, h5⟩, h6⟩ := h5
  obtain ⟨ta, a1, a2⟩ := (Option.any_eq_true _ _).1 h1
  obtain ⟨tx, x1, x2⟩ := (Option.any_eq_true _ _).1 h2
  obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h3
  obtain ⟨ti, i1, i2⟩ := (Option.any_eq_true _ _).1 h4
  obtain ⟨ts, s1, s2⟩ := (Option.any_eq_true _ _).1 h5
  obtain ⟨tr, r1, r2⟩ := (Option.any_eq_true _ _).1 h6
  obtain ⟨_, a3, -⟩ := tried hi hp ⟨h24, hlt⟩ a2
  obtain ⟨_, x3, -⟩ := tried hi hp ⟨h24, hlt⟩ x2
  obtain ⟨_, b3, -⟩ := tried hi hp ⟨h24, hlt⟩ b2
  simp only [Bool.or_eq_true, Nat.beq_eq] at a3
  obtain ⟨v, x4, x5⟩ := List.any_eq_true.1 x3
  obtain ⟨w, b4, b5⟩ := List.any_eq_true.1 b3
  rw [Nat.beq_eq] at x5 b5
  rw [Bool.and_eq_true] at i2
  have hinst : isInst (ti.eval (W.ρ t i)) = true := by
    rw [only_eval i2.1]; exact List.all_eq_true.1 i2.2 _ (inst_at hi hreg hh)
  obtain ⟨te, -, hen⟩ := N.reads hl en (by simp [Instr.srcs])
  have lit : ∀ {q : Src Nat} {tm : Term} {n : Nat}, rd (bankAt (W.pc t i)) q = some tm → sameT (strip tm) (.lit n) = true → (W.st t i).val (env k t) q = some n := fun h1 h2 => by
    rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
  obtain ⟨q, hq⟩ := mma_step W.set (rd_ok N.win N.lt32 N.on.2 a1) (rd_ok N.win N.lt32 N.on.2 x1) (rd_ok N.win N.lt32 N.on.2 b1) (rd_ok N.win N.lt32 N.on.2 i1) hen (lit s1 s2) (lit r1 r2) a3
    (x5 ▸ List.all_eq_true.1 rows_in_sm v (List.mem_append_left _ x4)) (b5 ▸ List.all_eq_true.1 rows_in_sm w (List.mem_append_right _ b4)) hinst
  exact N.takes (N.valid_of hl hq)
end World
end Lachesis.MegaMoeEightGpus
