import Kernels.GemmListener.Sim

/-! # What a product reads and writes, in both blocks of a pair -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-! ## The pair -/

/-- What the `h`-th block of the pair is to a thread: the block of rank `lead … + h`. -/
theorem pair_sides (h : Setup k d) : ∃ s : Nat → Side Loc, (env k d t).sides = some [s 0, s 1] ∧ ∀ i < 2,
    (∀ o < smBytes, (s i).sh (adr (rk k t.1) o) = some (.cluster, adr (lead (rk k t.1) + i) o)) ∧ ∀ r q, (s i).tm (.cell t.1 r q) = some (.cell (bl k t.1 (lead (rk k t.1) + i)) r q) := by
  have hr := h.rk_lt t.1
  refine ⟨fun i => ⟨fun a => ((env k d t).mapa a (route true (rk k t.1) i)).map (.cluster, ·), if i == rk k t.1 % 2 then some else (pairOf k.clusters t.1).peer⟩, by unfold Env.sides; rw [side_eq h, pair_eq h]; simp only [rank_window h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, fun i hi => ⟨fun o ho => ?_, fun r q => ?_⟩⟩
  · have e : route true (rk k t.1) i = lead (rk k t.1) + i := by unfold route lead; simp; omega
    simp only [e, h.mapaAdr t hr ho (show lead (rk k t.1) + i < 4 by unfold lead; omega), Option.map_some]
  · by_cases e : i = rk k t.1 % 2
    · have e1 : lead (rk k t.1) + i = rk k t.1 := by unfold lead; omega
      rw [e1, h.bl_rk t.1.isLt]; simp [e]
    · have e1 : rk k t.1 ^^^ 1 = lead (rk k t.1) + i := by
        generalize rk k t.1 = r at *
        exact (by decide : ∀ r < 4, ∀ i < 2, i ≠ r % 2 → r ^^^ 1 = lead r + i) r hr i hi e
      simp only [beq_eq_false_iff_ne.2 e, Bool.false_eq_true, ↓reduceIte]
      change (peerCta k.clusters t.1).map _ = _
      rw [h.peer, e1]; rfl

theorem tmem_at {A r q : Nat} (hr : A / 2 ^ 16 + r < 128) (hq : A % 2 ^ 16 + q < 512) : (env k d t).locate (.sp .tmem) 1 (tmemAt A r q) = some (.cell t.1 (A / 2 ^ 16 + r) (A % 2 ^ 16 + q)) := by
  have e2 : tmemLane (tmemAt A r q) = A / 2 ^ 16 + r := by unfold tmemLane tmemAt; omega
  have e3 : tmemCol (tmemAt A r q) = A % 2 ^ 16 + q := by unfold tmemCol tmemAt; omega
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _
  simp only [Vars.locateIn, e2, e3]
  rw [ite_eq_left (by unfold tmemLanes tmemCols; omega)]

/-! ## The product of the text -/

deriving instance DecidableEq for IDesc, Desc

theorem plain_eq : IDesc.of 270532624 = some ⟨1, 0, 0, false, false, 128, 256, false⟩ := by decide +kernel
theorem prod_ok : ∀ s < 8, ∀ q < 4, ∀ a < 4, ∀ acc, (prodOf s q a acc).ok 2 = true := by decide +kernel
theorem prod_arith (s q a acc) : ((prodOf s q a acc).arith Env.b300).isSome = true := by
  have : ((prodOf 0 0 0 false).arith Env.b300).isSome = true := by decide +kernel
  exact this

/-- Where a product reads of its two operands in shared memory. -/
theorem desc_eq : ∀ s < 8, ∀ q < 4, Desc.of (prodOf s q 0 true).a = some ⟨1024 + rowsAt s + 32 * q, 16, 1024, 0, 128⟩ ∧ Desc.of (prodOf s q 0 true).b = some ⟨1024 + colsAt s + 32 * q, 16, 1024, 0, 128⟩ := by decide +kernel

theorem xor_low {u v x : Nat} (hv : v < 128) (hx : x < 128) : (128 * u + v) ^^^ x = 128 * u + (v ^^^ x) := by
  have h1 : ((128 * u + v) ^^^ x) / 2 ^ 7 = u := by rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (show x < 2 ^ 7 from hx), Nat.xor_zero]; omega
  have h2 : ((128 * u + v) ^^^ x) % 2 ^ 7 = v ^^^ x := by rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (show x < 2 ^ 7 from hx), show (128 * u + v) % 2 ^ 7 = v by omega]
  omega

/-- Where the `i`-th number of a row lies, in a matrix at a multiple of 1,024 bytes: within the row's 128 bytes. -/
theorem address_spot {O r q i : Nat} (hq : q < 4) (hi : i < 32) (hO : O % 1024 = 0) (a : Arr) (ha : a = .tokens ∨ a = .weight) :
    (⟨1024 + O + 32 * q, 16, 1024, 0, 128⟩ : Desc).address false 1 r i = 1024 + (O + a.spot r (32 * q + i) 0) ∧ a.spot r (32 * q + i) 0 / 128 = r := by
  have e1 : (⟨1024 + O + 32 * q, 16, 1024, 0, 128⟩ : Desc).address false 1 r i = (1024 + O + 32 * q + 1024 * (r / 8) + 128 * (r % 8) + 1 * i) ^^^ (16 * (((1024 + O + 32 * q + 1024 * (r / 8) + 128 * (r % 8) + 1 * i) / 128 + 8 - 0) % (128 / 16))) := rfl
  have e2 : a.spot r (32 * q + i) 0 = (r * (128 * 1) + (32 * q + i) * 1 + 0) ^^^ (r * (128 * 1) + (32 * q + i) * 1 + 0) / 128 % 8 * 16 := by rcases ha with rfl | rfl <;> rfl
  rw [e1, e2, show 1024 + O + 32 * q + 1024 * (r / 8) + 128 * (r % 8) + 1 * i = 128 * ((1024 + O) / 128 + r) + (32 * q + i) by omega, show r * (128 * 1) + (32 * q + i) * 1 + 0 = 128 * r + (32 * q + i) by omega,
    show 16 * (((128 * ((1024 + O) / 128 + r) + (32 * q + i)) / 128 + 8 - 0) % (128 / 16)) = r % 8 * 16 by omega, show (128 * r + (32 * q + i)) / 128 % 8 * 16 = r % 8 * 16 by omega, xor_low (by omega) (by omega), xor_low (by omega) (by omega)]
  have : (32 * q + i) ^^^ r % 8 * 16 < 2 ^ 7 := Nat.xor_lt_two_pow (by omega) (by omega)
  omega

theorem range_flatMap_at {α : Type} {f : Nat → List α} {m n i j : Nat} (hl : ∀ r, (f r).length = n) (hi : i < m) (hj : j < n) : ((List.range m).flatMap f)[n * i + j]? = (f i)[j]? := by
  rw [List.flatMap_def, flatten_getElem? _ hj, List.getElem?_map, List.getElem?_range hi]
  · rfl
  · rintro _ h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    exact hl r

/-- A shared operand's bytes, as `Env.mmaReads` has them. -/
def opFp (env : Env Reg Loc) (kd : MmaKind) (c : Side Loc) (d : Nat) (tr : Bool) (m code : Nat) : Option Fp := (Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
  ((List.range (kd.k * kd.bits / 8 / kd.bytes)).filter fun z => z * kd.bytes % 16 * kd.bits < 16 * kd.width code).flatMap fun z => (List.range kd.bytes).map fun j => env.window + dc.address tr kd.bytes r z + j).mapM fun a => (c.sh a).bind fun p => env.locate p.1 1 p.2

/-- What a product reads of a matrix in one block's shared memory: `R` rows of 128 bytes, from `O` on. -/
theorem shared_read (h : Setup k d) {σ : Side Loc} {r' : Nat} (hr : r' < 4) (hσ : ∀ o < smBytes, σ.sh (adr (rk k t.1) o) = some (.cluster, adr r' o)) {dv O q R : Nat} (hdv : Desc.of dv = some ⟨1024 + O + 32 * q, 16, 1024, 0, 128⟩) (hq : q < 4)
    (hO : O + 128 * R ≤ smBytes) (hO' : O % 1024 = 0) (a : Arr) (ha : a = .tokens ∨ a = .weight) :
    ∃ fp : Fp, opFp (env k d t) .f8f6f4 σ dv false R 0 = some fp ∧ (∀ l ∈ fp, l ∈ by_ (bl k t.1 r') O (128 * R)) ∧ ∀ r < R, ∀ i < 32, fp[32 * r + i]? = some (sm (bl k t.1 r') (O + a.spot r (32 * q + i) 0)) := by
  obtain ⟨g, hg⟩ : ∃ g : Nat → Nat → Nat, ∀ r i, (env k d t).window + (⟨1024 + O + 32 * q, 16, 1024, 0, 128⟩ : Desc).address false 1 r i = g r i := ⟨_, fun _ _ => rfl⟩
  have key (r i : Nat) (hr' : r < R) (hi : i < 32) : ((σ.sh (g r i)).bind fun p => (env k d t).locate p.1 1 p.2) = some (sm (bl k t.1 r') (O + a.spot r (32 * q + i) 0)) := by
    obtain ⟨e1, e2⟩ := address_spot (r := r) hq hi hO' a ha
    have ho : O + a.spot r (32 * q + i) 0 < smBytes := by omega
    rw [show g r i = adr (rk k t.1) (O + a.spot r (32 * q + i) 0) by rw [← hg, e1, h.window t, adr_eq, Nat.add_assoc], hσ _ ho, Option.bind_some]
    exact h.all t hr ho (Nat.mod_one _) (Nat.mod_one _)
  have e : opFp (env k d t) .f8f6f4 σ dv false R 0 = ((List.range R).flatMap fun r => (List.range 32).map (g r)).mapM fun a => (σ.sh a).bind fun p => (env k d t).locate p.1 1 p.2 := by
    unfold opFp
    rw [hdv, Option.bind_some, show ((List.range (MmaKind.f8f6f4.k * MmaKind.f8f6f4.bits / 8 / MmaKind.f8f6f4.bytes)).filter fun z => z * MmaKind.f8f6f4.bytes % 16 * MmaKind.f8f6f4.bits < 16 * MmaKind.f8f6f4.width 0) = List.range 32 by decide +kernel]
    simp only [show MmaKind.f8f6f4.bytes = 1 from rfl, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.add_zero, ← List.map_eq_flatMap, hg]
  have mem {x : Nat} (hx : x ∈ (List.range R).flatMap fun r => (List.range 32).map (g r)) : ∃ r < R, ∃ i < 32, x = g r i := by
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact ⟨r, List.mem_range.1 hr, i, List.mem_range.1 hi, rfl⟩
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (f := fun a => (σ.sh a).bind fun p => (env k d t).locate p.1 1 p.2) fun x hx => by obtain ⟨r, hr, i, hi, rfl⟩ := mem hx; rw [key r i hr hi]; rfl)
  refine ⟨fp, e.trans hfp, fun l hl => ?_, fun r hr i hi => ?_⟩
  · obtain ⟨x, hx, hl⟩ := mapM_mem hfp l hl
    obtain ⟨r, hr, i, hi, rfl⟩ := mem hx
    rw [key r i hr hi] at hl; cases hl
    have := (address_spot (O := O) (r := r) hq hi hO' a ha).2
    exact mem_by.2 ⟨_, rfl, by omega, by omega⟩
  · rw [← (Front.mapM_getElem? hfp).2, range_flatMap_at (fun r => by simp) hr hi, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.bind_some, key r i hr hi]

theorem prod_cells {σ : Side Loc} {c' : Nat} (hσ : ∀ r q, σ.tm (.cell t.1 r q) = some (.cell c' r q)) {s q a : Nat} (ha : a < 4) (acc : Bool) (i : Nat) : (env k d t).mmaCells (prodOf s q a acc) σ.tm 2 i = some (accFp c' a) := by
  have e : (prodOf s q a acc).cells 2 i = (List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q) := by
    unfold Mma.cells
    have on (l : Nat) : (prodOf s q a acc).on i l = true := by
      have z (n : Nat) : (List.replicate 8 0 : List Nat).getD n 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      unfold Mma.on
      rw [show (prodOf s q a acc).masks = List.replicate 8 0 from rfl, z, Nat.zero_testBit]; rfl
    simp only [on, List.filter_true]
    rw [show (prodOf s q a acc).n = 128 from rfl, show (prodOf s q a acc).m / 2 = 128 by simp [prodOf]]
  unfold Env.mmaCells accFp
  rw [e]
  refine mapM_all fun p hp => ?_
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hr hn
  change ((env k d t).locate (.sp .tmem) 1 (tmemAt (128 * a) r n)).bind σ.tm = _
  rw [tmem_at (by omega) (by omega), Option.bind_some, hσ, show 128 * a / 2 ^ 16 + r = r by omega, show 128 * a % 2 ^ 16 + n = 128 * a + n by omega]

theorem reads_of {env : Env Reg Loc} {x : Mma} {s0 s1 c : Side Loc} {j c' a : Nat} {A B0 B1 : Fp} (hj : ([s0, s1] : List (Side Loc))[j]? = some c) (ht : x.aTmem = false) (hsc : x.scales = none)
    (hA : opFp env x.kind c x.a x.transA (x.m / 2) x.atype = some A) (hB0 : opFp env x.kind s0 x.b x.transB (x.n / 2) x.btype = some B0) (hB1 : opFp env x.kind s1 x.b x.transB (x.n / 2) x.btype = some B1)
    (hD : env.mmaCells x c.tm 2 j = some (accFp c' a)) : env.mmaReads x [s0, s1] j = some (readList A B0 B1 c' a x.accumulate) := by
  have hne : (accFp c' a).isEmpty = false := List.isEmpty_eq_false_iff.2 (acc_ne _ _)
  unfold opFp at hA hB0 hB1
  unfold Env.mmaReads
  simp only [hj, ht, hsc, Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte, hA, Option.map_some, List.mapM_cons, List.mapM_nil, hB0, hB1, Option.pure_def, hD, hne]
  unfold readList
  cases x.accumulate <;> simp

theorem prod_reads (h : Setup k d) {σ : Nat → Side Loc} (hσ : ∀ i < 2, (∀ o < smBytes, (σ i).sh (adr (rk k t.1) o) = some (.cluster, adr (lead (rk k t.1) + i) o)) ∧ ∀ r q, (σ i).tm (.cell t.1 r q) = some (.cell (bl k t.1 (lead (rk k t.1) + i)) r q))
    {i s q a : Nat} (hi : i < 2) (hs : s < 8) (hq : q < 4) (ha : a < 4) (acc : Bool) : let b (i : Nat) := bl k t.1 (lead (rk k t.1) + i)
    ∃ A B0 B1 : Fp, (env k d t).mmaReads (prodOf s q a acc) [σ 0, σ 1] i = some (readList A B0 B1 (b i) a acc) ∧
      ((∀ l ∈ A, l ∈ by_ (b i) (rowsAt s) 16384) ∧ (∀ l ∈ B0, l ∈ by_ (b 0) (colsAt s) 8192) ∧ ∀ l ∈ B1, l ∈ by_ (b 1) (colsAt s) 8192) ∧
      (∀ r < 128, ∀ x < 32, A[32 * r + x]? = some (sm (b i) (rowsAt s + Arr.tokens.spot r (32 * q + x) 0))) ∧ (∀ r < 64, ∀ x < 32, B0[32 * r + x]? = some (sm (b 0) (colsAt s + Arr.weight.spot r (32 * q + x) 0))) ∧
      ∀ r < 64, ∀ x < 32, B1[32 * r + x]? = some (sm (b 1) (colsAt s + Arr.weight.spot r (32 * q + x) 0)) := by
  intro b
  obtain ⟨d0, d1⟩ := desc_eq s hs q hq
  have hr := h.rk_lt t.1
  have hl (i : Nat) (hi : i < 2) : lead (rk k t.1) + i < 4 := by unfold lead; omega
  have hb : smBytes = 230400 := rfl
  have hw : rowsAt s = 33792 + 16384 * s := rfl
  have hc : colsAt s = 164864 + 8192 * s := rfl
  obtain ⟨A, hA, mA, pA⟩ := shared_read h (hl i hi) (hσ i hi).1 d0 hq (R := 128) (by omega) (by omega) .tokens (.inl rfl)
  obtain ⟨B0, hB0, m0, p0⟩ := shared_read h (hl 0 (by decide)) (hσ 0 (by decide)).1 d1 hq (R := 64) (by omega) (by omega) .weight (.inr rfl)
  obtain ⟨B1, hB1, m1, p1⟩ := shared_read h (hl 1 (by decide)) (hσ 1 (by decide)).1 d1 hq (R := 64) (by omega) (by omega) .weight (.inr rfl)
  refine ⟨A, B0, B1, ?_, ⟨mA, m0, m1⟩, pA, p0, p1⟩
  have hj : ([σ 0, σ 1] : List (Side Loc))[i]? = some (σ i) := by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                                                                  · rfl
                                                                  · rfl
  have h1 : (prodOf s q a acc).m / 2 = 128 := by simp [prodOf]
  have h2 : (prodOf s q a acc).n / 2 = 64 := by simp [prodOf]
  exact reads_of (x := prodOf s q a acc) hj rfl rfl (by rw [h1]; exact hA) (by rw [h2]; exact hB0) (by rw [h2]; exact hB1) (prod_cells (hσ i hi).2 ha acc i)

end Lachesis.GemmListener
