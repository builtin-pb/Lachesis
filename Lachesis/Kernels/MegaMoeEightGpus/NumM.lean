import Kernels.MegaMoeEightGpus.DataTile
import Kernels.MegaMoeEightGpus.StageB
import Kernels.MegaMoeEightGpus.EpiM

/-! # A copy of the epilogue's rows, byte by byte: which byte of the rows' buffer goes where -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- A byte's place in the rows' buffer: the 16 bytes of a row stand in an order that turns every second row. -/
def nook (j z : Nat) : Nat := 64 * j + (16 * ((z / 16) ^^^ (j / 2 % 4)) + z % 16)
theorem nook_num : ∀ j < 32, ∀ z < 64, (64 * j + z) % 512 ^^^ (64 * j + z) / 128 % 4 * 16 = nook j z - 512 * (j / 8) ∧ 512 * (j / 8) ≤ nook j z ∧ nook j z < 512 * (j / 8) + 512 ∧ (64 * j + z) / 512 = j / 8 := by decide +kernel
theorem nook_at {A j z : Nat} (hj : j < 32) (hz : z < 64) : (512 * A + (64 * j + z)) ^^^ (512 * A + (64 * j + z)) / 128 % 4 * 16 = 512 * A + nook j z := by
  obtain ⟨h1, h2, h3, h4⟩ := nook_num j hj z hz
  have e1 : (512 * A + (64 * j + z)) / 128 % 4 = (64 * j + z) / 128 % 4 := by omega
  rw [e1]
  generalize hq : (64 * j + z) / 128 % 4 * 16 = q at *
  have hq9 : q < 2 ^ 9 := by omega
  have e2 : (512 * A + (64 * j + z)) % 2 ^ 9 = (64 * j + z) % 512 := by omega
  have e3 : (512 * A + (64 * j + z)) / 2 ^ 9 = A + j / 8 := by omega
  have x1 : ((512 * A + (64 * j + z)) ^^^ q) % 2 ^ 9 = nook j z - 512 * (j / 8) := by rw [Nat.xor_mod_two_pow, e2, Nat.mod_eq_of_lt hq9, h1]
  have x2 : ((512 * A + (64 * j + z)) ^^^ q) / 2 ^ 9 = A + j / 8 := by rw [Nat.xor_div_two_pow, e3, Nat.div_eq_of_lt hq9, Nat.xor_zero]
  omega

theorem nook_one {j z j' z' : Nat} (hz : z < 64) (hz' : z' < 64) (h : nook j z = nook j' z') : j = j' ∧ z = z' := by
  have x4 : ∀ {z j}, z < 64 → (z / 16) ^^^ (j / 2 % 4) < 4 := fun {z j} hz => Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
  have h1 := x4 (j := j) hz
  have h2 := x4 (j := j') hz'
  unfold nook at h
  obtain rfl : j = j' := by omega
  have h3 : (z / 16) ^^^ (j / 2 % 4) = (z' / 16) ^^^ (j / 2 % 4) := by omega
  have := Nat.xor_left_injective h3
  exact ⟨rfl, by omega⟩

theorem mapM_nth {α β : Type} {f : α → Option β} {l : List α} {ys : List β} (h : l.mapM f = some ys) {n : Nat} {y : β} (hn : ys[n]? = some y) : ∃ x, l[n]? = some x ∧ f x = some y := by
  have := (Front.mapM_getElem? h).2 n
  rw [hn] at this; exact Option.bind_eq_some_iff.1 this
theorem some_nth {ps : List (Option Nat × Nat)} (h : ∀ p ∈ ps, p.1.isSome) (u : Nat) : (ps.filterMap (·.1))[u]? = ps[u]?.bind (·.1) := by
  induction ps generalizing u with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h p (.head _))
    rw [List.filterMap_cons_some ha]
    cases u with
    | zero => simp [ha]
    | succ u => simpa using ih (fun q hq => h q (.tail _ hq)) u

/-- **What a copy writes, byte by byte, and from where.** -/
theorem cp_pairs (TN : ToldAll W) {i p r : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : (p, 7, r) ∈ Epi.useL) (hpc : W.pc t i = p) :
    ∃ (ls ld : List Loc) (v : Val), rc = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩ ∧
      (∀ (n : Nat) (l : Loc), ld[n]? = some l → ∃ j < 32, ∃ z < 64, k.byte l = buf k (midB (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) (rk t) (96 * ((wp t - 8) / 4) + firstRow p + j) z) ∧ ls[n]? = some (sm k t.1 (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r + nook j z))) ∧
      ∀ j < 32, ∀ z < 64, ∃ (n : Nat) (l : Loc), ld[n]? = some l ∧ ls[n]? = some (sm k t.1 (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r + nook j z)) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨hwp, -, h24⟩ := comes_at hi hp hx hpc
  have h := List.all_eq_true.1 ops_ok _ hx
  unfold opOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  dsimp only at h
  split at h <;> rename_i hkd hl <;> try cases hkd
  swap
  · cases h
  rename_i dst a cs0
  have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
  have ha := val hi hp hpc (hpc ▸ h24) _ _ h (fun _ => rfl)
  have hm : p ∈ rowCp := by
    have : (Epi.useL.all fun x => !Nat.beq x.2.1 7 || inB rowCp x.1) = true := by decide +kernel
    exact inB_iff.1 (by simpa using List.all_eq_true.1 this _ hx)
  have ok := List.all_eq_true.1 copy_terms _ hm
  rw [hl] at ok
  split at ok
  swap
  · cases ok
  rename_i dst' src' c0 c1 heq
  cases heq
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hpath⟩, a1⟩, a2⟩, a3⟩ := ok
  obtain ⟨td, b1, b2⟩ := (Option.any_eq_true _ _).1 a1
  obtain ⟨t0, b3, b4⟩ := (Option.any_eq_true _ _).1 a2
  obtain ⟨t1, b5, b6⟩ := (Option.any_eq_true _ _).1 a3
  have hpq : (W.st t i).pc = p := hpc
  rw [← hpq] at b1 b3 b5
  obtain ⟨n0, -, -, hkd, hs, hb⟩ := first_task TN hi hp hwp (hpc ▸ hpath)
  have h284 : W.ρ t i 284 = wp t := (fit hi.le hp h24).1.base 284 rfl
  have hr0 := rank_num (W := W) (t := t) hi.le
  have hrow : firstRow p ≤ 64 := by unfold firstRow; cases Nat.ble p 4055 <;> cases Nat.ble p 4601 <;> decide
  obtain ⟨sh, hsh, hks⟩ : ∃ sh : Bool, W.ρ t i 144802 = (bif sh then 4718592 else 2359296) ∧ (rowsA (W.ρ t i 27604 + 1)).1 = (bif sh then At.sharedInner else At.inner) ∧ (sh = true → W.ρ t i 27612 < 11) := by
    rcases base_kind hi.le hp ⟨by omega, by omega⟩ with ⟨g1, -, -, g2⟩ | ⟨g1, -, -, g2⟩ <;> rcases hkd with g3 | ⟨g3, g4⟩ <;> rw [g3] at g1 ⊢
    · exact absurd g1 (by decide)
    · exact ⟨true, g2, rfl, fun _ => g4⟩
    · exact ⟨false, g2, rfl, fun h => by cases h⟩
    · exact absurd g1 (by decide)
  have e1 := rd_ok N.win N.lt32 N.on.2 b1
  rw [← strip_eval, sameT_eq b2, mapAtT_eval hsh (by cases sh <;> decide)] at e1
  have htm : (env k t).tmap (2 ^ 42 + bif sh then 4718592 else 2359296) = some (midMap k C sh) := by
    cases sh
    · exact W.set.tmap t (List.mem_of_getElem? (i := 4) rfl)
    · exact W.set.tmap t (List.mem_of_getElem? (i := 13) rfl)
  have v0 : (W.st t i).val (env k t) c0 = some (64 * (2 * W.ρ t i 27676 + rk t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 b3, ← strip_eval, sameT_eq b4, strip_eval, colT_eval rfl hr0 hs (rk_lt t)]
  have v1 : (W.st t i).val (env k t) c1 = some (192 * W.ρ t i 27612 + (96 * ((wp t - 8) / 4) + firstRow p)) := by
    rw [rd_ok N.win N.lt32 N.on.2 b5, ← strip_eval, sameT_eq b6, strip_eval, rowT_eval rfl hb h284 hwp hrow]
  obtain ⟨vd, vs, vm, ps, ls, ld, lf, sg, u0, u1, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := N.rec_bulk hl' hv (.inr fun v hvv => by rw [ite_eq_right (by decide), e1] at hvv; cases hvv; rw [htm]; rfl)
  rw [e1] at g1; cases g1
  rw [ha] at g2; cases g2
  cases g3
  cases g8
  rw [ite_eq_right (by decide), htm, Env.copies_tile] at g4
  simp only [show ¬(Win.sp Space.shared = Win.sp Space.global) by decide, ite_false] at g4
  replace g4 := bind_iff.1 g4; obtain ⟨cs, c2, g4⟩ := g4
  replace g4 := bind_iff.1 g4; obtain ⟨m', c3, g4⟩ := g4
  cases c3
  replace g4 := bind_iff.1 g4; obtain ⟨_, -, g4⟩ := g4
  replace g4 := bind_iff.1 g4; obtain ⟨_, -, g4⟩ := g4
  replace g4 := bind_iff.1 g4; obtain ⟨ps0, c5, g4⟩ := g4
  cases g4
  have hsome : ∀ x ∈ ps0.filterMap (fun (x : Option Nat × Nat) => x.1.map (some x.2, ·)), x.1.isSome := fun x hx => by
    obtain ⟨y, -, h2⟩ := List.mem_filterMap.1 hx
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 h2; rfl
  generalize hL : ps0.filterMap (fun (x : Option Nat × Nat) => x.1.map (some x.2, ·)) = L at g5 g6 g7 g9 hsome
  have f1 : L.filter (fun x => x.1.isSome) = L := List.filter_eq_self.2 hsome
  have f2 : L.filter (fun x => !x.1.isSome) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hsome x hx]
  rw [f1] at g5 g6
  rw [f2] at g7
  cases g7
  have hrk := rk_lt t
  simp only [List.mapM_cons, List.mapM_nil, v0, v1, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at c2
  rw [← c2, toInt_low (by omega), toInt_low (by omega)] at c5
  have hsm : smBytes = 229764 := rfl
  have hr2 : r < 2 := by have := List.all_eq_true.1 uses_num _ hx; rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this; exact this.1
  have hA : sa (rk t) (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r) = 512 * (32768 * rk t + 62 + 8 * ((wp t - 8) / 4) + 4 * r) := by unfold sa; omega
  have hroom : 192 * W.ρ t i 27612 + (96 * ((wp t - 8) / 4) + firstRow p) + 32 ≤ bif sh then 17280 else 122880 := by
    cases sh
    · simp only [Bool.cond_false]; omega
    · have := hks.2 rfl; simp only [Bool.cond_true]; omega
  have src : ∀ {n a g : Nat}, L[n]? = some (some a, g) → ∃ l, ls[n]? = some l ∧ (env k t).locate (.sp .shared) 1 a = some l := fun {n a g} h => by
    have hlen : n < ls.length := by
      rw [mapM_len g5]
      have := some_nth hsome n
      rw [h] at this
      exact (List.getElem?_eq_some_iff.1 this).1
    obtain ⟨a', q6, q7⟩ := mapM_nth g5 (List.getElem?_eq_getElem hlen)
    rw [some_nth hsome n, h] at q6
    cases q6
    exact ⟨_, List.getElem?_eq_getElem hlen, q7⟩
  have own : ∀ {j z : Nat}, j < 32 → z < 64 → (env k t).locate (.sp .shared) 1 (512 * (32768 * rk t + 62 + 8 * ((wp t - 8) / 4) + 4 * r) + nook j z) = some (sm k t.1 (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r + nook j z)) := fun {j z} hj hz => by
    obtain ⟨-, n2, n3, -⟩ := nook_num j hj z hz
    rw [show 512 * (32768 * rk t + 62 + 8 * ((wp t - 8) / 4) + 4 * r) + nook j z = adr t.1 (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r + nook j z) by rw [adr_def]; change _ = rk t * 2 ^ 24 + 1024 + _; omega]
    exact W.set.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)
  refine ⟨ls, ld, u0, by rw [g9]; rfl, fun n l hn => ?_, fun j hj z hz => ?_⟩
  swap
  · obtain ⟨-, n2, n3, -⟩ := nook_num j hj z hz
    obtain ⟨-, -, f3⟩ := tile_lays (m := midMap k C sh) (s := 1) (q := 0) (A := 16) (n := 2048) (by cases sh <;> rfl) (.inl rfl) (by decide) c5 (by rw [hA]; omega)
    obtain ⟨q, q1, q2⟩ := f3 (nook j z) (by omega) (by change _ % 1 < 1; omega)
    obtain ⟨_, _, _, _, _, _, -, d2⟩ := tile_mem2 (m := midMap k C sh) (a0 := ⟨3072, 1, 64, 1⟩) (a1 := ⟨bif sh then 17280 else 122880, 3072, 32, 1⟩) (by cases sh <;> rfl) rfl rfl rfl ⟨rfl, rfl⟩ c5 q1 (by change 64 * _ + 64 ≤ 3072; omega) hroom
    obtain ⟨go, a⟩ := q
    simp only at q2 d2
    obtain ⟨g1, rfl⟩ : ∃ g1, go = some g1 := ⟨_, d2⟩
    have hq : (some a, g1) ∈ L := by rw [← hL]; exact List.mem_filterMap.2 ⟨_, q1, rfl⟩
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hq
    obtain ⟨l, e1, e2⟩ := src hn
    rw [q2, hA, own hj hz] at e2
    have hld : n < ld.length := by rw [mapM_len g6]; exact (List.getElem?_eq_some_iff.1 hn).1
    exact ⟨n, _, List.getElem?_eq_getElem hld, by rw [e1, ← e2]⟩
  obtain ⟨q, q1, q2⟩ := mapM_nth g6 hn
  have q3 : q ∈ L := List.mem_of_getElem? q1
  rw [← hL] at q3
  obtain ⟨⟨go, a⟩, q4, q5⟩ := List.mem_filterMap.1 q3
  obtain ⟨g, rfl, rfl⟩ := Option.map_eq_some_iff.1 q5
  obtain ⟨z, hz, j, hj, b, hb0, d1, d2⟩ := tile_mem2 (m := midMap k C sh) (a0 := ⟨3072, 1, 64, 1⟩) (a1 := ⟨bif sh then 17280 else 122880, 3072, 32, 1⟩) (by cases sh <;> rfl) rfl rfl rfl ⟨rfl, rfl⟩ c5 q4 (by change 64 * _ + 64 ≤ 3072; omega) hroom
  change z < 64 at hz
  change j < 32 at hj
  obtain rfl : b = 0 := by change b < 1 at hb0; omega
  have d2 := Option.some.inj d2
  refine ⟨j, hj, z, hz, ?_, ?_⟩
  · dsimp only at q2
    rw [W.set.global] at q2
    obtain ⟨l', e2, rfl⟩ := Option.map_eq_some_iff.1 q2
    have hA := e2
    obtain ⟨a', A, -, -, -, rfl⟩ := allocLoc_byte e2
    have had := Addr.of hA
    obtain rfl : g = (midMap k C sh).base + (64 * (2 * W.ρ t i 27676 + rk t) + z + 3072 * (192 * W.ρ t i 27612 + (96 * ((wp t - 8) / 4) + firstRow p) + j)) := by
      rw [d2]; change (midMap k C sh).base + ((_ + z) * 1 + _ * 3072) + 0 = _; omega
    obtain ⟨e3, e4⟩ := place_of W.set sh had (by cases sh <;> simp only [Bool.cond_true, Bool.cond_false] at hroom ⊢ <;> omega)
    rw [Job.byte_heap, e3, e4]
    show buf k _ = _
    congr 1
    rw [midB, hks.1]; omega
  · obtain ⟨l0, e1, e3⟩ := src q1
    have e2 : a = 512 * (32768 * rk t + 62 + 8 * ((wp t - 8) / 4) + 4 * r) + nook j z := by
      rw [← nook_at hj hz]
      have : a = swz (midMap k C sh) (sa (rk t) (30720 + 4096 * ((wp t - 8) / 4) + 2048 * r) + ((j * 64 + z) * 1 + 0)) := d1
      rw [this, hA]
      unfold swz
      change _ ^^^ _ / 128 % (64 / 16) * 16 = _
      rw [show 512 * (32768 * rk t + 62 + 8 * ((wp t - 8) / 4) + 4 * r) + ((j * 64 + z) * 1 + 0) = 512 * (32768 * rk t + 62 + 8 * ((wp t - 8) / 4) + 4 * r) + (64 * j + z) by omega]
    rw [e1, ← e3, e2]; exact own hj hz
end Lachesis.MegaMoeEightGpus.Num
