import Kernels.MegaMoe.NumB
import Kernels.MegaMoe.EpiZ2

/-! # A copy of the epilogue's rows, byte by byte: which byte of the rows' buffer goes where -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- A byte's place in the rows' buffer: the 16 bytes of a row stand in an order that turns every second row. -/
def nook (j z : Nat) : Nat := 64 * j + (16 * ((z / 16) ^^^ (j / 2 % 4)) + z % 16)
theorem nook_num : ∀ j < 40, ∀ z < 64, (64 * j + z) % 512 ^^^ (64 * j + z) / 128 % 4 * 16 = nook j z - 512 * (j / 8) ∧ 512 * (j / 8) ≤ nook j z ∧ nook j z < 512 * (j / 8) + 512 ∧ (64 * j + z) / 512 = j / 8 := by decide +kernel
theorem nook_at {A j z : Nat} (hj : j < 40) (hz : z < 64) : (512 * A + (64 * j + z)) ^^^ (512 * A + (64 * j + z)) / 128 % 4 * 16 = 512 * A + nook j z := by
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

def boxL : List (List Nat × Nat) := (([⟨2048, 1, 64, 1⟩, ⟨21120, 2048, 40, 1⟩] : List Axis).foldr (fun a qs => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [([] : List Nat)]).zipIdx
theorem box_ok : (boxL.all fun x => match x with | ([z, j], i) => Nat.beq i (64 * j + z) && Nat.blt z 64 && Nat.blt j 40 | _ => false) = true := by decide +kernel

/-- The tile's bytes, each with its place in shared memory. -/
theorem tile_pairs {B x y A : Nat} {ps : List (Option Nat × Nat)} (h : (poolMap 64 B 40).bytes [(x : Int), (y : Int)] (512 * A) = some ps) {g a : Nat} (hm : (some g, a) ∈ ps) :
    ∃ z < 64, ∃ j < 40, g = B + (x + z) + 2048 * (y + j) ∧ a = 512 * A + nook j z := by
  unfold Tmap.bytes at h
  have ha : (poolMap 64 B 40).axes = [⟨2048, 1, 64, 1⟩, ⟨21120, 2048, 40, 1⟩] := rfl
  have hp : (poolMap 64 B 40).pack = 1 := rfl
  have hb : (poolMap 64 B 40).base = B := rfl
  have hpi : (poolMap 64 B 40).pitch = 64 := rfl
  have hpd : (poolMap 64 B 40).pad = 0 := rfl
  have hs : (poolMap 64 B 40).span = 64 := rfl
  have hat : (poolMap 64 B 40).atom = 16 := rfl
  rw [ha, hp, hb, hpi, hpd, hs, hat] at h
  simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  have h := (Option.some.inj h).symm
  rw [h] at hm
  obtain ⟨⟨q, i⟩, h3, h4⟩ := List.mem_flatMap.1 hm
  obtain ⟨b, h5, h6⟩ := List.mem_map.1 h4
  obtain rfl : b = 0 := Nat.lt_one_iff.1 (List.mem_range.1 h5)
  have hbox := List.all_eq_true.1 box_ok (q, i) h3
  split at hbox
  · rename_i z j i' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at hbox
    obtain ⟨⟨rfl, hz⟩, hj⟩ := hbox
    refine ⟨z, hz, j, hj, ?_⟩
    simp only [List.modifyHead_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Prod.mk.injEq] at h6
    obtain ⟨h7, h8⟩ := h6
    constructor
    · simp only [Option.map_eq_some_iff] at h7
      obtain ⟨g0, h7, rfl⟩ := h7
      split at h7
      swap
      · cases h7
      have h7 := Option.some.inj h7
      simp only [List.sum_cons, List.sum_nil] at h7
      rw [← h7]
      have e1 : ((x : Int) / ((1 : Nat) : Int) + ((z * 1 : Nat) : Int)).toNat = x + z := by simp; omega
      have e2 : ((y : Int) + ((j * 1 : Nat) : Int)).toNat = y + j := by omega
      rw [e1, e2]; omega
    · rw [← h8, ← nook_at hj hz]
      have e3 : 512 * A + (64 * j + z) / ((64 + 1 - 1) / 1) * 64 + (64 * j + z) % ((64 + 1 - 1) / 1) * (1 + 0) + 0 = 512 * A + (64 * j + z) := by norm_num; omega
      rw [e3]
  · cases hbox

theorem some_at' {ps : List (Option Nat × Nat)} (h : ∀ p ∈ ps, p.1.isSome) (u : Nat) : (ps.filterMap (·.1))[u]? = ps[u]?.bind (·.1) := by
  induction ps generalizing u with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h p (.head _))
    rw [List.filterMap_cons_some ha]
    cases u with
    | zero => simp [ha]
    | succ u => simpa using ih (fun q hq => h q (.tail _ hq)) u

/-- **What a copy writes, byte by byte, and from where.** -/
theorem cp_pairs (TN : Totals W N) {i p r : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : (p, 7, r) ∈ useL) (hpc : W.pc t i = p) :
    ∃ (ls ld : List Loc) (v : Val), rc = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩ ∧
      ∀ (n : Nat) (l : Loc), ld[n]? = some l → ∃ j < 40, ∃ z < 64, k.allocLoc 1 (bufA k + midB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) (120 * ((wp t - 8) / 4) + cpRow p + j) z) = some l ∧ ls[n]? = some (sm t.1 (17408 + 5120 * ((wp t - 8) / 4) + 2560 * r + nook j z)) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨hw, -, h24⟩ := comes_at hi hp hx hpc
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
  have hst := List.all_eq_true.1 stores_ok p (List.mem_range.2 (hpc ▸ N.lt))
  unfold MegaMoe.storeOk at hst
  rw [hl] at hst
  simp only [Bool.and_eq_true] at hst
  obtain ⟨-, hst⟩ := hst
  split at hst
  swap
  · cases hst
  rename_i c0 c1 hcs
  simp only [List.cons.injEq, and_true] at hcs
  subst hcs
  simp only [Bool.and_eq_true, Option.any_eq_true] at hst
  obtain ⟨⟨⟨⟨td, a1, a2⟩, -⟩, -⟩, -⟩ := hst
  have hvd : (W.st t i).val (env k d t) dst = some (2 ^ 42 + 2359296) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact a1), ← strip_eval, sameT_eq a2]; rfl
  obtain ⟨m, hm, hlen, hroom, hmm⟩ := mid_map (k := k) (C := C)
  have htm := Setup.tmap (t := t) W.set hm
  obtain ⟨vd, vs, vm, ps, ls, ld, lf, sg, u0, u1, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := N.rec_bulk hl' hv (.inr fun v hvv => by rw [ite_eq_right (by decide), hvd] at hvv; cases hvv; rw [htm]; rfl)
  rw [hvd] at b1; cases b1
  rw [ha] at b2; cases b2
  cases b3
  cases b8
  rw [ite_eq_right (by decide), htm, Env.copies_tile] at b4
  simp only [show ¬(Win.sp Space.shared = Win.sp Space.global) by decide, ite_false] at b4
  replace b4 := bind_iff.1 b4; obtain ⟨cs, c2, b4⟩ := b4
  replace b4 := bind_iff.1 b4; obtain ⟨m', c3, b4⟩ := b4
  cases c3
  replace b4 := bind_iff.1 b4; obtain ⟨_, -, b4⟩ := b4
  replace b4 := bind_iff.1 b4; obtain ⟨_, c4, b4⟩ := b4
  replace b4 := bind_iff.1 b4; obtain ⟨ps0, c5, b4⟩ := b4
  cases b4
  have hsome : ∀ x ∈ ps0.filterMap (fun (x : Option Nat × Nat) => x.1.map (some x.2, ·)), x.1.isSome := fun x hx => by
    obtain ⟨y, -, h2⟩ := List.mem_filterMap.1 hx
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 h2; rfl
  generalize hL : ps0.filterMap (fun (x : Option Nat × Nat) => x.1.map (some x.2, ·)) = L at b5 b6 b7 b9 hsome
  have f1 : L.filter (fun x => x.1.isSome) = L := List.filter_eq_self.2 hsome
  have f2 : L.filter (fun x => !x.1.isSome) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hsome x hx]
  rw [f1] at b5 b6
  rw [f2] at b7
  cases b7
  refine ⟨ls, ld, u0, by rw [b9]; rfl, fun n l hn => ?_⟩
  have hm : p ∈ rowCp := by
    have : (useL.all fun x => !Nat.beq x.2.1 7 || inB rowCp x.1) = true := by decide +kernel
    exact inB_iff.1 (by simpa using List.all_eq_true.1 this _ hx)
  have hpath : within path1 (W.pc t i) = true := by
    rw [hpc]; have : ∀ p ∈ rowCp, within path1 p = true := by decide
    exact this _ hm
  obtain ⟨n0, -, -, hb, hs, -, hw'⟩ := epi_job TN hi hp (.inl hpath)
  have h24' : 24 ≤ W.pc t i := hpc ▸ h24
  have hf := (fit hi.le hp h24').1
  have h284 : W.ρ t i 284 = wp t := hf.base 284 rfl
  have hrk := rk_lt t
  -- the coordinates
  have hc := List.all_eq_true.1 copy_terms p hm
  rw [hl] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨t0, a1, a2⟩, t1, a3, a4⟩ := And.imp (Option.any_eq_true _ _).1 (Option.any_eq_true _ _).1 hc
  have hrow : cpRow p ≤ 80 := by unfold cpRow; cases Nat.beq p 3622 <;> cases Nat.beq p 4257 <;> decide
  have v0 : (W.st t i).val (env k d t) c0 = some (64 * (2 * W.ρ t i 23532 + rk t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) c0 = some t0 by rw [show (W.st t i).pc = p from hpc]; exact a1), ← strip_eval, sameT_eq a2]
    simp only [Term.eval, orT_eval rfl (rank_at hi hp h24') (show W.ρ t i 23532 < 16 by omega) hrk, op_shl _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide)]
    congr 1; omega
  have v1 : (W.st t i).val (env k d t) c1 = some (240 * W.ρ t i 23468 + (120 * ((wp t - 8) / 4) + cpRow p)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) c1 = some t1 by rw [show (W.st t i).pc = p from hpc]; exact a3), ← strip_eval, sameT_eq a4]
    unfold Epi.rowsT
    cases h0 : Nat.beq (cpRow p) 0 with
    | true => rw [Nat.beq_eq] at h0; simp only [Bool.cond_true, Term.eval, hfT_eval h284 hw', b240_eval true rfl hb, op_add]; congr 1; omega
    | false => simp only [Bool.cond_false, Term.eval, hfT_eval h284 hw', b240_eval true rfl hb, op_add]; congr 1; omega
  have hcs : cs = [((64 * (2 * W.ρ t i 23532 + rk t) : Nat) : Int), ((240 * W.ρ t i 23468 + (120 * ((wp t - 8) / 4) + cpRow p) : Nat) : Int)] := by
    simp only [List.mapM_cons, List.mapM_nil, v0, v1, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at c2
    rw [← c2, toInt_small (by decide) (by omega), toInt_small (by decide) (by omega)]
  obtain ⟨q, q1, q2⟩ := mapM_nth b6 hn
  have q3 : q ∈ L := List.mem_of_getElem? q1
  rw [← hL] at q3
  obtain ⟨⟨go, a⟩, q4, q5⟩ := List.mem_filterMap.1 q3
  obtain ⟨g, rfl, rfl⟩ := Option.map_eq_some_iff.1 q5
  rw [hcs, hmm] at c5
  have hA : sa (rk t) (17408 + 5120 * ((wp t - 8) / 4) + 2560 * r) = 512 * (32768 * rk t + 36 + 10 * ((wp t - 8) / 4) + 5 * r) := by unfold sa; omega
  obtain ⟨z, hz, j, hj, e1, e2⟩ := tile_pairs (A := 32768 * rk t + 36 + 10 * ((wp t - 8) / 4) + 5 * r) (by rw [← hA]; exact c5) q4
  refine ⟨j, hj, z, hz, ?_, ?_⟩
  · rw [← W.set.global t, ← q2, e1]
    congr 1
    show bufA k + midB _ _ _ _ _ = Arr.addr k .buffer + 246465792 + _ + _
    unfold midB; change bufA k + _ = bufA k + _ + _ + _; omega
  · have hlen : n < ls.length := by
      rw [mapM_len b5]
      have := some_at' hsome n
      rw [q1] at this
      exact (List.getElem?_eq_some_iff.1 this).1
    obtain ⟨a', q6, q7⟩ := mapM_nth b5 (List.getElem?_eq_getElem hlen)
    rw [some_at' hsome n, q1] at q6
    cases q6
    rw [List.getElem?_eq_getElem hlen, ← q7, e2]
    have hs : smBytes = 205940 := rfl
    have hr2 : r < 2 := by have := List.all_eq_true.1 uses_num _ hx; rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this; exact this.1
    obtain ⟨-, n2, n3, -⟩ := nook_num j hj z hz
    have hw16 := W.wp_lt t
    rw [show 512 * (32768 * rk t + 36 + 10 * ((wp t - 8) / 4) + 5 * r) + nook j z = adr t.1 (17408 + 5120 * ((wp t - 8) / 4) + 2560 * r + nook j z) by rw [adr_def]; change _ = rk t * 2 ^ 24 + 1024 + _; omega]
    exact W.set.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.cp_pairs
