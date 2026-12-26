import Kernels.MoeGemmSecond.Alloc
import Proofs.Kit.TensorRows
import Proofs.Kit.Copy
import Proofs.Kit.Copy

/-! # The bytes of a tile

A tile within its matrix has as many bytes as its box; each comes from the matrix, and together they fill the shared memory from the tile's address on, swizzled within rows of 128 bytes or not at all.
-/

namespace Lachesis.MoeGemmSecond
open Front
open Flow (State)

theorem xor_low {u v t : Nat} (hv : v < 128) (ht : t < 128) : (128 * u + v) ^^^ t = 128 * u + (v ^^^ t) := by
  have h1 : ((128 * u + v) ^^^ t) / 2 ^ 7 = u := by rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (show t < 2 ^ 7 from ht), Nat.xor_zero]; omega
  have h2 : ((128 * u + v) ^^^ t) % 2 ^ 7 = v ^^^ t := by rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (show t < 2 ^ 7 from ht), show (128 * u + v) % 2 ^ 7 = v by omega]
  omega

/-- Swizzling a byte `b` past an address of enough zeros swizzles `b` alone. -/
theorem xor_past {A b S : Nat} (h0 : A % 128 = 0) (hS : S = 8 ∧ A / 128 % 8 = 0 ∨ S = 1) : (A + b) ^^^ (A + b) / 128 % S * 16 = A + (b ^^^ b / 128 % S * 16) := by
  have e1 : (A + b) / 128 % S = b / 128 % S := by rcases hS with ⟨rfl, h⟩ | rfl <;> omega
  have ht : b / 128 % S * 16 < 128 := by rcases hS with ⟨rfl, h⟩ | rfl <;> omega
  rw [e1]
  generalize b / 128 % S * 16 = t at ht
  rw [show A + b = 128 * (A / 128 + b / 128) + b % 128 by omega, xor_low (Nat.mod_lt _ (by decide)) ht]
  conv_rhs => rw [show b = 128 * (b / 128) + b % 128 by omega, xor_low (Nat.mod_lt _ (by decide)) ht]
  omega

/-- A map of two axes whose rows are packed 128 bytes or not swizzled. -/
structure Plane where
  (base cols elem box0 rows pitch box1 span : Nat)
def Plane.map (p : Plane) : Tmap := { base := p.base, axes := [⟨p.cols, p.elem, p.box0, 1⟩, ⟨p.rows, p.pitch, p.box1, 1⟩], span := p.span, atom := 16 }

namespace Plane
variable (p : Plane)

/-- Byte `b` of sample `(q0, q1)` of the tile at `(x, y)`: where it is in the matrix, and in the packed tile. -/
def from_ (x y q0 q1 b : Nat) : Nat := p.base + ((x + q0) * p.elem + (y + q1) * p.pitch) + b
def lin (sh q0 q1 b : Nat) : Nat := sh + q1 * (p.box0 * p.elem) + q0 * p.elem + b
def swz (l : Nat) : Nat := l ^^^ l / 128 % (p.span / 16) * 16

theorem index {B1 B0 i : Nat} {q : List Nat} : ((List.range B1).flatMap fun q1 => (List.range B0).map fun q0 => [q0, q1])[i]? = some q ↔ ∃ q1 < B1, ∃ q0 < B0, i = q1 * B0 + q0 ∧ q = [q0, q1] := by
  induction B1 generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl : ((List.range n).flatMap fun q1 => (List.range B0).map fun q0 => [q0, q1]).length = n * B0 := by simp [List.length_flatMap]
    rw [List.getElem?_append, hl]
    split
    · rename_i hi
      rw [ih]
      constructor
      · rintro ⟨q1, h1, q0, h0, h⟩; exact ⟨q1, by omega, q0, h0, h⟩
      · rintro ⟨q1, h1, q0, h0, rfl, rfl⟩
        refine ⟨q1, ?_, q0, h0, rfl, rfl⟩
        by_contra hn
        obtain rfl : q1 = n := by omega
        omega
    · rename_i hi
      simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_range]
      constructor
      · rintro ⟨q0, h0, rfl⟩
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h0
        simp only [List.length_range, List.getElem_range] at h1 h2
        exact ⟨n, by omega, q0, by omega, by omega, rfl⟩
      · rintro ⟨q1, h1, q0, h0, rfl, rfl⟩
        obtain rfl : q1 = n := by
          by_contra hn
          have := Nat.mul_le_mul_right B0 (show q1 + 1 ≤ n by omega)
          rw [Nat.add_mul] at this; omega
        exact ⟨q0, by rw [Nat.add_sub_cancel_left]; exact List.getElem?_range h0, rfl⟩

/-- What a tile within the matrix asks. -/
structure Fits (x y sh : Nat) : Prop where
  ok : p.map.Ok
  align : (p.base + (x * p.elem + y * p.pitch)) % 16 = 0
  inx : x + p.box0 ≤ p.cols
  iny : y + p.box1 ≤ p.rows
  row : p.span ≤ p.box0 * p.elem

theorem bytes_eq {x y sh : Nat} (h : p.Fits x y sh) : ∃ ps, p.map.bytes [(x : Int), (y : Int)] sh = some ps ∧ ps.length = p.box1 * (p.box0 * p.elem) ∧
    ∀ z, z ∈ ps ↔ ∃ q1 < p.box1, ∃ q0 < p.box0, ∃ b < p.elem, z = (some (p.from_ x y q0 q1 b), p.swz (p.lin sh q0 q1 b)) := by
  have hpitch : p.map.pitch = p.box0 * p.elem := by
    simp only [Tmap.pitch, map, List.head?_cons, Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.div_one, Nat.add_zero]
    exact Nat.max_eq_left h.row
  have hal : ((p.map.base : Int) + ((([(x : Int), (y : Int)].modifyHead (· / (p.map.pack : Int))).zip p.map.axes).map fun (c, a) => c * a.stride).sum) % 16 = 0 := by
    have := h.align
    simp only [map, List.modifyHead_cons, Nat.cast_one, Int.ediv_one, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast at *; omega
  let qs := (List.range p.box1).flatMap fun q1 => (List.range p.box0).map fun q0 => [q0, q1]
  let a0 : Axis := ⟨p.cols, p.elem, p.box0, 1⟩
  let nn := fun (a : Axis) => (a.box + a.step - 1) / a.step
  let cs := [(x : Int), (y : Int)].modifyHead (· / (p.map.pack : Int))
  let qs' := p.map.axes.foldr (fun a qs => qs.flatMap fun q => (List.range (nn a)).map (· :: q)) [[]]
  let body := fun (z : List Nat × Nat) =>
    let xs := ((cs.zip p.map.axes).zip z.1).map fun ((c, a), j) => (c + (j * a.step : Nat), a)
    let g := if xs.all fun (x, a) => 0 ≤ x ∧ x < a.size then some (p.map.base + (xs.map fun (x, a) => x.toNat * a.stride).sum) else none
    (List.range a0.stride).map fun b =>
      let l := sh + z.2 / nn a0 * p.map.pitch + z.2 % nn a0 * (a0.stride + p.map.pad) + b
      (g.map (· + b), l ^^^ l / 128 % (p.map.span / p.map.atom) * p.map.atom)
  have hqs : qs' = qs := by
    simp only [qs', qs, map, List.foldr_cons, List.foldr_nil, nn, Nat.add_sub_cancel, Nat.div_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
  have hb : p.map.bytes [(x : Int), (y : Int)] sh = some (qs'.zipIdx.flatMap body) := by
    unfold Tmap.bytes
    rw [show p.map.axes.head? = some a0 from rfl, Option.bind_eq_bind, Option.bind_some]
    rw [show (guard (([(x : Int), (y : Int)].headD 0) % (p.map.pack : Int) = 0 ∧ (p.map.pad = 0 ∨ ([(x : Int), (y : Int)].headD 0) % 128 = 0)) : Option Unit) = some () by
      exact ite_eq_left ⟨by simp [map], .inl rfl⟩, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [show (guard (p.map.Ok ∧ ([(x : Int), (y : Int)].modifyHead (· / (p.map.pack : Int))).length = p.map.axes.length ∧ _) : Option Unit) = some () from ite_eq_left ⟨h.ok, rfl, hal⟩, Option.bind_some]
    rfl
  have hbody (q1 q0 : Nat) (h1 : q1 < p.box1) (h0 : q0 < p.box0) : body ([q0, q1], q1 * p.box0 + q0) = (List.range p.elem).map fun b => (some (p.from_ x y q0 q1 b), p.swz (p.lin sh q0 q1 b)) := by
    have hin := h.inx; have hiny := h.iny
    have e1 : (q1 * p.box0 + q0) / p.box0 = q1 := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h0, Nat.add_zero]
    have e2 : (q1 * p.box0 + q0) % p.box0 = q0 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    have hxs : ((cs.zip p.map.axes).zip [q0, q1]).map (fun ((c, a), j) => (c + (j * a.step : Nat), a)) = [(((x + q0 : Nat) : Int), a0), (((y + q1 : Nat) : Int), ⟨p.rows, p.pitch, p.box1, 1⟩)] := by
      simp [cs, map, a0]
    simp only [body, hxs, nn, a0, Nat.add_sub_cancel, Nat.div_one, e1, e2, hpitch]
    have hall : ([(((x + q0 : Nat) : Int), a0), (((y + q1 : Nat) : Int), (⟨p.rows, p.pitch, p.box1, 1⟩ : Axis))].all fun (x, a) => decide (0 ≤ x ∧ x < a.size)) = true := by
      simp [a0]; omega
    rw [hall]
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.toNat_natCast, Nat.add_zero, Option.map_some]
    rfl
  refine ⟨_, hb, ?_, fun z => ?_⟩
  · rw [hqs, List.length_flatMap]
    have : ∀ z ∈ qs.zipIdx, (body z).length = p.elem := fun z _ => by simp [body, a0]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate_nat, List.length_zipIdx]
    simp [qs, List.length_flatMap, Nat.mul_assoc]
  · rw [hqs]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨⟨q, i⟩, hq, hz⟩
      obtain ⟨q1, h1, q0, h0, rfl, rfl⟩ := index.1 (List.mem_zipIdx_iff_getElem?.1 hq)
      rw [hbody q1 q0 h1 h0] at hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      exact ⟨q1, h1, q0, h0, b, List.mem_range.1 hb, rfl⟩
    · rintro ⟨q1, h1, q0, h0, b, hb, rfl⟩
      refine ⟨([q0, q1], q1 * p.box0 + q0), List.mem_zipIdx_iff_getElem?.2 (index.2 ⟨q1, h1, q0, h0, rfl, rfl⟩), ?_⟩
      rw [hbody q1 q0 h1 h0]
      exact List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩

/-- Swizzling keeps a row of 128 bytes, and undoes itself. -/
theorem swz_row (l : Nat) (hs : 0 < p.span / 16 ∧ p.span / 16 ≤ 8) : p.swz l / 128 = l / 128 ∧ p.swz (p.swz l) = l := by
  have hm : l / 128 % (p.span / 16) * 16 < 2 ^ 7 := by have := Nat.mod_lt (l / 128) hs.1; omega
  have e : p.swz l / 128 = l / 128 := by
    change (l ^^^ _) / 2 ^ 7 = l / 2 ^ 7
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hm, Nat.xor_zero]
  refine ⟨e, ?_⟩
  change p.swz l ^^^ p.swz l / 128 % (p.span / 16) * 16 = l
  rw [e]; exact Nat.xor_xor_cancel_right l _

/-- The tile's bytes in shared memory are those from its address on. -/
theorem shared_all {x y sh : Nat} (h : p.Fits x y sh) (hs : 0 < p.span / 16 ∧ p.span / 16 ≤ 8) (h1 : sh % 128 = 0) (h2 : p.box1 * (p.box0 * p.elem) % 128 = 0) {ps} (hb : p.map.bytes [(x : Int), (y : Int)] sh = some ps) (v : Nat) :
    (∃ z ∈ ps, z.2 = v) ↔ sh ≤ v ∧ v < sh + p.box1 * (p.box0 * p.elem) := by
  obtain ⟨ps', hb', -, hm⟩ := p.bytes_eq h
  cases hb.symm.trans hb'
  have range (q1 q0 b : Nat) (h1 : q1 < p.box1) (h0 : q0 < p.box0) (hb : b < p.elem) : q1 * (p.box0 * p.elem) + q0 * p.elem + b < p.box1 * (p.box0 * p.elem) := by
    have g0 := Nat.mul_le_mul_right p.elem (show q0 + 1 ≤ p.box0 from h0)
    have g1 := Nat.mul_le_mul_right (p.box0 * p.elem) (show q1 + 1 ≤ p.box1 from h1)
    rw [Nat.add_mul, Nat.one_mul] at g0 g1; omega
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨q1, h1', q0, h0, b, hb, rfl⟩ := (hm z).1 hz
    have r := range q1 q0 b h1' h0 hb
    have := (p.swz_row (p.lin sh q0 q1 b) hs).1
    simp only [lin] at this ⊢
    omega
  · rintro ⟨l1, l2⟩
    have hr := p.swz_row v hs
    let L := p.swz v
    have hL : sh ≤ L ∧ L < sh + p.box1 * (p.box0 * p.elem) := by have := hr.1; simp only [L]; omega
    have hW : 0 < p.box0 * p.elem := by by_contra h; have : p.box0 * p.elem = 0 := by omega
                                        rw [this, Nat.mul_zero] at hL; omega
    have he : 0 < p.elem := Nat.pos_of_mul_pos_left hW
    let u := L - sh
    have hu : u < p.box1 * (p.box0 * p.elem) := by omega
    have hq1 : u / (p.box0 * p.elem) < p.box1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu)
    have hq0 : u % (p.box0 * p.elem) / p.elem < p.box0 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ hW) (Nat.mul_comm _ _))
    refine ⟨(some (p.from_ x y (u % (p.box0 * p.elem) / p.elem) (u / (p.box0 * p.elem)) (u % (p.box0 * p.elem) % p.elem)), v), (hm _).2 ⟨_, hq1, _, hq0, u % (p.box0 * p.elem) % p.elem, Nat.mod_lt _ he, ?_⟩, rfl⟩
    have e : p.lin sh (u % (p.box0 * p.elem) / p.elem) (u / (p.box0 * p.elem)) (u % (p.box0 * p.elem) % p.elem) = L := by
      have e1 := Nat.div_add_mod u (p.box0 * p.elem); have e2 := Nat.div_add_mod (u % (p.box0 * p.elem)) p.elem
      rw [Nat.mul_comm] at e1 e2
      unfold lin; omega
    rw [e]; exact congrArg _ hr.2.symm

end Plane

/-! ## The steps -/

section
variable {env : Env Reg Loc} {s : State}

theorem filter_some {ps : List (Option Nat × Nat)} (h : ∀ p ∈ ps, p.1.isSome) : ps.filter (·.1.isSome) = ps ∧ ps.filter (·.1.isNone) = [] := by
  refine ⟨List.filter_eq_self.2 h, List.filter_eq_nil_iff.2 fun p hp => ?_⟩
  have := h p hp; cases e : p.1 <;> simp [e] at this ⊢

/-- What a tile's load does. -/
theorem load_step {dst src mb cx cy : Src Reg} {g : Bool} {D S B X Y r q : Nat} {mp : Tmap} {ps : List (Option Nat × Nat)} {ls ls' lm : Fp}
    (hD : s.val env dst = some D) (hS : s.val env src = some S) (hB : s.val env mb = some B) (hX : s.val env cx = some X) (hY : s.val env cy = some Y)
    (hm : env.tmap S = some mp) (hal : (env.locate (.sp .global) mp.align mp.base).isSome) (hi : mp.im2col = none) (hd : (env.locate .cluster 128 D).isSome)
    (hps : mp.bytes [toInt 32 X, toInt 32 Y] D = some ps) (hall : ∀ p ∈ ps, p.1.isSome) (hls : (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ls)
    (hld : ps.mapM (fun p => env.locate .cluster 1 p.2) = some ls') (hr : env.rank D = some r) (hq : env.rank B = some q) (hg : route g r q = q) (hself : route g q q = q ∧ env.mapa B q = some B) (hlm : env.mbar .cluster B = some lm) :
    ∀ told pick, Instr.step env s told pick (.cpBulk .cluster (.sp .global) dst src (.tile [[cx, cy]]) (some mb) none g) =
      some (⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) (told.unit 0 1)⟩, ⟨ls', .copy 0⟩, .signal lm (.mb 0 (-(ps.length : Int))) (told.unit 0 2)]]⟩, s.adv) := by
  obtain ⟨f1, f2⟩ := filter_some hall
  have hbar : (if g then env.mapa B (route g q q) else some B) = some B := by split <;> [rw [hself.1, hself.2]; rfl]
  intro told pick
  cases g <;> simp [Instr.step, Env.copies, Env.dests, Option.or_none, List.partition_eq_filter_filter, filterMap_filter_isSome,
    not_comp_isSome, hD, hS, hB, hX, hY, hm, hal, hi, hd, hps, hls, hld, f1, f2, hr, hq, hg, hself.1, hself.2, hlm]

/-- What a tile's store does. -/
theorem store_step {dst src cx cy : Src Reg} {D S X Y : Nat} {mp : Tmap} {ps : List (Option Nat × Nat)} {ls ls' : Fp}
    (hD : s.val env dst = some D) (hS : s.val env src = some S) (hX : s.val env cx = some X) (hY : s.val env cy = some Y)
    (hm : env.tmap D = some mp) (hal : (env.locate (.sp .global) mp.align mp.base).isSome) (hi : mp.im2col = none) (hd : (env.locate (.sp .shared) 128 S).isSome) (hpad : mp.pad = 0) (hpos : 0 ≤ toInt 32 X ∧ 0 ≤ toInt 32 Y) (he : mp.endsWhole (toInt 32 X) = true)
    (hps : mp.bytes [toInt 32 X, toInt 32 Y] S = some ps) (hls : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM (env.locate (.sp .shared) 1) = some ls) (hld : (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ls') :
    ∀ told pick, Instr.step env s told pick (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [[cx, cy]]) none none false) = some (⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) (told.unit 0 1)⟩, ⟨ls', .copy 0⟩]]⟩, s.adv) := by
  intro told pick
  simp [Instr.step, Env.copies, Env.dests, Option.or_none, List.partition_eq_filter_filter, not_comp_isSome, storePairs_some, storePairs_none, storePairs_src, storePairs_dst,
    hD, hS, hX, hY, hm, hal, hi, hd, hpad, hpos.1, hpos.2, he, hps, hls, hld]
end
end Lachesis.MoeGemmSecond
