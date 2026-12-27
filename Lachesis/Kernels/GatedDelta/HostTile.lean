import Kernels.GatedDelta.HostMaps

/-! # One 64 × 64 transfer

An index is a row, a column and a byte of that bf16 number. The shared swizzle permutes all 8192 bytes, even if the global coordinates are wholly out of bounds.
-/

namespace Lachesis.GatedDelta
open Front

def idx : List (Nat × Nat × Nat) :=
  (List.range 64).flatMap fun r => (List.range 64).flatMap fun e => (List.range 2).map fun y => (r,e,y)

def spot (r e y : Nat) : Nat := (128 * r + 2 * e + y) ^^^ r % 8 * 16

theorem xor_split {h l x : Nat} (hl : l < 128) (hx : x < 128) : (128 * h + l) ^^^ x = 128 * h + (l ^^^ x) := by
  have e1 : ((128 * h + l) ^^^ x) / 128 = h := by
    change _ / 2 ^ 7 = h
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hx, Nat.xor_zero]; omega
  have e2 : ((128 * h + l) ^^^ x) % 128 = l ^^^ x := by
    change _ % 2 ^ 7 = _
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hx, show (128 * h + l) % 2 ^ 7 = l by omega]
  omega

theorem mem_idx {i : Nat × Nat × Nat} : i ∈ idx ↔ i.1 < 64 ∧ i.2.1 < 64 ∧ i.2.2 < 2 := by
  obtain ⟨r, e, y⟩ := i
  simp [idx]
theorem idx_length : idx.length = 8192 := by simp [idx, List.length_flatMap]
theorem idx_nodup : idx.Nodup := by
  unfold idx
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, List.nodup_range.imp fun {a b} hab => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun e _ => List.nodup_range.map fun a b h => by simpa using h, List.nodup_range.imp fun {a b} hab => ?_⟩
    intro x h1 h2
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, -, h⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h; exact hab h.2.1.symm
  · intro x h1 h2
    obtain ⟨_, -, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨_, -, h2⟩ := List.mem_flatMap.1 h2
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, -, h⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h; exact hab h.1.symm

theorem spot_low {r e y : Nat} (he : e < 64) (hy : y < 2) : spot r e y = 128 * r + ((2 * e + y) ^^^ r % 8 * 16) ∧ ((2 * e + y) ^^^ r % 8 * 16) < 128 := by
  refine ⟨?_, Nat.xor_lt_two_pow (n := 7) (by omega) (by omega)⟩
  unfold spot
  rw [show 128 * r + 2 * e + y = 128 * r + (2 * e + y) by omega, xor_split (by omega) (by omega)]
theorem spot_inj {r e y r' e' y' : Nat} (he : e < 64) (hy : y < 2) (he' : e' < 64) (hy' : y' < 2) (h : spot r e y = spot r' e' y') : r = r' ∧ e = e' ∧ y = y' := by
  obtain ⟨h1, h2⟩ := spot_low (r := r) he hy
  obtain ⟨h1', h2'⟩ := spot_low (r := r') he' hy'
  obtain rfl : r = r' := by omega
  have := congrArg (· ^^^ r % 8 * 16) (show (2 * e + y) ^^^ r % 8 * 16 = (2 * e' + y') ^^^ r % 8 * 16 by omega)
  simp only [Nat.xor_xor_cancel_right] at this
  omega
theorem spot_onto {p : Nat} (hp : p < 8192) : ∃ i ∈ idx, spot i.1 i.2.1 i.2.2 = p := by
  have hl : (p % 128 ^^^ p / 128 % 8 * 16) < 128 := Nat.xor_lt_two_pow (n := 7) (by omega) (by omega)
  refine ⟨(p / 128, (p % 128 ^^^ p / 128 % 8 * 16) / 2, (p % 128 ^^^ p / 128 % 8 * 16) % 2), mem_idx.2 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  dsimp only
  rw [(spot_low (by omega) (by omega)).1, Nat.div_add_mod, Nat.xor_xor_cancel_right]; omega

theorem spot_lt {r e y : Nat} (hr : r < 64) (he : e < 64) (hy : y < 2) : spot r e y < 8192 := by
  obtain ⟨h, h'⟩ := spot_low (r := r) he hy
  omega

theorem swizzle_byte {sh r e y : Nat} (hs : sh % 1024 = 0) (he : e < 64) (hy : y < 2) :
    let l := sh + r * 128 + e * 2 + y
    l ^^^ l / 128 % 8 * 16 = sh + spot r e y := by
  dsimp only
  rw [show sh + r * 128 + e * 2 + y = 128 * (sh / 128 + r) + (2 * e + y) by omega,
    show (128 * (sh / 128 + r) + (2 * e + y)) / 128 % 8 = r % 8 by omega,
    xor_split (by omega) (by omega), (spot_low he hy).1]
  omega

/-- The offset used with the map. Head h splits into parity and quotient on the wide views. -/
def coords (j : Fin 4) (h t u : Nat) : List Int :=
  if j.val < 2 then [↑(64*u), ↑t, ↑(h/2)] else [↑(64*u), ↑t, ↑(h%2), ↑(h/2)]

def gaddr (k : KLaunch) (j : Fin 4) (h t u : Nat) (i : Nat × Nat × Nat) : Nat :=
  let hrow := if j.val < 2 then 16 * (t + i.1) + h / 2 else 32 * (t + i.1) + h
  (tensor j).addr k + 2 * (hrow * 128 + (64 * u + i.2.1)) + i.2.2

theorem view_axes (k : KLaunch) (j : Fin 4) (n : Nat) :
    (view k j n).axes = ⟨128, 2, 64, 1⟩ ::
      if j.val < 2 then [⟨n, 4096, 64, 1⟩, ⟨16, 256, 1, 1⟩]
      else [⟨n, 8192, 64, 1⟩, ⟨2, 256, 1, 1⟩, ⟨16, 512, 1, 1⟩] := by
  fin_cases j <;> rfl

theorem view_ok (k : KLaunch) (j : Fin 4) (n : Nat) : (view k j n).Ok := by
  have span : (view k j n).span = 128 := by fin_cases j <;> rfl
  have atom : (view k j n).atom = 16 := by fin_cases j <;> rfl
  have pad : (view k j n).pad = 0 := by fin_cases j <;> rfl
  have pack : (view k j n).pack = 1 := by fin_cases j <;> rfl
  unfold Tmap.Ok
  rw [view_axes, span, atom, pad, pack, view_align]
  split <;> by_cases hn : 1 < n <;> simp [hn]

theorem view_endsWhole (k : KLaunch) (j : Fin 4) (n : Nat) {u : Nat} (hu : u < 2) :
    (view k j n).endsWhole (↑(64*u : Nat)) := by
  have hp : (view k j n).pack = 1 := by fin_cases j <;> rfl
  unfold Tmap.endsWhole
  rw [view_axes, hp]
  obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  · rfl
  · rfl

private theorem row_zip (rows : Nat) (zs : List Nat) :
    ((List.range rows).flatMap fun r => (List.range 64).map fun e => e :: r :: zs).zipIdx =
    (List.range rows).flatMap fun r => (List.range 64).map fun e => (e :: r :: zs, 64*r + e) := by
  induction rows with
  | zero => simp
  | succ n ih =>
    rw [show List.range (n+1) = _ from @List.range_succ n, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton, List.zipIdx_append, ih]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [List.getElem_zipIdx, List.length_flatMap, Nat.mul_comm]

private theorem view_box (k : KLaunch) (j : Fin 4) (n : Nat) :
    ((view k j n).axes.foldr (fun a qs =>
      qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]]).zipIdx =
    (List.range 64).flatMap fun r => (List.range 64).map fun e =>
      (e :: r :: (if j.val < 2 then [0] else [0, 0]), 64*r + e) := by
  rw [view_axes, ← row_zip]
  split <;> simp [List.range_one,List.flatMap_map]

private theorem view_byte (k : KLaunch) (j : Fin 4) (n h t u r e y : Nat)
    (hh : h < 32) (hu : u < 2) (he : e < 64) :
    let m := view k j n
    let q := e :: r :: (if j.val < 2 then [0] else [0, 0])
    let xs := (((coords j h t u).zip m.axes).zip q).map fun ((c, a), i) => (c + (i * a.step : Nat), a)
    let g := if xs.all fun (x, a) => 0 ≤ x ∧ x < a.size then
      some (m.base + (xs.map fun (x, a) => x.toNat * a.stride).sum) else none
    g.map (· + y) = if t+r < n then some (gaddr k j h t u (r, e, y)) else none := by
  by_cases hj : j.val < 2 <;> by_cases hr : t+r < n <;>
    simp [coords, gaddr, view_axes, view_base, hj, hr] <;> omega

def tile (k : KLaunch) (j : Fin 4) (n h t u sh : Nat) : List (Option Nat × Nat) :=
  idx.map fun i => (if t+i.1 < n then some (gaddr k j h t u i) else none, sh + spot i.1 i.2.1 i.2.2)

/-- The ordered list of global and shared addresses in one copy, with a missing source precisely on the padded rows. -/
theorem Setup.view_bytes {k : KLaunch} {d : KDecoded} (s : Setup k d) (j : Fin 4)
    (n t : Nat) {h u sh : Nat} (hh : h < 32) (hu : u < 2) (hs : sh % 1024 = 0) :
    (view k j n).bytes (coords j h t u) sh = some (tile k j n h t u sh) := by
  let m := view k j n
  let a0 : Axis := ⟨128, 2, 64, 1⟩
  let nn := fun (a : Axis) => (a.box + a.step - 1) / a.step
  let cs := (coords j h t u).modifyHead (· / (m.pack : Int))
  let qs := m.axes.foldr (fun a qs => qs.flatMap fun q => (List.range (nn a)).map (· :: q)) [[]]
  let body := fun (z : List Nat × Nat) =>
    let xs := ((cs.zip m.axes).zip z.1).map fun ((c, a), i) => (c + (i * a.step : Nat), a)
    let g := if xs.all fun (x, a) => 0 ≤ x ∧ x < a.size then
      some (m.base + (xs.map fun (x, a) => x.toNat * a.stride).sum) else none
    (List.range a0.stride).map fun y =>
      let l := sh + z.2 / nn a0 * m.pitch + z.2 % nn a0 * (a0.stride + m.pad) + y
      (g.map (· + y), l ^^^ l / 128 % (m.span / m.atom) * m.atom)
  have ha0 : m.axes.head? = some a0 := by rw [show m.axes = _ from view_axes k j n]; rfl
  have hpack : m.pack = 1 := by fin_cases j <;> rfl
  have hpad : m.pad = 0 := by fin_cases j <;> rfl
  have hatom : m.atom = 16 := by fin_cases j <;> rfl
  have hspan : m.span = 128 := by fin_cases j <;> rfl
  have hcs : cs = coords j h t u := by
    unfold cs
    rw [hpack]
    unfold coords
    split <;> simp
  have hguard : m.Ok ∧ cs.length = m.axes.length ∧
      ((m.base : Int) + ((cs.zip m.axes).map fun (c, a) => c * a.stride).sum) % 16 = 0 := by
    refine ⟨view_ok .., ?_, ?_⟩
    · rw [hcs, show m.axes = _ from view_axes k j n]
      unfold coords
      split <;> rfl
    · have hal : (tensor j).addr k % 16 = 0 := by
        have ha := s.host.aligned (tensor j)
        rw [show (tensor j).align = 16 by fin_cases j <;> rfl] at ha
        exact Nat.mod_eq_zero_of_dvd ha
      rw [hcs, show m.axes = _ from view_axes k j n, show m.base = _ from view_base k j n]
      unfold coords
      split <;> simp <;> omega
  have hb : m.bytes (coords j h t u) sh = some (qs.zipIdx.flatMap body) := by
    unfold Tmap.bytes
    rw [ha0, Option.bind_eq_bind, Option.bind_some]
    rw [show (guard ((coords j h t u).headD 0 % (m.pack : Int) = 0 ∧
        (m.pad = 0 ∨ (coords j h t u).headD 0 % 128 = 0)) : Option Unit) = some () by
      exact ite_eq_left ⟨by simp [hpack], .inl hpad⟩, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [show (guard (m.Ok ∧ ((coords j h t u).modifyHead (· / (m.pack : Int))).length = m.axes.length ∧ _) :
      Option Unit) = some () from ite_eq_left hguard, Option.bind_some]
    rfl
  have hbody (r e : Nat) (he : e < 64) :
      body (e :: r :: (if j.val < 2 then [0] else [0, 0]), 64 * r + e) =
      (List.range 2).map fun y => (if t+r < n then some (gaddr k j h t u (r,e,y)) else none, sh + spot r e y) := by
    have hpitch : m.pitch = 128 := by simp [Tmap.pitch, ha0, a0, hpad, hspan]
    have hn : nn a0 = 64 := by simp [nn, a0]
    have e1 : (64 * r + e) / nn a0 = r := by rw [hn]; omega
    have e2 : (64 * r + e) % nn a0 = e := by rw [hn]; omega
    simp only [body, hcs, e1, e2, hpitch, hspan, hatom, hpad]
    refine List.map_congr_left fun y hy => Prod.ext (view_byte k j n h t u r e y hh hu he) ?_
    exact swizzle_byte hs he (List.mem_range.1 hy)
  unfold tile
  change m.bytes _ _ = _
  rw [hb, show qs.zipIdx = _ from view_box k j n, idx]
  congr 1
  simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map]
  refine List.flatMap_congr fun r _ => List.flatMap_congr fun e he => ?_
  rw [hbody r e (List.mem_range.1 he)]
  rfl

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Setup.view_bytes
