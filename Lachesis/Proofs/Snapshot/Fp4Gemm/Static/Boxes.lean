import Proofs.Kit.Launch
import Proofs.Kit.TensorRows
import Mathlib.Data.List.Perm.Lattice
import Mathlib.Tactic.Ring

/-! # What a tensor map's box boxByte

A box lays its elements out row by row, and a swizzle moves each 16 bytes within a row of 128. `Lays`: the pairs that `Tmap.bytes` lists are,
in some order, one for each of `total` places of shared memory, with the tensor's byte there (`boxByte`) or none outside the tensor. What a
copy reads, writes, fills with zeros and counts follows from it. -/
namespace Lachesis.Static

/-! ## Lists by rows -/

theorem grid_range {A : Type} {m n : Nat} {f : Nat → Nat → A} : ((List.range m).flatMap fun r => (List.range n).map (f r)) =
    (List.range (m * n)).map fun i => f (i / n) (i % n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,ih,Nat.succ_mul,List.range_add,List.map_append,List.map_map,List.flatMap_singleton]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.mp hj
    simp only [Function.comp]
    rw [Nat.mul_comm m n,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.add_zero]

theorem grid_length {A : Type} {m n : Nat} {f : Nat → Nat → A} : ((List.range m).flatMap fun r => (List.range n).map (f r)).length = m * n := by
  rw [grid_range]; simp

theorem grid_get {A : Type} {m n r c : Nat} {f : Nat → Nat → A} (hr : r < m) (hc : c < n) :
    ((List.range m).flatMap fun r => (List.range n).map (f r))[n * r + c]? = some (f r c) := by
  have lt : n * r + c < m * n := by have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hr); rw [Nat.mul_succ,Nat.mul_comm n m] at this; omega
  rw [grid_range,List.getElem?_map,List.getElem?_range lt,Option.map_some,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt hc,Nat.mod_eq_of_lt hc,
    Nat.add_zero]

/-- A list by rows, each element of which has an image. -/
theorem mapM_grid {B C : Type} {f : B → Option C} {m n : Nat} {a : Nat → Nat → B} {g : Nat → Nat → C} (each : ∀ r c, r < m → c < n → f (a r c) = some (g r c)) :
    ((List.range m).flatMap fun r => (List.range n).map (a r)).mapM f = some ((List.range m).flatMap fun r => (List.range n).map (g r)) := by
  rw [grid_range,grid_range,List.mapM_map]
  refine Front.mapM_some fun i hi => ?_
  have hi := List.mem_range.mp hi
  have pos : 0 < n := Nat.pos_of_ne_zero fun z => by rw [z] at hi; omega
  exact each _ _ ((Nat.div_lt_iff_lt_mul pos).mpr hi) (Nat.mod_lt _ pos)

/-! ## The swizzle -/

/-- Where a swizzle over `w` lines puts byte `x`: each 16 bytes move within their line of 128. -/
def swizzled (w x : Nat) : Nat := x ^^^ (x / 128 % w * 16)

section
variable {w x s : Nat} (pos : 0 < w) (few : w ≤ 8)
include pos few

theorem swizzled_line : swizzled w x / 128 = x / 128 := by
  have := Nat.mod_lt (x / 128) pos
  change (x ^^^ _) / 2^7 = x / 2^7
  rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt (by omega : x / 128 % w * 16 < 2^7),Nat.xor_zero]

theorem swizzled_twice : swizzled w (swizzled w x) = x := by
  rw [show swizzled w (swizzled w x) = swizzled w x ^^^ (swizzled w x / 128 % w * 16) from rfl,swizzled_line pos few]
  exact Nat.xor_xor_cancel_right x _

theorem swizzled_lt {total : Nat} (whole : total % 128 = 0) (h : x < total) : swizzled w x < total := by
  have := swizzled_line (x := x) pos few; omega

/-- A buffer that starts at whole lines of the swizzle is swizzled within itself. -/
theorem swizzled_shift (al : s % (128 * w) = 0) : swizzled w (s + x) = s + swizzled w x := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero al
  have low {a m : Nat} (hm : m < 128) : a ^^^ m = a / 128 * 128 + (a % 128 ^^^ m) := by
    have hi : (a ^^^ m) / 2^7 = a / 2^7 := by rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt hm,Nat.xor_zero]
    have lo : (a ^^^ m) % 2^7 = a % 2^7 ^^^ m := by rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hm]
    change _ = a / 2^7 * 2^7 + (a % 2^7 ^^^ m); omega
  have line : (128 * w * k + x) / 128 = w * k + x / 128 := by rw [Nat.mul_assoc,Nat.mul_add_div (by decide)]
  have rest : (128 * w * k + x) % 128 = x % 128 := by rw [Nat.mul_assoc,Nat.mul_add_mod]
  have := Nat.mod_lt (x / 128) pos
  unfold swizzled
  rw [low (by rw [line,Nat.mul_add_mod]; omega),low (a := x) (by omega),line,rest,Nat.mul_add_mod,Nat.mul_assoc]; omega

theorem swizzled_perm {total : Nat} (whole : total % 128 = 0) : ((List.range total).map (swizzled w)).Perm (List.range total) := by
  have inj : Function.Injective (swizzled w) := fun a b e => by rw [← swizzled_twice (x := a) pos few,e,swizzled_twice pos few]
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.map inj) List.nodup_range).mpr fun a => ?_
  simp only [List.mem_map,List.mem_range]
  exact ⟨fun ⟨_,h,e⟩ => e ▸ swizzled_lt pos few whole h,fun h => ⟨_,swizzled_lt pos few whole h,swizzled_twice pos few⟩⟩
end

/-! ## Boxes -/

/-- How many elements a box takes along an axis. -/
def taken (a : Axis) : Nat := (a.box + a.step - 1) / a.step

/-- The digits of a box's `i`-th element, the first axis fastest. -/
def digits : List Axis → Nat → List Nat
  | [], _ => []
  | a :: as, i => i % taken a :: digits as (i / taken a)

theorem elements (as : List Axis) : as.foldr (fun a qs => qs.flatMap fun q => (List.range (taken a)).map (· :: q)) [[]] =
    (List.range (as.map taken).prod).map (digits as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldr_cons,ih,List.flatMap_map,grid_range (f := fun r c => c :: digits as r),List.map_cons,List.prod_cons,Nat.mul_comm]; rfl

/-- The tensor's byte in place `j` of a box at `cs`, whose elements are `s` bytes and whose swizzle spans `w` lines; none outside the tensor. -/
def boxByte (m : Tmap) (s w : Nat) (cs : List Int) (j : Nat) : Option Nat :=
  let x := swizzled w j
  let xs := (((cs.modifyHead (· / (m.pack : Int))).zip m.axes).zip (digits m.axes (x / s))).map fun ((c,a),d) => (c + (d * a.step : Nat),a)
  (if xs.all fun (x,a) => 0 ≤ x ∧ x < a.size then some (m.base + (xs.map fun (x,a) => x.toNat * a.stride).sum) else none).map (· + x % s)

/-- **What a box puts at the `total` places from `sh`**: the tensor's byte at `f j` in place `j`, once each. -/
def Lays (m : Tmap) (cs : List Int) (sh total : Nat) (f : Nat → Option Nat) : Prop :=
  ∀ ps, m.bytes cs sh = some ps → ps.Perm ((List.range total).map fun j => (f j,sh + j))

variable {m : Tmap} {cs : List Int} {sh total : Nat} {f : Nat → Option Nat} {ps : List (Option Nat × Nat)}

theorem Lays.mem (h : Lays m cs sh total f) (got : m.bytes cs sh = some ps) {p : Option Nat × Nat} : p ∈ ps ↔ ∃ j < total, p = (f j,sh + j) := by
  rw [(h _ got).mem_iff]; simp [eq_comm]
theorem Lays.length (h : Lays m cs sh total f) (got : m.bytes cs sh = some ps) : ps.length = total := by simpa using (h _ got).length_eq
theorem Lays.congr {g : Nat → Option Nat} (h : Lays m cs sh total f) (e : ∀ j < total, f j = g j) : Lays m cs sh total g := fun _ got =>
  (h _ got).trans (.of_eq (List.map_congr_left fun j hj => by rw [e j (List.mem_range.mp hj)]))

theorem bytes_some {a : Axis} (head : m.axes.head? = some a) (ok : m.Ok) (pad : m.pad = 0) (whole : cs.headD 0 % m.pack = 0) (len : cs.length = m.axes.length)
    (al : ((m.base : Int) + (((cs.modifyHead (· / (m.pack : Int))).zip m.axes).map fun (c,a) => c * a.stride).sum) % 16 = 0) : ∃ ps, m.bytes cs sh = some ps := by
  unfold Tmap.bytes
  simp only [head,Option.bind_eq_bind,Option.bind_some]
  rw [show (guard (cs.headD 0 % m.pack = 0 ∧ _) : Option Unit) = some () from ite_eq_left ⟨whole,.inl pad⟩,Option.bind_some,
    show (guard _ : Option Unit) = some () from ite_eq_left ⟨ok,by simpa using len,al⟩]
  exact ⟨_,rfl⟩

/-- **A box whose rows follow each other fills its stretch of shared memory.** -/
theorem lays {a : Axis} {w : Nat} (head : m.axes.head? = some a) (dense : m.pitch = taken a * a.stride) (lines : m.atom = 16 ∧ m.span / 16 = w ∧ 0 < w ∧ w ≤ 8)
    (al : sh % (128 * w) = 0) (size : (m.axes.map taken).prod * a.stride = total) (whole : total % 128 = 0) : Lays m cs sh total (boxByte m a.stride w cs) := by
  obtain ⟨atom,span,pos,few⟩ := lines
  intro ps got
  have pad : m.pad = 0 := by
    have ok := (Tmap.bytes_ok got).1
    refine (ok.padding head).resolve_right fun ⟨p,s,b⟩ => ?_
    have step := ok.step_pos a (List.mem_of_mem_head? head)
    have some_ : 0 < taken a := Nat.div_pos (by omega) step
    have wide := (Nat.le_max_left _ _).trans_eq ((Tmap.pitch_head head).symm.trans dense)
    change taken a * (a.stride + m.pad) ≤ _ at wide
    rw [p,s] at wide; omega
  unfold Tmap.bytes at got
  simp only [head,pad,Nat.add_zero,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at got
  obtain ⟨_,-,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,-,got⟩ := Option.bind_eq_some_iff.mp got
  obtain rfl := Option.some.inj got
  have grid : (m.axes.foldr (fun a qs => qs.flatMap fun q => (List.range (taken a)).map (· :: q)) [[]]).zipIdx =
      (List.range (m.axes.map taken).prod).map fun i => (digits m.axes i,i) := by
    rw [elements]
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < (m.axes.map taken).prod <;> simp [hi]
  refine (List.Perm.of_eq ?_).trans ((swizzled_perm pos few whole).map fun j => (boxByte m a.stride w cs j,sh + j))
  change (m.axes.foldr (fun a qs => qs.flatMap fun q => (List.range (taken a)).map (· :: q)) [[]]).zipIdx.flatMap _ = _
  rw [grid,List.flatMap_map,grid_range,size,List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have place : sh + x / a.stride / taken a * m.pitch + x / a.stride % taken a * a.stride + x % a.stride = sh + x := by
    have e := Nat.div_add_mod (x / a.stride) (taken a)
    rw [dense,Nat.add_assoc,Nat.add_assoc,← Nat.mul_assoc,← Nat.add_assoc (_ * _),← Nat.add_mul,Nat.mul_comm (_ / _) (taken a),e,Nat.div_add_mod']
  simp only [Function.comp,boxByte,swizzled_twice pos few]
  refine Prod.ext rfl ?_
  dsimp only
  rw [atom,span]
  exact (congrArg (fun l => l ^^^ l / 128 % w * 16) place).trans (swizzled_shift pos few al)
end Lachesis.Static
