import Kernels.GatedDelta.ProductShape

/-! # Memory footprints of a single tcgen05.mma -/

namespace Lachesis.GatedDelta.Slice
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {x : Slice}

theorem Fits.ok (h : x.Fits) : x.op.ok 1 = true := by
  obtain ⟨s,dd,l,r,u⟩ := x
  cases s <;>
    simp [Fits,op,a,Shape.id,fromTensor,Mma.ok,Mma.splitD,tmemLane,tmemCol,tmemCols,MmaKind.block,MmaKind.bits] at h ⊢ <;> omega

theorem allCells (x : Slice) :
    x.op.cells 1 0 = (List.range x.shape.id.m).flatMap fun r =>
      (List.range x.shape.id.n).map (r, ·) := by
  have on (l : Nat) : x.op.on 0 l = true := by
    have z (j : Nat) : ([0,0,0,0] : List Nat).getD j 0 = 0 := by
      rcases j with _|_|_|_|_ <;> rfl
    simp only [Mma.on, op, z]
    simp
  simp only [Mma.cells, Nat.div_one, on, List.filter_true]
  rfl

theorem dAt (x : Slice) (r n : Nat) : x.op.dAt r n = (x.op.dRow r, n) := by
  have h : x.op.splitD 1 = false := by obtain ⟨s,_,_,_,_⟩ := x; cases s <;> rfl
  simp only [Mma.dAt, h, Bool.false_eq_true, ↓reduceIte]

theorem aRow (x : Slice) (r n : Nat) : x.op.aRow r n 1 = r := by
  unfold Mma.aRow
  split
  · rename_i ht
    have hm : x.op.m = 128 := by
      obtain ⟨s,_,_,_,_⟩ := x
      cases s <;> first | rfl | (cases ht)
    rw [dAt]; simp only [Mma.dRow, hm]; rfl
  · rfl

theorem Fits.write (h : x.Fits) :
    (env k d t).mmaCells x.op some 1 0 = some (x.dCells t.1) := by
  have hx : ∀ p ∈ x.op.cells, 0 + (x.op.dAt p.1 p.2).1 < 128 := by
    intro p hp
    rw [dAt]
    have hr := (Mma.mem_cells.mp hp).1
    have hb : x.op.m ≤ 128 := by change x.shape.id.m ≤ 128; cases x.shape <;> decide
    simp only [Mma.dRow, beq_iff_eq]
    split <;> omega
  have hd : x.op.d = 2^16*0 + x.dst := (Nat.zero_add _).symm
  have hc : ∀ p ∈ x.op.cells, x.dst + (x.op.dAt p.1 p.2).2 < 512 := by
    intro p hp
    have hn : p.2 < x.shape.id.n := (Mma.mem_cells.mp hp).2.1
    have := h.1
    rw [dAt]; dsimp only; omega
  refine (locate_D k d t.1 t.2 hd hx hc).trans ?_
  rw [allCells, dCells]
  simp only [List.map_flatMap, List.map_map, Function.comp_def, Nat.zero_add, dAt]

theorem nonempty (x : Slice) (c : Nat) : (x.dCells c).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff]
  have h : Loc.cell c (x.op.dRow 0) (x.dst+0) ∈ x.dCells c :=
    List.mem_flatMap.2 ⟨0,List.mem_range.2 (by cases x.shape <;> decide),
      List.mem_map.2 ⟨0,List.mem_range.2 (by cases x.shape <;> decide),rfl⟩⟩
  exact List.ne_nil_of_mem h

theorem swizzle_bound {L i : Nat} (hL : L % 2 = 0) (lo : 1024 ≤ L)
    (hi : L+2 ≤ 1024 + smBytes) (h : i < 2) :
    let v := (L ^^^ (16 * ((L / 128 + 8 - 0) % (128 / 16)))) + i
    1024 ≤ v ∧ v < 1024 + smBytes := by
  let m := 16 * ((L / 128 + 8 - 0) % (128 / 16))
  have a : (L ^^^ m) / 2^7 = L / 2^7 := by
    rw [Nat.xor_div_two_pow, show m / 2^7 = 0 by unfold m; omega, Nat.xor_zero]
  have b : (L ^^^ m) % 2^1 = 0 := by
    rw [Nat.xor_mod_two_pow, hL, show m % 2^1 = 0 by unfold m; omega, Nat.xor_zero]
  change 1024 ≤ (L ^^^ m) + i ∧ (L ^^^ m) + i < 1024 + smBytes
  unfold smBytes at *
  omega

theorem byte_bounds {tr : Bool} {o r j i : Nat}
    (ha : o % 16 = 0) (hb : o + (if tr then 10240 else 8192) ≤ smBytes)
    (hr : r < (if tr then 128 else 64)) (hj : j < 16) (hi : i < 2) :
    let v := (desc tr o).address tr 2 r j + i
    1024 ≤ v ∧ v < 1024 + smBytes := by
  cases tr <;> simp only [desc,Desc.address,adr,Bool.false_eq_true,↓reduceIte,
    show ¬128 = 0 by decide] at hb hr ⊢ <;>
    apply swizzle_bound <;> omega

def panel (e : Env Reg Loc) (x : Nat) (tr : Bool) (m : Nat) : Option (List Loc) :=
  (Desc.of x).bind fun dc => ((List.range m).flatMap fun r =>
    ((List.range 16).filter fun j => j * 2 % 16 * 16 < 16 * 16).flatMap fun j =>
      (List.range 2).map fun i => e.window + dc.address tr 2 r j + i).mapM fun a =>
        e.locate (.sp .shared) 1 a

theorem panel_at (h : Setup k d) {tr : Bool} {o m : Nat}
    (ha : o % 16 = 0) (hb : o + (if tr then 10240 else 8192) ≤ smBytes)
    (hm : m = if tr then 128 else 64) :
    panel (env k d t) (encoded tr o) tr m = some (shCells t.1 o tr) := by
  unfold panel shCells
  rw [decode tr ha (by omega), Option.bind_some,
    show ((List.range 16).filter fun j => j * 2 % 16 * 16 < 16 * 16) = List.range 16 by decide, ← hm]
  have e {α : Type} (f : Nat → Nat → Nat → α) :
      ((List.range m).flatMap fun r => (List.range 16).flatMap fun j => (List.range 2).map (f r j)) =
        ((List.range m).flatMap fun r => (List.range 16).flatMap fun j =>
          (List.range 2).map fun i => (r,j,i)).map fun p => f p.1 p.2.1 p.2.2 := by
    simp only [List.map_flatMap, List.map_map]
    rfl
  rw [e (fun r j i => (env k d t).window + (desc tr o).address tr 2 r j + i),
    e (fun r j i => sm t.1 ((desc tr o).address tr 2 r j + i - 1024)), List.mapM_map]
  refine mapM_all fun p hp => ?_
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range,hm] at hr
  have ⟨hl,hu⟩ := byte_bounds ha hb hr (List.mem_range.mp hj) (List.mem_range.mp hi)
  simp only [Function.comp_apply, h.window t,Nat.zero_add]
  have hlc := h.own t (.inl rfl) (show (desc tr o).address tr 2 r j + i - 1024 < smBytes by omega)
    (Nat.mod_one _) (Nat.mod_one _)
  rwa [adr,Nat.add_sub_of_le hl] at hlc

end Lachesis.GatedDelta.Slice
#print axioms Lachesis.GatedDelta.Slice.panel_at
