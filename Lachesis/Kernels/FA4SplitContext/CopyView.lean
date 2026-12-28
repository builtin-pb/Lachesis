import Kernels.FA4SplitContext.Contract
import Kernels.FA4Causal.RulesCopy

/-! # The three-axis tensor maps

A strip contains 64 columns, with the same byte swizzle as in the causal
kernel. Q takes 128 rows and K and V take 64. V uses the newly written
extent, so the zero-fill starts at the end of this request.
-/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front
open FA4Causal (spot spot_low xor_split)

def rows (x : Buffer) := if x = .q then 128 else 64

def indices (x : Buffer) :=
  (List.range (rows x)).flatMap fun r => (List.range 64).flatMap fun e =>
    (List.range 2).map fun y => (r,e,y)

variable {x : Buffer} {n col row h sh : Nat}

theorem mem {i : Nat × Nat × Nat} :
    i ∈ indices x ↔ i.1 < rows x ∧ i.2.1 < 64 ∧ i.2.2 < 2 := by
  obtain ⟨r,e,y⟩ := i
  simp [indices]

theorem length : (indices x).length = 128 * rows x := by
  unfold indices rows
  split <;> decide +kernel

theorem valid (c : FA4SplitContext.Call) (x : Buffer) (n : Nat) : (c.view x n).Ok := by
  by_cases v : x = .v <;> by_cases q : x = .q <;> by_cases t : 1 < n <;>
    simp [Tmap.Ok,Tmap.align,Call.view,v,q,t,List.pairwise_cons] <;> omega

private theorem box (c : FA4SplitContext.Call) (x : Buffer) (n : Nat) :
    ((c.view x n).axes.foldr (fun a qs => qs.flatMap fun q =>
      (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]]).zipIdx =
    (List.range (rows x)).flatMap fun r =>
      (List.range 64).map fun e => ([e, r, 0], 64*r+e) := by
  simp only [Call.view,List.foldr_cons,List.foldr_nil,rows]
  split <;> decide +kernel

def pair (c : FA4SplitContext.Call) (x : Buffer) (n col row h sh : Nat) (i : Nat × Nat × Nat) :=
  (if row+i.1 < n then some (c.row x (row+i.1) h + 2*(col+i.2.1)+i.2.2) else none,
   sh + spot i.1 i.2.1 i.2.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
theorem bytes (c : FA4SplitContext.Call)
    (hc : col+64 ≤ if x = .v then 128 else 192) (hh : h < 16)
    (base : c.base x % 16 = 0) (strip : col % 64 = 0) (align : sh % 1024 = 0) :
    (c.view x n).bytes [(col : Int),(row : Int),(h : Int)] sh = some ((indices x).map (pair c x n col row h sh)) := by
  let mp := c.view x n
  let a0 : Axis := ⟨if x = .v then 128 else 192,2,64,1⟩
  let nn := fun (a : Axis) => (a.box + a.step - 1) / a.step
  let cs := ([(col : Int),(row : Int),(h : Int)] : List Int).modifyHead (· / (mp.pack : Int))
  let qs := mp.axes.foldr (fun a qs => qs.flatMap fun q =>
    (List.range (nn a)).map (· :: q)) [[]]
  let body := fun (z : List Nat × Nat) =>
    let xs := ((cs.zip mp.axes).zip z.1).map fun ((c,a),j) => (c+(j*a.step : Nat),a)
    let g := if xs.all fun (x,a) => 0 ≤ x ∧ x < a.size then
      some (mp.base + (xs.map fun (x,a) => x.toNat*a.stride).sum) else none
    (List.range a0.stride).map fun b =>
      let l := sh + z.2 / nn a0 * mp.pitch + z.2 % nn a0 * (a0.stride+mp.pad) + b
      (g.map (· + b), l ^^^ l / 128 % (mp.span / mp.atom) * mp.atom)
  have hcs : cs = [(col : Int),(row : Int),(h : Int)] := by simp [cs,mp,Call.view]
  have good : mp.Ok ∧ cs.length = mp.axes.length ∧
      ((mp.base : Int) + ((cs.zip mp.axes).map fun (c,a) => c * a.stride).sum) % 16 = 0 := by
    refine ⟨valid _ _ _,by rw [hcs]; rfl,?_⟩
    rw [hcs]
    simp only [mp,Call.view,List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]
    split <;> push_cast <;> omega
  have hb : mp.bytes [(col : Int),(row : Int),(h : Int)] sh = some (qs.zipIdx.flatMap body) := by
    unfold Tmap.bytes
    rw [show mp.axes.head? = some a0 from rfl,Option.bind_eq_bind,Option.bind_some]
    rw [show (guard ((([(col : Int),(row : Int),(h : Int)] : List Int).headD 0) % mp.pack = 0 ∧ (mp.pad = 0 ∨
          (([(col : Int),(row : Int),(h : Int)] : List Int).headD 0) % 128 = 0)) : Option Unit) = some () by
      exact ite_eq_left ⟨by simp [mp,Call.view],.inl rfl⟩,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [show (guard (mp.Ok ∧ cs.length = mp.axes.length ∧ _) : Option Unit) = some ()
      from ite_eq_left good,Option.bind_some]
    rfl
  have hbody (r e : Nat) (he : e < 64) :
      body ([e,r,0],64*r+e) = (List.range 2).map fun y => pair c x n col row h sh (r,e,y) := by
    have pitch : mp.pitch = 128 := by simp [Tmap.pitch,mp,Call.view]
    have nn0 : nn a0 = 64 := by simp [nn,a0]
    have e1 : (64*r+e)/nn a0 = r := by rw [nn0]; omega
    have e2 : (64*r+e)%nn a0 = e := by rw [nn0]; omega
    let a1 : Axis := ⟨n,if x = .v then 8192 else 6144,rows x,1⟩
    let a2 : Axis := ⟨16,if x = .v then 512 else 384,1,1⟩
    have hxs : ((cs.zip mp.axes).zip [e,r,0]).map (fun ((c,a),j) => (c+(j*a.step : Nat),a)) =
        [((col : Int)+e,a0),((row : Int)+r,a1),((h : Int),a2)] := by
      rw [hcs]; simp [mp,Call.view,a0,a1,a2,rows]
    simp only [body,hxs,e1,e2,pitch]
    refine List.map_congr_left fun y hy => ?_
    have hy' : y < 2 := List.mem_range.mp hy
    refine Prod.ext ?_ ?_
    · have ok : ([((col : Int)+e,a0),((row : Int)+r,a1),((h : Int),a2)].all
          fun (z,a) => decide (0 ≤ z ∧ z < a.size)) = decide (row+r<n) := by
        rw [Bool.eq_iff_iff]
        by_cases v : x = .v <;> simp [a0,a1,a2,v] at hc ⊢ <;> omega
      dsimp only
      rw [ok]
      by_cases hit : row+r < n
      · simp only [hit,decide_true,↓reduceIte,Option.map_some,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Int.toNat_natCast,Nat.add_zero,pair]
        simp only [mp,Call.view,Call.row,a0,a1,a2,← Nat.cast_add,Int.toNat_natCast]
        split <;> congr 1 <;> omega
      simp [hit,pair]
    · dsimp only [pair]
      rw [show mp.span / mp.atom = 8 from (show (128 : Nat) / 16 = 8 from rfl),
        show mp.atom = 16 from rfl, show a0.stride + mp.pad = 2 from rfl,
        show sh + r*128 + e*2 + y = 128*(sh/128+r)+(2*e+y) by omega,
        show (128*(sh/128+r)+(2*e+y))/128%8 = r%8 by omega,
        xor_split (by omega) (by omega),(spot_low he hy').1]
      omega
  rw [hb,show qs.zipIdx = _ from box c x n,indices]
  congr 1
  simp only [List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map]
  refine List.flatMap_congr fun r _ => List.flatMap_congr fun e he => ?_
  rw [hbody r e (List.mem_range.mp he)]
  rfl

end Lachesis.FA4SplitContext.Tile.Strip

#print axioms Lachesis.FA4SplitContext.Tile.Strip.bytes
