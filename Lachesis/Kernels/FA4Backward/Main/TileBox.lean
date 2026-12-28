import Kernels.FA4Backward.Main.Tile

/-! # Ordered byte pairs of all seven tensor views

Use the model's box traversal. As in GatedDelta.HostTile, number the
samples in a row symbolically. For Q and dO, traversal along the
extra axis comes before the token axis, giving row 4*r + subhead.
-/

namespace Lachesis.Backward.Main.Tile
open Front Setup
open FA4Causal (spot spot_low xor_split)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {a : Tile} {c : Call} {sh r e y : Nat}

private def delta (z : Plane) (r e : Nat) : List Nat :=
  if z.packed then [e,r%4,r/4,0,0] else [e,r,0,0]

private theorem zip (rows : Nat) (f : Nat → Nat → List Nat) :
    ((List.range rows).flatMap fun r => (List.range 64).map (f r)).zipIdx =
      (List.range rows).flatMap fun r => (List.range 64).map fun e => (f r e,64*r+e) := by
  induction rows with
  | zero => simp
  | succ n ih =>
    rw [show List.range (n+1) = _ from @List.range_succ n,List.flatMap_append,
      List.flatMap_append,List.flatMap_singleton,List.flatMap_singleton,List.zipIdx_append,ih]
    congr 1
    apply List.ext_getElem
    · simp
    intro i hi hi'
    simp [List.getElem_zipIdx,List.length_flatMap,Nat.mul_comm]

private theorem box (z : Plane) (c : Call) :
    ((c.view z.buf z.height).axes.foldr (fun a qs =>
      qs.flatMap fun q => (List.range ((a.box+a.step-1)/a.step)).map (· :: q)) [[]]).zipIdx =
    (List.range z.rows).flatMap fun r =>
      (List.range 64).map fun e => (delta z r e,64*r+e) := by
  rw [← zip,Plane.axes,Plane.rows]
  by_cases hz : z.packed
  · rw [ite_eq_left hz,ite_eq_left hz,← Tmap.flatMap_range_mul]
    simp only [List.foldr_cons,List.foldr_nil,Nat.add_sub_cancel,Nat.div_one,List.range_one,
      List.flatMap_singleton,List.map_cons,List.map_nil,List.flatMap_map,List.flatMap_assoc]
    apply congrArg (fun l : List (List Nat) => l.zipIdx)
    refine List.flatMap_congr fun i _ => List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    refine List.map_congr_left fun e _ => ?_
    simp only [delta,hz,↓reduceIte,show (i*4+j)%4 = j by omega,show (i*4+j)/4 = i by omega]
  have unfoldDelta (r : Nat) : delta z r = fun e => [e,r,0,0] := by
    funext e
    rw [delta,ite_eq_right hz]
  rw [ite_eq_right hz,ite_eq_right hz]
  simp only [List.foldr_cons,List.foldr_nil,Nat.add_sub_cancel,Nat.div_one,List.range_one,
    List.flatMap_singleton,List.map_cons,List.map_nil,List.flatMap_map,unfoldDelta]

/-- Whether there is a source is precisely the row test. A packed
tile's subhead is its row modulo 4, never a column displacement. -/
private theorem source (v : a.Valid c) (r e y : Nat) (he : e < 64) :
    let m := c.view a.plane.buf a.plane.height
    let cs := a.coords.map fun n : Nat => (n : Int)
    let xs := ((cs.zip m.axes).zip (delta a.plane r e)).map fun ((d,b),i) =>
      (d + (i*b.step : Nat),b)
    let g := if xs.all fun (x,b) => 0 ≤ x ∧ x < b.size then
      some (m.base+(xs.map fun (x,b) => x.toNat*b.stride).sum) else none
    g.map (· + y) = if a.live c (r,e,y) then some (a.address c (r,e,y)) else none := by
  intro m cs xs g
  have hb := v.seq
  have hc := v.half
  have hh := v.group
  have ok : (xs.all fun (x,b) => decide (0 ≤ x ∧ x < b.size)) = a.live c (r,e,y) := by
    rw [Bool.eq_iff_iff]
    by_cases z : a.plane.packed <;>
      simp [xs,m,cs,Plane.axes,delta,coords,live,Plane.groups,Plane.length,token,z] at hh ⊢ <;>
      omega
  unfold g
  rw [ok]
  split
  · have add (p q : Nat) : ((p : Int) + q).toNat = p + q := by omega
    have rm : ((r : Int)%4).toNat = r%4 := by omega
    have rd : ((a.row : Int)+(r : Int)/4).toNat = a.row+r/4 := by omega
    have start : m.base = c.base a.plane.buf := rfl
    by_cases z : a.plane.packed <;>
      simp [start,xs,cs,show m.axes = _ from Plane.axes a.plane c,coords,delta,
        address,channel,token,Plane.matrix,z,Plane.length,add,rm,rd] <;> ring
  rfl

private theorem position (hs : sh%1024 = 0) (r : Nat) (he : e < 64) (hy : y < 2) :
    let l := sh + r*128 + e*2 + y
    (l ^^^ l/128%8*16) = sh + offset (r,e,y) := by
  dsimp only [offset]
  rw [show sh + r*128 + e*2 + y = 128*(sh/128+r)+(2*e+y) by omega,
    show (128*(sh/128+r)+(2*e+y))/128%8 = r%8 by omega,
    xor_split (by omega) (by omega),(spot_low he hy).1]
  omega

private theorem aligned (v : a.Valid c) (hal : 16 ∣ c.base a.plane.buf) :
    let m := c.view a.plane.buf a.plane.height
    let cs := a.coords.map fun n : Nat => (n : Int)
    ((m.base : Int) + ((cs.zip m.axes).map fun (d,b) => d*b.stride).sum)%16 = 0 := by
  intro m cs
  have hc := v.half
  have base : (c.base a.plane.buf : Int)%16 = 0 := by omega
  rw [show m.base = c.base a.plane.buf from rfl,show m.axes = _ from Plane.axes a.plane c]
  by_cases z : a.plane.packed <;> simp [cs,coords,z] <;> ring_nf <;> omega

theorem Valid.bytes (v : a.Valid c)
    (ok : (c.view a.plane.buf a.plane.height).Ok) (hal : 16 ∣ c.base a.plane.buf)
    (hs : sh%1024 = 0) :
    (c.view a.plane.buf a.plane.height).bytes (a.coords.map fun n : Nat => (n : Int)) sh =
      some (a.pairs c sh) := by
  let m := c.view a.plane.buf a.plane.height
  let a0 : Axis := ⟨128,2,64,1⟩
  let nn := fun (b : Axis) => (b.box+b.step-1)/b.step
  let cs := a.coords.map fun n : Nat => (n : Int)
  let qs := m.axes.foldr (fun b qs => qs.flatMap fun q =>
    (List.range (nn b)).map (· :: q)) [[]]
  let body := fun (z : List Nat × Nat) =>
    let xs := ((cs.zip m.axes).zip z.1).map fun ((d,b),i) => (d+(i*b.step : Nat),b)
    let g := if xs.all fun (x,b) => 0 ≤ x ∧ x < b.size then
      some (m.base+(xs.map fun (x,b) => x.toNat*b.stride).sum) else none
    (List.range a0.stride).map fun y =>
      let l := sh + z.2/nn a0*m.pitch + z.2%nn a0*(a0.stride+m.pad) + y
      (g.map (· + y), l ^^^ l/128%(m.span/m.atom)*m.atom)
  have head : m.axes.head? = some a0 := rfl
  have pack : m.pack = 1 := rfl
  have pad : m.pad = 0 := rfl
  have atom : m.atom = 16 := rfl
  have span : m.span = 128 := rfl
  have cm : cs.modifyHead (· / (m.pack : Int)) = cs := by
    unfold cs coords
    split <;> simp [pack]
  have conditions : m.Ok ∧ cs.length = m.axes.length ∧
      ((m.base : Int)+((cs.zip m.axes).map fun (d,b) => d*b.stride).sum)%16 = 0 := by
    refine ⟨ok,?_,aligned v hal⟩
    rw [show m.axes = _ from Plane.axes a.plane c]
    unfold cs coords
    split <;> rfl
  have hb : m.bytes cs sh = some (qs.zipIdx.flatMap body) := by
    unfold Tmap.bytes
    rw [head,Option.bind_eq_bind,Option.bind_some]
    rw [show (guard (cs.headD 0 % (m.pack : Int) = 0 ∧
        (m.pad = 0 ∨ cs.headD 0 % 128 = 0)) : Option Unit) = some () by
      exact ite_eq_left ⟨by simp [pack],.inl pad⟩,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [cm]
    rw [show (guard (m.Ok ∧ cs.length = m.axes.length ∧ _) :
      Option Unit) = some () from ite_eq_left conditions,Option.bind_some]
    rfl
  have hbody (r e : Nat) (he : e < 64) :
      body (delta a.plane r e,64*r+e) = (List.range 2).map fun y =>
        (if a.live c (r,e,y) then some (a.address c (r,e,y)) else none, sh + offset (r,e,y)) := by
    have pitch : m.pitch = 128 := rfl
    have width : a0.stride = 2 := rfl
    have hn : nn a0 = 64 := by simp [nn,a0]
    have d : (64*r+e)/nn a0 = r := by rw [hn]; omega
    have md : (64*r+e)%nn a0 = e := by rw [hn]; omega
    simp only [body,d,md,pitch,span,atom,pad,width]
    exact List.map_congr_left fun y hy => Prod.ext (source v r e y he)
      (position hs r he (List.mem_range.mp hy))
  change m.bytes cs sh = _
  rw [hb,show qs.zipIdx = _ from box a.plane c,pairs,indices]
  congr 1
  simp only [List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map]
  refine List.flatMap_congr fun r _ => List.flatMap_congr fun e he => ?_
  rw [hbody r e (List.mem_range.mp he)]
  rfl

end Lachesis.Backward.Main.Tile
#print axioms Lachesis.Backward.Main.Tile.Valid.bytes
