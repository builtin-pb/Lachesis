import Kernels.SparseAttention.BoxGather

/-!
# Query loads and output stores

Each strip spans all 64 heads of one token. Rotary has 32 BF16s per row
and two strips. The two main views have eight strips of 64 BF16s per row.
The query uses the stage after the first tile, the output the last stage.
-/

namespace Lachesis.SparseAttention.Box
open Front

inductive Head
  | q (rotary : Bool)
  | out

namespace Head

def idx : Head → Fin 4 | .q false => 0 | .q true => 1 | .out => 2
def arr : Head → Arr | .q _ => .q | .out => .out
def width : Head → Nat | .q true => 32 | _ => 64
def strips : Head → Nat | .q true => 2 | _ => 8
def stride : Head → Nat | .q _ => 1152 | .out => 1024
def col : Head → Nat → Nat | .q true, i => 512+32*i | _, i => 64*i
def start : Head → Nat → Nat → Nat
  | .q true, _, i => 196608+4096*i
  | _, s, i => 65536*s + 8192*i

def atGlobal (a : Head) (k : KLaunch) (r i : Nat) (q : Nat × Nat × Nat) :=
  a.arr.addr k + a.stride*(64*r+q.1) + 2*(a.col i+q.2.1) + q.2.2

def atShared (a : Head) (s i : Nat) (q : Nat × Nat × Nat) :=
  Layout.kv s q.1 (a.col i+q.2.1) q.2.2

variable {k : KLaunch} {d : KDecoded} {r s i h e y : Nat} {a : Head}

theorem shapes (a : Head) (k : KLaunch) :
    (entry k a.idx).2.axes =
      [⟨a.width*a.strips,2,a.width,1⟩,⟨64,a.stride,64,1⟩,⟨rows k,64*a.stride,1,1⟩] := by
  rcases a with ⟨_ | _⟩ | _ <;> rfl

theorem shared (hs : s < 3) (hi : i < a.strips) (hq : (h,e,y) ∈ indices 64 a.width) :
    a.atShared s i (h,e,y) < smBytes := by
  obtain ⟨hh,he,hy⟩ := mem_indices.mp hq
  refine Layout.kv_lt hs hh ?_ hy
  rcases a with ⟨_ | _⟩ | _ <;> simp only [col,width,strips] at * <;> omega

theorem base_ok (hs : s < 3) (hi : i < a.strips) :
    a.start s i < smBytes ∧ a.start s i % 128 = 0 := by
  rcases a with ⟨_ | _⟩ | _ <;> simp only [start,strips,smBytes] at * <;> omega

theorem global (H : Setup k d) (t : Thread k) (hr : r < rows k) (hi : i < a.strips)
    {q : Nat × Nat × Nat} (hq : q ∈ indices 64 a.width) :
    (env k d t).locate (.sp .global) 1 (a.atGlobal k r i q) = some (hostAt k (a.atGlobal k r i q)) := by
  obtain ⟨hh,he,hy⟩ := mem_indices.mp hq
  apply Box.global H t a.arr
  rcases a with ⟨_ | _⟩ | _ <;>
    simp only [atGlobal,arr,Arr.size,col,stride,width,strips] at * <;> omega

private theorem row_zip (rows width : Nat) :
    ((List.range rows).flatMap fun h => (List.range width).map fun e => [e,h,0]).zipIdx =
    (List.range rows).flatMap fun h => (List.range width).map fun e => ([e,h,0], width*h+e) := by
  induction rows with
  | zero => simp
  | succ n ih =>
    rw [show List.range (n+1) = _ from @List.range_succ n, List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_singleton, List.zipIdx_append, ih]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [List.getElem_zipIdx, List.length_flatMap, Nat.mul_comm]

private theorem order (k : KLaunch) (a : Head) :
    (((entry k a.idx).2.axes.foldr (fun b qs =>
      qs.flatMap fun q => (List.range ((b.box+b.step-1)/b.step)).map (· :: q)) [[]])).zipIdx =
      (List.range 64).flatMap fun h => (List.range a.width).map fun e => ([e,h,0],a.width*h+e) := by
  rw [shapes, ← row_zip]
  simp [List.range_one,List.flatMap_map]

def point (a : Head) (r i : Nat) : List Int := [((a.width*i : Nat) : Int),0,r]

private theorem addr (hr : r < rows k) (hi : i < a.strips) (hh : h < 64) (he : e < a.width) (y : Nat) :
    let m := (entry k a.idx).2
    let xs := (((a.point r i).zip m.axes).zip [e,h,0]).map fun ((c,b),j) => (c+(j*b.step : Nat),b)
    let g := if xs.all fun (x,b) => 0 ≤ x ∧ x < b.size then
        some (m.base + (xs.map fun (x,b) => x.toNat*b.stride).sum) else none
    g.map (· + y) = some (a.atGlobal k r i (h,e,y)) := by
  have h0 : (entry k a.idx).2.base = a.arr.addr k + 2*(a.col 0) := by
    rcases a with ⟨_ | _⟩ | _ <;> simp [entry,descriptors,idx,arr,col]
  simp [shapes,h0,point,hh,hr,atGlobal]
  rcases a with ⟨_ | _⟩ | _ <;> simp only [width,stride,col,strips] at * <;> omega

private theorem offset (hi : i < a.strips) (he : e < a.width) (s h y : Nat) :
    let L := adr (a.start s i) + h*(2*a.width) + e*(2+0) + y
    (L ^^^ L/128 % (2*a.width/16) * 16) = adr (a.atShared s i (h,e,y)) := by
  dsimp only [atShared]
  rw [show adr (a.start s i)+h*(2*a.width)+e*(2+0)+y =
    adr (a.start s i + h*(2*a.width) + 2*e + y) by unfold adr; omega]
  rw [sw_addr (by rcases a with ⟨_ | _⟩ | _ <;> decide)]
  apply congrArg adr
  rcases a with ⟨_ | _⟩ | _ <;>
    simp only [start,width,col,strips] at * <;> rw [Layout.kv]
  · rw [ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega)]; congr 1; omega
  · rw [ite_eq_left (by omega)]; congr 1; omega

/-- One strip, in model order. All entries have global addresses because
the map covers all 64 heads, even when the call uses only a half. -/
theorem bytes (H : Setup k d) (hr : r < rows k) (hi : i < a.strips) :
    (entry k a.idx).2.bytes (a.point r i) (adr (a.start s i)) =
      some (pairs (indices 64 a.width) (fun _ => true) (a.atGlobal k r i) (a.atShared s i)) := by
  let m := (entry k a.idx).2
  let a0 : Axis := ⟨a.width*a.strips,2,a.width,1⟩
  let nn := fun (b : Axis) => (b.box + b.step - 1) / b.step
  let cs := (a.point r i).modifyHead (· / (m.pack : Int))
  let qs := m.axes.foldr (fun b qs => qs.flatMap fun q => (List.range (nn b)).map (· :: q)) [[]]
  let sh := adr (a.start s i)
  let body := fun (z : List Nat × Nat) =>
    let xs := ((cs.zip m.axes).zip z.1).map fun ((c,b),j) => (c + (j*b.step : Nat),b)
    let g := if xs.all fun (x,b) => 0 ≤ x ∧ x < b.size then
      some (m.base + (xs.map fun (x,b) => x.toNat*b.stride).sum) else none
    (List.range a0.stride).map fun y =>
      let l := sh + z.2 / nn a0 * m.pitch + z.2 % nn a0 * (a0.stride + m.pad) + y
      (g.map (· + y), l ^^^ l / 128 % (m.span / m.atom) * m.atom)
  have ha0 : m.axes.head? = some a0 := by rw [show m.axes = _ from shapes a k]; rfl
  have hpack : m.pack = 1 := by unfold m; rcases a with ⟨_ | _⟩ | _ <;> rfl
  have hpad : m.pad = 0 := by unfold m; rcases a with ⟨_ | _⟩ | _ <;> rfl
  have hatom : m.atom = 16 := by unfold m; rcases a with ⟨_ | _⟩ | _ <;> rfl
  have hspan : m.span = 2*a.width := by unfold m; rcases a with ⟨_ | _⟩ | _ <;> rfl
  have hcs : cs = a.point r i := by unfold cs; rw [hpack]; simp [point]
  have hguard : m.Ok ∧ cs.length = m.axes.length ∧
      ((m.base : Int) + ((cs.zip m.axes).map fun (c,b) => c*b.stride).sum) % 16 = 0 := by
    have mem : (place (entry k a.idx).1,m) ∈ k.maps := by
      rw [H.host.maps]
      exact List.mem_map.mpr ⟨entry k a.idx,List.getElem_mem _,rfl⟩
    refine ⟨(H.admits.maps _ mem).1, ?_, ?_⟩
    · rw [hcs,show m.axes = _ from shapes a k]; rfl
    · have al : a.arr.addr k % 16 = 0 :=
        Nat.mod_eq_zero_of_dvd (by have := H.host.aligned a.arr; rcases a with ⟨_ | _⟩ | _ <;> exact this)
      have base : m.base = a.arr.addr k + 2*a.col 0 := by
        unfold m; rcases a with ⟨_ | _⟩ | _ <;> simp [entry,descriptors,idx,arr,col]
      rw [hcs, show m.axes = _ from shapes a k, base]
      rcases a with ⟨_ | _⟩ | _ <;> simp [point,width,stride,col] <;> omega
  have hb : m.bytes (a.point r i) sh = some (qs.zipIdx.flatMap body) := by
    unfold Tmap.bytes
    rw [ha0,Option.bind_eq_bind,Option.bind_some]
    rw [show (guard ((a.point r i).headD 0 % (m.pack : Int) = 0 ∧
        (m.pad = 0 ∨ (a.point r i).headD 0 % 128 = 0)) : Option Unit) = some () by
      exact ite_eq_left ⟨by simp [hpack],.inl hpad⟩, Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [show (guard (m.Ok ∧ ((a.point r i).modifyHead (· / (m.pack : Int))).length = m.axes.length ∧ _) :
      Option Unit) = some () from ite_eq_left hguard,Option.bind_some]
    rfl
  have hbody (h e : Nat) (hh : h < 64) (he : e < a.width) :
      body ([e,h,0],a.width*h+e) = (List.range 2).map fun y =>
        (some (a.atGlobal k r i (h,e,y)),adr (a.atShared s i (h,e,y))) := by
    have pitch : m.pitch = 2*a.width := by
      unfold m; rcases a with ⟨_ | _⟩ | _ <;> rfl
    have hn : nn a0 = a.width := by simp [nn,a0]
    have e1 : (a.width*h+e) / nn a0 = h := by
      rw [hn,Nat.mul_add_div (by omega : 0 < a.width),Nat.div_eq_of_lt he,Nat.add_zero]
    have e2 : (a.width*h+e) % nn a0 = e := by
      rw [hn,Nat.mul_add_mod,Nat.mod_eq_of_lt he]
    simp only [body,hcs,e1,e2,pitch,hspan,hatom,hpad]
    exact List.map_congr_left fun y _ => Prod.ext (addr hr hi hh he y) (offset hi he s h y)
  change m.bytes _ _ = _
  rw [hb,show qs.zipIdx = _ from order k a,pairs,indices]
  congr 1
  simp only [List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map,↓reduceIte]
  refine List.flatMap_congr fun h hh => List.flatMap_congr fun e he => ?_
  rw [hbody h e (List.mem_range.mp hh) (List.mem_range.mp he)]
  rfl

end Head
end Lachesis.SparseAttention.Box
