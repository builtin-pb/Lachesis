import Kernels.SparseAttention.Box
import Kernels.SparseAttention.Selection

/-!
# Four positions per gather

Each elected gather issuer u owns exactly the positions j with j/4%4 = u.
It issues sixteen transfers per half of the main stage, including any boxes
that fetch zero because an int32 index was out of range.
-/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded} {s u g v j i r z t e y : Nat}

def first (u g : Nat) := 4*u + 16*g
def start (s u g i : Nat) := 65536*s + 8192*i + 128*(first u g)
def source (k : KLaunch) (r t u g v : Nat) := slot k r (64*t+first u g+v)
def target (s i : Nat) := 229488 + 16*s + 8*(i/4)
def seat (u g i : Nat) := 1 + 16*u + 4*g + i%4

theorem owns (hu : u < 4) (hg : g < 4) (hv : v < 4) :
    first u g + v < 64 ∧ (first u g + v)/4%4 = u ∧
      (first u g + v)/16 = g ∧ (first u g + v)%4 = v := by unfold first; omega

theorem position (hj : j < 64) :
    j/4%4 < 4 ∧ j/16 < 4 ∧ j%4 < 4 ∧ first (j/4%4) (j/16) + j%4 = j := by
  unfold first; omega

theorem fresh (hu : u < 4) (hg : g < 4) (hv : v < 4) (load : skipped k r t u = false) :
    resident k r t (first u g + v) = t := by
  apply resident_current
  rw [(owns hu hg hv).2.1,load]

theorem retained (hu : u < 4) (hg : g < 4) (hv : v < 4) (skip : skipped k r t u = true) :
    3 ≤ t ∧ resident k r t (first u g + v) = resident k r (t-3) (first u g + v) ∧
      (s+t)%3 = (s+(t-3))%3 := by
  obtain ⟨ht,eq⟩ := resident_old (j := first u g + v) (by rw [(owns hu hg hv).2.1]; exact skip)
  exact ⟨ht,eq,by omega⟩

def live (k : KLaunch) (r t u g : Nat) (q : Nat × Nat × Nat) :=
  decide (source k r t u g q.1 < pool k)

def fetched (k : KLaunch) (r t u g i : Nat) (q : Nat × Nat × Nat) :=
  Arr.kv.addr k + 2*(576*source k r t u g q.1 + (64*i+q.2.1)) + q.2.2

def landed (s u g i : Nat) (q : Nat × Nat × Nat) :=
  Layout.kv s (first u g+q.1) (64*i+q.2.1) q.2.2

def indices (height width : Nat) :=
  (List.range height).flatMap fun r => (List.range width).flatMap fun e =>
    (List.range 2).map fun y => (r,e,y)

theorem mem_indices {m n : Nat} {q : Nat × Nat × Nat} :
    q ∈ indices m n ↔ q.1 < m ∧ q.2.1 < n ∧ q.2.2 < 2 := by
  obtain ⟨r,e,y⟩ := q; simp [indices]

theorem length_indices (m n : Nat) : (indices m n).length = m*(n*2) := by
  simp [indices,List.length_flatMap]

def pairs (js : List (Nat × Nat × Nat)) (P : Nat × Nat × Nat → Bool)
    (A B : Nat × Nat × Nat → Nat) :=
  js.map fun j => (if P j then some (A j) else none, adr (B j))

private theorem box_order (p : Nat) :
    (([⟨512,2,64,1⟩,⟨p,1152,1,1⟩] : List Axis).foldr (fun a qs =>
      qs.flatMap fun q => (List.range ((a.box+a.step-1)/a.step)).map (· :: q)) [[]]).zipIdx =
      (List.range 64).map fun e => ([e,0],e) := by
  simp only [List.foldr_cons,List.foldr_nil]
  decide +kernel

private theorem element (H : Setup k d) (hi : i < 8) (he : e < 64) (a : Nat) (ha : a < 2^32) :
    let xs := [((64*i : Nat) + (e : Int), (⟨512,2,64,1⟩ : Axis)),(toInt 32 a,⟨pool k,1152,1,1⟩)]
    (if xs.all fun (x,b) => 0 ≤ x ∧ x < b.size then
       some (Arr.kv.addr k + (xs.map fun (x,b) => x.toNat*b.stride).sum) else none) =
      if a < pool k then some (Arr.kv.addr k + 2*(576*a + (64*i+e))) else none := by
  obtain ⟨signed',eq⟩ := signed ha (show pool k < 2^31 by have := H.pool_lt; omega)
  have he' : 0 ≤ ((64*i : Nat) : Int) + e ∧ ((64*i : Nat) : Int) + e < 512 := by omega
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,signed']
  split
  · rename_i h
    rw [ite_eq_left (by omega),eq (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega)]

/-- One of the four boxes. There is no bound on the signed coordinate
other than the full 32 bits read from the slot table. -/
theorem gather_box (H : Setup k d) (hi : i < 8) (a : Nat) (ha : a < 2^32) (s j : Nat) :
    (entry k 3).2.bytes [((64*i : Nat) : Int),toInt 32 a] (adr (65536*s + 8192*i + 128*j)) =
      some ((List.range 64).flatMap fun e => (List.range 2).map fun y =>
        (if a < pool k then some (Arr.kv.addr k + 2*(576*a + (64*i+e)) + y) else none,
          adr (Layout.kv s j (64*i+e) y))) := by
  let m := (entry k 3).2
  let x : Int := (64*i : Nat)
  let z := toInt 32 a
  let sh := adr (65536*s + 8192*i + 128*j)
  have axes : m.axes = [⟨512,2,64,1⟩,⟨pool k,1152,1,1⟩] := rfl
  have base : m.base = Arr.kv.addr k := rfl
  have ok : m.Ok := (H.admits.maps _ (by
    rw [H.host.maps]
    exact List.mem_map.mpr ⟨entry k 3,List.getElem_mem _,rfl⟩ :
      (place (entry k 3).1,m) ∈ k.maps)).1
  have align : ((m.base : Int) + (([x,z].zip m.axes).map fun (c,b) => c*b.stride).sum) % 16 = 0 := by
    have al : 16 ∣ Arr.kv.addr k := H.host.aligned .kv
    have := Nat.mod_eq_zero_of_dvd al
    simp only [base,axes,List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,x]
    push_cast
    omega
  have guard' : m.Ok ∧ [x,z].length = m.axes.length ∧
      ((m.base : Int) + (([x,z].zip m.axes).map fun (c,b) => c*b.stride).sum) % 16 = 0 :=
    ⟨ok,by rw [axes]; rfl,align⟩
  change m.bytes [x,z] sh = _
  rw [Tmap.bytes,show m.axes.head? = some ⟨512,2,64,1⟩ from rfl,Option.bind_eq_bind,Option.bind_some]
  rw [show (guard ([x,z].headD 0 % (m.pack : Int) = 0 ∧
      (m.pad = 0 ∨ [x,z].headD 0 % 128 = 0)) : Option Unit) = some () by
        exact ite_eq_left (by simp [show m.pack = 1 from rfl,show m.pad = 0 from rfl]),
    Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [show [x,z].modifyHead (· / (m.pack : Int)) = [x,z] by simp [show m.pack = 1 from rfl],
    show (guard _ : Option Unit) = some () from ite_eq_left guard',Option.bind_some,
    axes,box_order,List.flatMap_map,Option.pure_def,Option.some.injEq]
  refine List.flatMap_congr fun e he => List.map_congr_left fun y hy => ?_
  rw [List.mem_range] at he hy
  have point := element H hi he a ha
  simp only [List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,Nat.mul_one,
    Int.natCast_zero,Int.add_zero,base,x,z] at point ⊢
  rw [point]
  have spot : sh + e/((64+1-1)/1)*m.pitch + e%((64+1-1)/1)*(2+m.pad) + y =
      adr (65536*s + 8192*i + 128*j + 2*e + y) := by
    rw [show m.pitch = 128 from rfl,show m.pad = 0 from rfl]; unfold sh adr; omega
  rw [spot,show m.span = 128 from rfl,show m.atom = 16 from rfl,sw_addr (.inl rfl),Layout.kv,
    ite_eq_left (by omega : 64*i+e < 512),show (64*i+e)/64 = i by omega,show (64*i+e)%64 = e by omega]
  split <;> rfl

end Lachesis.SparseAttention.Box
