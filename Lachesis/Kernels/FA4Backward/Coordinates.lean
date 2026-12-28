import Kernels.FA4Backward.Setup
import Kernels.FA4Backward.Layout

/-!
# Launch coordinates

The quotients and remainders below are the register expressions in
`Entry.xyz` and `Entry.pair`. The inverse uses the front end's x-fastest
index, also used by the accumulator writers. The two CTAs of every pair
share a pack and batch. A pair never crosses a grid row boundary.
-/

namespace Lachesis.Backward.Setup
open Front

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {S : Launches} (D : Setup S) (t : S.Thread)

/-! ## From a thread to launch coordinates -/

theorem xyz_bounds {x y z n : Nat} (grid : (job t).ℓ.grid = (x,y,z))
    (nt : (job t).ℓ.block = (n,1,1)) :
    tid t < n ∧ block t % x < x ∧ block t / x % y < y ∧ block t / (x*y) < z ∧
      block t = linearIndex (x,y,z) (block t % x, block t / x % y, block t / (x*y)) := by
  have hb : block t < PTX.vol (job t).ℓ.grid := t.2.1.isLt
  rw [grid] at hb
  obtain ⟨hx,hy,hz⟩ := pos_lt hb
  exact ⟨tid_lt t nt, hx, hy, hz, (linearIndex_pos (x,y,z) (block t)).symm⟩

theorem pre_bounds (ht : t.1.val = 0) :
    let x := D.c.tiles
    let y := D.c.packs
    tid t < 256 ∧ block t % x < x ∧ block t / x % y < y ∧ block t / (x*y) < D.c.batch ∧
      block t = linearIndex (x,y,D.c.batch) (block t % x, block t / x % y, block t / (x*y)) := by
  apply xyz_bounds t
  · rw [D.pre t ht]; exact D.inv.pre.shape.1
  rw [D.pre t ht]; exact D.inv.pre.shape.2.1

theorem dq_bounds (ht : t.1.val = 2) :
    let x := D.c.tiles
    let y := D.c.packs
    tid t < 128 ∧ block t % x < x ∧ block t / x % y < y ∧ block t / (x*y) < D.c.batch ∧
      block t = linearIndex (x,y,D.c.batch) (block t % x, block t / x % y, block t / (x*y)) := by
  apply xyz_bounds t
  · rw [D.dq t ht]; exact D.inv.dq.shape.1
  rw [D.dq t ht]; exact D.inv.dq.shape.2.1

theorem kv_bounds (ht : t.1.val = 3 ∨ t.1.val = 4) :
    let x := (D.c.keys+127)/128
    let y := D.c.heads
    tid t < 128 ∧ block t % x < x ∧ block t / x % y < y ∧ block t / (x*y) < D.c.batch ∧
      block t = linearIndex (x,y,D.c.batch) (block t % x, block t / x % y, block t / (x*y)) := by
  apply xyz_bounds t
  · rcases ht with h | h
    · rw [D.dk t h]; exact D.inv.dk.shape.1
    rw [D.dv t h]; exact D.inv.dv.shape.1
  rcases ht with h | h
  · rw [D.dk t h]; exact D.inv.dk.shape.2.1
  rw [D.dv t h]; exact D.inv.dv.shape.2.1

theorem main_bounds (ht : t.1.val = 1) :
    let x := 2*D.c.pairs
    let p := block t % x / 2
    let r := block t % 2
    let a := block t / x % D.c.packs
    let b := block t / (x*D.c.packs)
    tid t < 512 ∧ p < D.c.pairs ∧ r < 2 ∧ a < D.c.packs ∧ b < D.c.batch ∧
      block t % x = 2*p+r ∧ block t = linearIndex (x,D.c.packs,D.c.batch) (2*p+r,a,b) := by
  intro x p r a b
  have grid : (job t).ℓ.grid = (x,D.c.packs,D.c.batch) := by
    rw [D.main t ht]; exact D.inv.main.shape.1
  have nt : (job t).ℓ.block = (512,1,1) := by
    rw [D.main t ht]; exact D.inv.main.shape.2.1
  obtain ⟨hi,hx,ha,hb,index⟩ := xyz_bounds t grid nt
  have hp : p < D.c.pairs := by dsimp only [p,x] at hx ⊢; omega
  have splitX : block t % x = 2*p+r := by
    have part := Nat.div_add_mod (block t % x) 2
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ x from dvd_mul_right _ _)] at part
    exact part.symm
  rw [splitX] at index
  exact ⟨hi, hp, Nat.mod_lt _ (by decide), ha, hb, splitX, index⟩

include D in
/-- The last inequality is the full-warp premise of `KLaunch.env_elected`. -/
theorem warp_bounds :
    let w := if t.1.val = 0 then 8 else if t.1.val = 1 then 16 else 4
    warp t < w ∧ lane t < 32 ∧ 32*warp t + lane t = tid t ∧
      warp t * 32 + 32 ≤ (job t).ℓ.nthreads := by
  intro w
  have count : (job t).ℓ.nthreads = 32*w := by
    unfold w KLaunch.nthreads
    have hs := D.jobs t
    rcases (show t.1.val = 0 ∨ t.1.val = 1 ∨ t.1.val = 2 ∨ t.1.val = 3 ∨ t.1.val = 4 by omega)
      with h | h | h | h | h
    · rw [D.pre t h,D.inv.pre.shape.2.1,h]; rfl
    · rw [D.main t h,D.inv.main.shape.2.1,h]; rfl
    · rw [D.dq t h,D.inv.dq.shape.2.1,h]; rfl
    · rw [D.dk t h,D.inv.dk.shape.2.1,h]; rfl
    rw [D.dv t h,D.inv.dv.shape.2.1,h]; rfl
  have h : tid t < (job t).ℓ.nthreads := t.2.2.isLt
  rw [count] at h ⊢
  unfold warp lane
  omega

/-- Limits for the operands of the entry address calculations. The
flattened block number itself need not fit in a 32-bit register. -/
theorem grid_widths :
    D.c.tiles < 2^17 ∧ 2*D.c.pairs < 2^17 ∧ (D.c.keys+127)/128 < 2^17 ∧
      D.c.packs < 2^16 ∧ D.c.heads < 2^15 ∧ D.c.batch < 2^16 := by
  obtain ⟨_,_,_,m,p,k,_⟩ := Layout.widths D.inv.sizes
  obtain ⟨hb,ha⟩ := D.inv.sizes.grid
  refine ⟨m,p,k.trans_lt p,by omega,?_,by omega⟩
  unfold Call.packs at ha
  omega

/-! ## From a specified tile back to the register values -/

theorem xyz_coords {x y z m a b : Nat} (hm : m < x) (ha : a < y)
    (idx : block t = linearIndex (x,y,z) (m,a,b)) :
    block t % x = m ∧ block t / x % y = a ∧ block t / (x*y) = b := by
  rw [idx]
  simpa only [pos,Prod.mk.injEq] using
    (pos_linearIndex (e := (x,y,z)) (p := (m,a,b)) hm ha)

theorem pair_coords {p r a b : Nat} (hp : p < D.c.pairs) (hr : r < 2) (ha : a < D.c.packs)
    (idx : block t = linearIndex (2*D.c.pairs,D.c.packs,D.c.batch) (2*p+r,a,b)) :
    let x := 2*D.c.pairs
    block t % x = 2*p+r ∧ block t % x / 2 = p ∧
      block t / x % D.c.packs = a ∧ block t / (x*D.c.packs) = b ∧ block t % 2 = r := by
  intro x
  obtain ⟨hx,hy,hz⟩ := xyz_coords t (show 2*p+r < x by dsimp only [x]; omega) ha idx
  have rank := Nat.mod_mod_of_dvd (block t) (show 2 ∣ x from dvd_mul_right _ _)
  rw [hx] at rank
  exact ⟨hx, by rw [hx]; omega, hy, hz, by omega⟩

/-! ## Existence and uniqueness of the thread at given coordinates -/

/-- As in AllReduce's Ring.Thread, the launch fixes both `Fin` bounds. -/
theorem thread_ext {u v : S.Thread} (launch : u.1.val = v.1.val)
    (cta : block u = block v) (i : tid u = tid v) : u = v := by
  obtain ⟨k,b,a⟩ := u
  obtain ⟨k',b',a'⟩ := v
  obtain rfl : k = k' := Fin.ext launch
  rw [show b = b' from Fin.ext cta, show a = a' from Fin.ext i]

theorem thread_at {j x y z n m a b i : Nat} {g : Launched}
    (pick : [D.A,D.M,D.Q,D.K,D.V][j]? = some g)
    (grid : g.ℓ.grid = (x,y,z)) (nt : g.ℓ.block = (n,1,1))
    (hm : m < x) (ha : a < y) (hb : b < z) (hi : i < n) :
    ∃! u : S.Thread, u.1.val = j ∧ block u = linearIndex (x,y,z) (m,a,b) ∧ tid u = i := by
  rw [← D.ls] at pick
  obtain ⟨lt,idx⟩ := List.getElem?_eq_some_iff.mp pick
  let k : Fin S.launches.length := ⟨j,lt⟩
  have act : S.launches[k] = g := idx
  have hc : linearIndex (x,y,z) (m,a,b) < S.launches[k].ℓ.nctas := by
    rw [act,KLaunch.nctas,grid]
    exact linearIndex_lt hm ha hb
  have ht : i < S.launches[k].ℓ.nthreads := by
    simpa only [act,KLaunch.nthreads,nt,PTX.vol,Nat.mul_one] using hi
  refine ⟨⟨k,⟨_,hc⟩,⟨_,ht⟩⟩, ⟨rfl,rfl,rfl⟩, ?_⟩
  rintro u ⟨launch,cta,tile⟩
  exact thread_ext launch cta tile

theorem pre_thread {m a b i : Nat} (hm : m < D.c.tiles) (ha : a < D.c.packs)
    (hb : b < D.c.batch) (hi : i < 256) :
    ∃! u : S.Thread, u.1.val = 0 ∧
      block u = linearIndex (D.c.tiles,D.c.packs,D.c.batch) (m,a,b) ∧ tid u = i :=
  D.thread_at (j := 0) (g := D.A) rfl D.inv.pre.shape.1 D.inv.pre.shape.2.1 hm ha hb hi

theorem main_thread {p r a b i : Nat} (hp : p < D.c.pairs) (hr : r < 2)
    (ha : a < D.c.packs) (hb : b < D.c.batch) (hi : i < 512) :
    ∃! u : S.Thread, u.1.val = 1 ∧
      block u = linearIndex (2*D.c.pairs,D.c.packs,D.c.batch) (2*p+r,a,b) ∧ tid u = i :=
  D.thread_at (j := 1) (g := D.M) rfl D.inv.main.shape.1 D.inv.main.shape.2.1
    (show 2*p+r < 2*D.c.pairs by omega) ha hb hi

theorem dq_thread {m a b i : Nat} (hm : m < D.c.tiles) (ha : a < D.c.packs)
    (hb : b < D.c.batch) (hi : i < 128) :
    ∃! u : S.Thread, u.1.val = 2 ∧
      block u = linearIndex (D.c.tiles,D.c.packs,D.c.batch) (m,a,b) ∧ tid u = i :=
  D.thread_at (j := 2) (g := D.Q) rfl D.inv.dq.shape.1 D.inv.dq.shape.2.1 hm ha hb hi

theorem kv_thread {j m a b i : Nat} (hj : j = 3 ∨ j = 4)
    (hm : m < (D.c.keys+127)/128) (ha : a < D.c.heads) (hb : b < D.c.batch) (hi : i < 128) :
    ∃! u : S.Thread, u.1.val = j ∧
      block u = linearIndex ((D.c.keys+127)/128,D.c.heads,D.c.batch) (m,a,b) ∧ tid u = i := by
  rcases hj with rfl | rfl
  · exact D.thread_at (j := 3) (g := D.K) rfl D.inv.dk.shape.1 D.inv.dk.shape.2.1 hm ha hb hi
  exact D.thread_at (j := 4) (g := D.V) rfl D.inv.dv.shape.1 D.inv.dv.shape.2.1 hm ha hb hi

/-! ## The two ranks of each main cluster -/

include D in
theorem single_rank (ht : t.1.val ≠ 1) :
    (job t).ℓ.clusters.rank (block t) = 0 ∧ (job t).ℓ.clusters.clu (block t) = block t := by
  have shape : (job t).ℓ.cluster = (1,1,1) := by
    have hs := D.jobs t
    rcases (show t.1.val = 0 ∨ t.1.val = 2 ∨ t.1.val = 3 ∨ t.1.val = 4 by omega)
      with h | h | h | h
    · rw [D.pre t h]; exact D.inv.pre.shape.2.2.1
    · rw [D.dq t h]; exact D.inv.dq.shape.2.2.1
    · rw [D.dk t h]; exact D.inv.dk.shape.2.2.1
    rw [D.dv t h]; exact D.inv.dv.shape.2.2.1
  rw [KLaunch.clusters,shape]
  exact ⟨Clusters.rank_one _ _, Clusters.cta_one _ _⟩

theorem main_rank (n : Nat) : D.M.ℓ.clusters.rank n = n%2 := by
  simp [Nat.mod_one,Clusters.rank,Clusters.place,pos,D.inv.main.shape.1,
    D.inv.main.shape.2.2.1,Nat.mod_mod_of_dvd n (show 2 ∣ 2*D.c.pairs from dvd_mul_right _ _)]

theorem main_cta (n : Nat) {r : Nat} (hr : r < 2) :
    D.M.ℓ.clusters.cta n r = n - n%2 + r := by
  have raw := linearIndex_pos (2*D.c.pairs,D.c.packs,D.c.batch) n
  simp only [linearIndex,pos] at raw
  have rank := Nat.mod_mod_of_dvd n (show 2 ∣ 2*D.c.pairs from dvd_mul_right _ _)
  have low := Nat.mod_le (n%(2*D.c.pairs)) 2
  rw [rank] at low
  simp only [Clusters.cta_corner,KLaunch.clusters,D.inv.main.shape.1,D.inv.main.shape.2.2.1,
    pos,linearIndex,Nat.mul_one,Nat.mod_one,Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr,
    Nat.add_zero,Nat.sub_zero,rank]
  omega

theorem main_even (n : Nat) :
    D.M.ℓ.clusters.clu n = n - n%2 ∧ evenCta D.M.ℓ.clusters n = n - n%2 := by
  have zero := D.main_cta n (by decide : 0 < 2)
  rw [Nat.add_zero] at zero
  refine ⟨zero, ?_⟩
  rw [evenCta,D.main_rank,Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 2)),Nat.sub_self]
  exact zero

theorem main_peer (n : Nat) :
    peerCta D.M.ℓ.clusters n = some (n - n%2 + (1-n%2)) := by
  have swap : ((n%2) ^^^ 1) = 1-n%2 := by
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h <;> rw [h] <;> decide
  have hr : 1-n%2 < 2 := by omega
  have size : PTX.vol D.M.ℓ.clusters.shape = 2 := by
    change PTX.vol D.M.ℓ.cluster = 2
    rw [D.inv.main.shape.2.2.1]; rfl
  rw [peerCta,D.main_rank,swap,size,ite_eq_left hr,D.main_cta n hr]

include D in
/-- At either rank there is exactly one thread with a given local id.
Uniqueness uses the front end's cluster name, as in barrier participation. -/
theorem rank_thread (ht : t.1.val = 1) {r i : Nat} (hr : r < 2) (hi : i < 512) :
    let K := (job t).ℓ.clusters
    ∃! u : S.Thread, u.1.val = 1 ∧ K.clu (block u) = K.clu (block t) ∧
      K.rank (block u) = r ∧ tid u = i := by
  intro K
  have tiles : K.Tiles := (D.admitted t).tiles
  have hv : r < PTX.vol K.shape := by
    change r < PTX.vol (job t).ℓ.cluster
    rw [D.main t ht,D.inv.main.shape.2.2.1]
    exact hr
  have bound : block t < PTX.vol K.grid := t.2.1.isLt
  obtain ⟨hc,rank,clu⟩ := Clusters.cta_spec tiles bound hv
  have hi' : i < (job t).ℓ.nthreads := by
    rw [D.main t ht,KLaunch.nthreads,D.inv.main.shape.2.1]
    exact hi
  let u : S.Thread := ⟨t.1,⟨_,hc⟩,⟨i,hi'⟩⟩
  refine ⟨u, ⟨ht,clu,rank,rfl⟩, ?_⟩
  rintro v ⟨h,cl,ra,iv⟩
  have bv : block v < PTX.vol K.grid := by
    have eq : job v = job t := (D.main v h).trans (D.main t ht).symm
    change block v < (job t).ℓ.nctas
    rw [← eq]
    exact v.2.1.isLt
  have eqv := Clusters.cta_rank tiles bound bv cl
  rw [ra] at eqv
  exact thread_ext (h.trans ht.symm) eqv.symm iv

/-- The peer of an even CTA has the same cluster id, x-coordinate
larger by one and rank one. -/
theorem peer_one (ht : t.1.val = 1) (even : block t % 2 = 0) {i : Nat} (hi : i < 512) :
    let x := 2*D.c.pairs
    let y := D.c.packs
    ∃! u : S.Thread, u.1.val = 1 ∧ block u = block t+1 ∧ tid u = i ∧
      peerCta (job t).ℓ.clusters (block t) = some (block u) ∧
      block u % x = block t % x + 1 ∧ block u % x / 2 = block t % x / 2 ∧
      block u / x % y = block t / x % y ∧ block u / (x*y) = block t / (x*y) ∧ block u % 2 = 1 := by
  intro x y
  obtain ⟨_,hp,_,ha,hb,row,idx⟩ := D.main_bounds t ht
  rw [even,Nat.add_zero] at row idx
  obtain ⟨u,⟨hu,bu,iu⟩,_⟩ := D.main_thread hp (by decide : 1 < 2) ha hb hi
  obtain ⟨hx,hp',hy,hz,hr⟩ := D.pair_coords u hp (by decide : 1 < 2) ha bu
  have next : block u = block t+1 := by
    simp only [linearIndex] at idx bu
    omega
  refine ⟨u, ⟨hu,next,iu,?_,?_,hp',hy,hz,hr⟩, ?_⟩
  · simp only [D.main t ht,D.main_peer,even,next,Nat.sub_zero]
  · exact hx.trans (congrArg (· + 1) row.symm)
  rintro v ⟨hv,bv,iv,_⟩
  exact thread_ext (hv.trans hu.symm) (bv.trans next.symm) (iv.trans iu.symm)

end Lachesis.Backward.Setup

#print axioms Lachesis.Backward.Setup.rank_thread
#print axioms Lachesis.Backward.Setup.peer_one
