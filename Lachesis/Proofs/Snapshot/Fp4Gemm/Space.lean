import Proofs.Snapshot.Fp4Gemm.Calls
import Proofs.Snapshot.Fp4Gemm.Host
import Proofs.Snapshot.Shared.Project.Dynamic
import Proofs.Snapshot.Shared.Project.Grant

/-! # Where the launch puts shared memory

A CTA's dynamic array starts 1024 bytes into its window, and a window is `2^24` bytes long. So `place r o` is byte `o` of the
array of the CTA of rank `r`: of the thread's own CTA through its shared window, of either CTA of its pair through the
cluster's. A byte is `octet u o`, `u` being the CTA's number in the grid, so that one name serves every thread that reaches it. -/
namespace Lachesis.Fp4
open Front Project

/-- Byte `o` of CTA `u`'s array, and the `k` bytes from there. -/
abbrev octet (u o : Nat) : Loc := .byte "__dynamic_shmem__0" (some (u,none)) o
abbrev bytes (u o k : Nat) : List Loc := Dynamic.bytes "__dynamic_shmem__0" u o k

theorem mem_bytes {l : Loc} {u o k : Nat} : l ∈ bytes u o k ↔ ∃ j < k, l = octet u (o+j) := by
  simp [bytes,Dynamic.bytes,octet,eq_comm]

theorem octet_mem {u u' o j k : Nat} : octet u j ∈ bytes u' o k ↔ u = u' ∧ o ≤ j ∧ j < o + k := by
  rw [mem_bytes]
  constructor
  · rintro ⟨i,hi,e⟩; cases e; omega
  · rintro ⟨rfl,lo,hi⟩; exact ⟨j-o,by omega,by rw [Nat.add_sub_cancel' lo]⟩

theorem octet_inj {u u' o o' : Nat} : octet u o = octet u' o' ↔ u = u' ∧ o = o' := by simp [octet]

theorem place_add (r o j : Nat) : place r o + j = place r (o+j) := Nat.add_assoc _ _ _

theorem place_window {r o : Nat} (ho : o < 228352) :
    place r o / PTX.ctaSharedWindow = r ∧ place r o % PTX.ctaSharedWindow = 1024 + o := by
  unfold place PTX.ctaSharedWindow; omega

variable {ℓ : KLaunch} {t : Thread ℓ} {r v o k w m : Nat} {sp : Win}

/-- A thread's names for shared memory: the window, the rank in the address and the CTA reached. -/
inductive Names (t : Thread ℓ) : Win → Nat → Nat → Prop
  | own : Names t (.sp .shared) (rank t) t.1.val
  | pair (r : Nat) (hr : r < 2) : Names t .cluster r (2 * pair t + r)

/-- The other CTA of the pair, by its number. -/
def other (t : Thread ℓ) : Nat := 2 * pair t + (1 - rank t)

theorem rank_lt (t : Thread ℓ) : rank t < 2 := Nat.mod_lt _ (by decide)
theorem own_eq (t : Thread ℓ) : 2 * pair t + rank t = t.1.val := by unfold pair rank; omega

set_option maxRecDepth 100000 in
theorem array : Dynamic program "__dynamic_shmem__0" 1024 1024 := ⟨by by_reduction,by by_reduction⟩

/-- What an operand of a multicast names in each CTA of the mask `z`, whose bits are `rs`. -/
theorem masked {R L : Type} {e : Env R L} {z a : Nat} {f : Nat → Nat} {rs : List Nat}
    (hz : (List.range (z.log2 + 1)).filter z.testBit = rs) (here : (e.locate .cluster 1 a).isSome)
    (go : ∀ q ∈ rs, e.mapa a q = some (f q)) :
    (e.dests .cluster (some z)).map (fun d => (d.1,d.2 a)) = rs.map fun q => (.cluster,some (f q)) := by
  rw [Env.dests,hz,List.map_map]
  refine List.map_congr_left fun q hq => Prod.ext rfl ?_
  simp [here,guard,go q hq]

/-- The CTA of rank `q` of a thread's pair, as the thread's `tcgen05` operations name its places. -/
noncomputable def side (t : Thread ℓ) (q : Nat) : Side Loc :=
  ⟨fun a => (((ℓ.prog program).env t).mapa a q).map (.cluster,·),if q = rank t then some else (pairOf ℓ.clusters t.1).peer⟩

set_option maxRecDepth 100000 in
theorem grouped : program.paired = true := by by_reduction

namespace Host
variable (h : Host ℓ)
include h

theorem volume : PTX.vol ℓ.cluster = 2 := by rw [h.cluster]; rfl

theorem cta_eq (t : Thread ℓ) (r : Nat) : ℓ.clusters.cta t.1 r = 2 * pair t + r := by
  have := t.1.isLt; have := h.ctas
  rw [Clusters.cta_corner,show ℓ.clusters = ⟨(2,1,crowd ℓ),(2,1,1)⟩ by rw [KLaunch.clusters,h.grid_eq,h.cluster]]
  simp only [linearIndex,pos,pair]
  omega

theorem route (n : Names t sp r v) : Dynamic.Route ℓ t.1 sp r v := by
  cases n with
  | own => rw [← h.rank_eq t]; exact .here
  | pair r hr => rw [← h.cta_eq t r]; exact .there r (by rw [h.volume]; exact hr)

/-- **An address names the byte it says.** -/
theorem located (n : Names t sp r v) (hi : o < 228352) (al : 1024 % k = 0) (ho : o % k = 0) :
    ((ℓ.prog program).env t).locate sp k (place r o) = some (octet v o) :=
  array.locate (h.route n) (by rw [h.dyn]; exact hi) (by unfold PTX.ctaSharedWindow; omega) al ho

/-- `m` bytes at an address aligned to `k`. -/
theorem stretch (n : Names t sp r v) (pos : 0 < m) (hi : o + m ≤ 228352) (al : 1024 % k = 0) (ho : o % k = 0) :
    ((ℓ.prog program).env t).bytes sp k m (place r o) = some (bytes v o m) :=
  array.region (h.route n) pos (by rw [h.dyn]; exact hi) (by unfold PTX.ctaSharedWindow; omega) al ho

theorem mbar (n : Names t sp r v) (hi : o + 8 ≤ 228352) (ho : o % 8 = 0) :
    ((ℓ.prog program).env t).mbar sp (place r o) = some (bytes v o 8) := h.stretch n (by decide) hi (by decide) ho

/-- `m` elements of `w` bytes. -/
theorem elems (n : Names t sp r v) (pos : 0 < w * m) (hi : o + m * w ≤ 228352) (al : 1024 % (w * m) = 0) (ho : o % (w * m) = 0) :
    ((ℓ.prog program).env t).elems sp w m (place r o) = some ((List.range m).map fun i => bytes v (o + i * w) w) := by
  have here := h.located n (by rw [Nat.mul_comm] at pos; omega) al ho
  simp only [Env.elems,here,Option.isSome_some,guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi' => mapM_some fun j hj => ?_
  have := List.mem_range.mp hj
  have : i * w + w ≤ m * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (List.mem_range.mp hi')
  rw [Nat.add_assoc,place_add,← Nat.add_assoc]
  exact h.located n (by omega) (Nat.mod_one _) (Nat.mod_one _)

/-- `mapa` moves an address to the same place of the CTA of rank `q`. -/
theorem mapa (hr : r < 2) (hq : q < 2) (ho : o < 228352) : ((ℓ.prog program).env t).mapa (place r o) q = some (place q o) := by
  obtain ⟨div,rem⟩ := place_window (r := r) ho
  change mapaOf (PTX.vol ℓ.cluster) (place r o) q = _
  rw [mapaOf,h.volume,div,rem,ite_eq_left (And.intro hr hq),place,Nat.add_assoc]; rfl

theorem ranked (hr : r < 2) (ho : o < 228352) : ((ℓ.prog program).env t).rank (place r o) = some r := by
  have m (q : Nat) (hq : q < 2) := h.mapa (t := t) hr hq ho
  have r01 : r = 0 ∨ r = 1 := by omega
  rw [Env.rank,show List.range 32 = 0 :: 1 :: (List.range 30).map (· + 2) by decide]
  rcases r01 with rfl | rfl
  · simp [List.find?,m]
  · have : (place 0 o == place 1 o) = false := beq_false_of_ne (by unfold place; omega)
    simp [List.find?,m,this]

/-- **Where a commit or a copy with a CTA mask lands**: at the address's place in each CTA of the mask. -/
theorem dests {z : Nat} {rs : List Nat} (hz : (List.range (z.log2 + 1)).filter z.testBit = rs) (small : ∀ q ∈ rs, q < 2)
    (hr : r < 2) (ho : o < 228352) : (((ℓ.prog program).env t).dests .cluster (some z)).map (fun d => (d.1,d.2 (place r o))) =
      rs.map fun q => (.cluster,some (place q o)) :=
  masked (f := (place · o)) hz (by rw [h.located (.pair r hr) ho (Nat.mod_one _) (Nat.mod_one _)]; rfl)
    fun q hq => h.mapa hr (small q hq) ho

/-- Mask 3 is the pair. -/
theorem both (hr : r < 2) (ho : o < 228352) :
    (((ℓ.prog program).env t).dests .cluster (some 3)).map (fun d => (d.1,d.2 (place r o))) =
      [(.cluster,some (place 0 o)),(.cluster,some (place 1 o))] :=
  h.dests (rs := [0,1]) (by decide) (by decide) hr ho

/-- A load's mask is the other CTA alone. -/
theorem across (hr : r < 2) (ho : o < 228352) :
    (((ℓ.prog program).env t).dests .cluster (some (2 - rank t))).map (fun d => (d.1,d.2 (place r o))) =
      [(.cluster,some (place (1 - rank t) o))] := by
  refine h.dests (rs := [1 - rank t]) ?_ (by simp) hr ho
  have q := rank_lt t
  have : rank t = 0 ∨ rank t = 1 := by omega
  rcases this with e | e <;> rw [e] <;> decide

/-- The CTAs a `tcgen05` operation spans are the pair, the even one first. -/
theorem sides (t : Thread ℓ) : ((ℓ.prog program).env t).sides = some [side t 0,side t 1] := by
  have r := rank_lt t
  have w : ((ℓ.prog program).env t).rank ((ℓ.prog program).env t).window = some (rank t) := by
    rw [← h.rank_eq t]; exact windowRank h.admits.tiles (by rw [h.volume]; decide) _ _
  rw [Env.sides,show ((ℓ.prog program).env t).pair = some (pairOf ℓ.clusters t.1) from ite_eq_left (e := none) grouped]
  simp only [w,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.map_cons,List.map_nil,side,Lachesis.route,ite_true]
  rcases (show rank t = 0 ∨ rank t = 1 by omega) with e | e <;> rw [e] <;> rfl

/-- What a side's names reach: the shared byte at the same place in CTA `q` of the pair, and its cell and its allocator. -/
theorem side_sh {q : Nat} (hq : q < 2) (ho : o < 228352) : (side t q).sh (place (rank t) o) = some (.cluster,place q o) := by
  change (((ℓ.prog program).env t).mapa _ q).map _ = _
  rw [h.mapa (rank_lt t) hq ho]; rfl

theorem side_tm {q : Nat} (hq : q < 2) : (side t q).tm (.alloc t.1) = some (.alloc (2 * pair t + q)) ∧
    ∀ r k, (side t q).tm (.cell t.1 r k) = some (.cell (2 * pair t + q) r k) := by
  have r := rank_lt t
  have own := own_eq t
  by_cases e : q = rank t
  · subst e; simp [side,own]
  have peer : peerCta ℓ.clusters t.1 = some (2 * pair t + q) := by
    rw [peerCta,h.rank_eq t,show rank t ^^^ 1 = q by
      rcases (show rank t = 0 ∧ q = 1 ∨ rank t = 1 ∧ q = 0 by omega) with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> rfl,
      ite_eq_left (by rw [h.volume]; exact hq),h.cta_eq]
  simp [side,e,pairOf,peer]

end Host
end Lachesis.Fp4
