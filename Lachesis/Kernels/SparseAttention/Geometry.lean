import Kernels.SparseAttention.Descriptor
import Proofs.Kit.Matrix.Operands

/-!
# Footprints in issue order

K and V are views of the same shared stage, with K also reading rotary.
Q copies have exactly the footprint of K at Q's stage, yet read four
bytes at a time. A product's accumulating read follows the logical
output order, including the split between the two sets of 64 lanes.
-/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
    {c s i j e y h b u r z a n : Nat} {acc : Bool}

/-- Lane-major sequence of 16-term BF16 rows. -/
def rows16 (c m : Nat) (f : Nat → Nat → Nat → Nat) :=
  (List.range m).flatMap fun r => (List.range 16).flatMap fun z =>
    (List.range 2).map fun y => sm c (f r z y)

def keys (c s i : Nat) := rows16 c 128 fun r z => kv s (r%64) (feature (r/64) (16*i+z))
def probs (c i : Nat) := rows16 c 64 fun h z => p h (16*i+z)
def vals (c s u i : Nat) := rows16 c 256 fun r z => kv s (16*i+z) (256*u+r)

def dst (c a n : Nat) :=
  (List.range 64).flatMap fun h => (List.range n).map fun j =>
    Loc.cell c (h + 64*(j/(n/2))) (a + j%(n/2))

theorem dst_ne (hn : 0 < n) : dst c a n ≠ [] := by
  apply List.ne_nil_of_mem (a := Loc.cell c (0 + 64*(0/(n/2))) (a + 0%(n/2)))
  exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by decide),
    List.mem_map.mpr ⟨0,List.mem_range.mpr hn,rfl⟩⟩

theorem dst_at (hh : h < 64) (hj : j < n) :
    (dst c a n)[n*h+j]? = some (.cell c (h + 64*(j/(n/2))) (a + j%(n/2))) := by
  rw [dst, List.flatMap_def,
    flatten_getElem? (n := n) (fun z hz => by rcases List.mem_map.mp hz with ⟨_,_,rfl⟩; simp) hj]
  simp [List.getElem?_range hh, List.getElem?_range hj]

theorem mem_dst {l : Loc} (hn : n = 128 ∨ n = 256) :
    l ∈ dst c a n ↔ l ∈ rectangle c a 128 (n/2) := by
  rw [mem_rectangle]
  simp only [dst,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨h, hh, j, hj, rfl⟩
    exact ⟨_, by rcases hn with rfl | rfl <;> omega, _, by rcases hn with rfl | rfl <;> omega, rfl⟩
  · rintro ⟨r, hr, z, hz, rfl⟩
    refine ⟨r%64, by omega, z + (n/2)*(r/64), ?_, ?_⟩
    · rcases hn with rfl | rfl <;> omega
    · congr 1 <;> rcases hn with rfl | rfl <;> omega

private theorem cells {x : Mma} (hk : x.kind = .wsF16) (hm : x.masks = [])
    (hr : x.m = 64) (hn : x.n = 128 ∨ x.n = 256) (ha : x.d + x.n/2 ≤ 512) :
    (env k d t).mmaCells x = some (dst t.1 x.d x.n) := by
  have place (r j : Nat) : x.dAt r j = (r + 64*(j/(x.n/2)), j%(x.n/2)) := by
    simp [Mma.dAt, Mma.splitD, hk]
  have hd : x.d = 2^16*0 + x.d := (Nat.zero_add _).symm
  refine (locate_D k d t.1 t.2 hd ?_ ?_).trans ?_
  · rintro ⟨r,j⟩ h
    obtain ⟨h1,h2,-⟩ := Mma.mem_cells.mp h
    rw [place]; dsimp only
    rcases hn with hn | hn <;> rw [hn] <;> omega
  · rintro ⟨r,j⟩ _
    rw [place]; dsimp only
    rcases hn with hn | hn <;> rw [hn] <;> omega
  · rw [Mma.cells_of_masks hm, hr, Nat.div_one]
    simp only [dst,List.map_flatMap,List.map_map,Function.comp_def,place,Nat.zero_add]

theorem qk_cells : (env k d t).mmaCells (qk s i) = some (dst t.1 400 128) :=
  cells (x := qk s i) rfl rfl rfl (.inl rfl) (by simp only [qk]; decide)

theorem pv_cells (hu : u < 2) :
    (env k d t).mmaCells (pv s u i acc) = some (dst t.1 (128*u) 256) :=
  cells (x := pv s u i acc) rfl rfl rfl (.inr rfl) (by simp only [pv]; omega)

theorem q_span (hi : i < 18) :
    (env k d t).span (qCol i) 128 8 = some (rectangle t.1 (qCol i) 128 8) :=
  locate_span k d t.1 t.2 le_rfl (by have := q_range hi; omega)

private theorem shared (H : Setup k d) {dc : Desc} {v m : Nat} {tr : Bool}
    {f : Nat → Nat → Nat → Nat} (hd : Desc.of v = some dc)
    (hf : ∀ r < m, ∀ z < 16, ∀ y < 2,
      dc.address tr 2 r z + y = adr (f r z y) ∧ f r z y < smBytes) :
    shared_operand (env k d t) .wsF16 v tr m (rows16 t.1 m f) := by
  refine ⟨dc,hd,?_⟩
  let js := (List.range m).flatMap fun r => (List.range 16).flatMap fun z =>
    (List.range 2).map fun y => (r,z,y)
  have e : dc.offsets .wsF16 tr m =
      js.map (fun q => dc.address tr 2 q.1 q.2.1 + q.2.2) := by
    simp only [Desc.offsets, js, List.map_flatMap, List.map_map]; rfl
  have e' : rows16 t.1 m f = js.map (fun q => sm t.1 (f q.1 q.2.1 q.2.2)) := by
    simp only [rows16, js, List.map_flatMap, List.map_map]; rfl
  rw [e, e', List.mapM_map]
  refine mapM_all fun q hq => ?_
  simp only [js,List.mem_flatMap,List.mem_map,List.mem_range] at hq
  obtain ⟨r, hr, z, hz, y, hy, rfl⟩ := hq
  obtain ⟨eq,lt⟩ := hf r hr z hz y hy
  dsimp only [Function.comp_apply]
  rw [eq]
  exact H.own t (.inl rfl) lt (Nat.mod_one _) (Nat.mod_one _)

theorem qk_reads (H : Setup k d) (hs : s < 3) (hi : i < 18) :
    (env k d t).mmaReads (qk s i) = some (inputFP true (i != 0)
      (rectangle t.1 (qCol i) 128 8) (keys t.1 s i) (dst t.1 400 128)) := by
  refine mmaReads_at (x := qk s i) (H.window t) rfl rfl ?_ ?_ qk_cells (dst_ne (by decide))
  · simp only [qk, ↓reduceIte, show MmaKind.wsF16.k * MmaKind.wsF16.bits / 32 = 8 by decide +kernel]
    exact q_span hi
  · refine shared H (k_decode s hs i hi) fun r hr z hz y hy => ?_
    change r < 128 at hr
    change (kDesc s i).address false 2 r z + y = _ ∧ _
    rw [k_at hi hr hz, adr_add, ← kv_byte hy]
    exact ⟨rfl, kv_lt hs (by omega) (feature_lt (by omega) hi hz) hy⟩

theorem pv_reads (H : Setup k d) (hs : s < 3) (hu : u < 2) (hi : i < 4) :
    (env k d t).mmaReads (pv s u i acc) = some (inputFP false acc
      (probs t.1 i) (vals t.1 s u i) (dst t.1 (128*u) 256)) := by
  refine mmaReads_at (x := pv s u i acc) (H.window t) rfl rfl ?_ ?_ (pv_cells hu) (dst_ne (by decide))
  · refine shared H (p_decode i hi) fun r hr z hz y hy => ?_
    change r < 64 at hr
    change (pDesc i).address false 2 r z + y = adr (p r (16*i+z) y) ∧ _
    rw [p_at]
    have := p_range hr (show 16*i+z < 64 by omega) hy
    unfold smBytes adr
    constructor
    · unfold p; omega
    · omega
  · refine shared H (v_decode s hs u hu i hi) fun r hr z hz y hy => ?_
    change r < 256 at hr
    change (vDesc s u i).address true 2 r z + y = _ ∧ _
    rw [v_at hu hr, adr_add, ← kv_byte hy]
    exact ⟨rfl, kv_lt hs (by omega) (by omega) hy⟩

end Lachesis.SparseAttention.Layout
