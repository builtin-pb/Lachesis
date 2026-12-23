import Proofs.FA4.Output
import Proofs.Kit.Kit
import Proofs.Kit.TensorRows

/-!
# The launch's actual bytes

The dynamic array is the CTA's only shared variable. Its base and alignment come from the decode. All global accesses go to allocations, whose boundaries may cut through an LSE element. A tensor map needs alignment at its base and at its box origin, even on a clipped copy.
-/

namespace Lachesis.FA4

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {c t i n sh al : Nat} {m : Tmap}

def shared (c b : Nat) : Loc := .byte "__dynamic_shmem__0" (some (c,none)) b

theorem array_at (hd : decodeKernelText text = .ok d) (dyn : Nat) :
    ((d.vars dyn).vars.filter (·.space == .shared)) =
      [⟨"__dynamic_shmem__0", .shared, 1024, dyn, 1024, []⟩] := by
  have h : (decodeKernelText text).toOption.map
      (fun d => (d.ext, d.V.vars.filter (·.space == .shared))) =
      some (some "__dynamic_shmem__0", [⟨"__dynamic_shmem__0", .shared, 1024, 0, 1024, []⟩]) := by
    native_decide
  rw [hd] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  rw [KDecoded.vars_shared, h.2, h.1]
  rfl

theorem locate_global (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (c t al n : Nat) :
    (ℓ.env d c t).locate (.sp .global) al n = ℓ.allocLoc al n := by
  have h := no_globals
  rw [hd] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq, List.all_eq_true, bne_iff_ne] at h
  have e : d.V.vars.filter (·.space == .global) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨hv, hs⟩ := List.mem_filter.mp hv
    exact h _ hv (by simpa using hs)
  change ℓ.locate d c t (.sp .global) al n = _
  simp only [KLaunch.locate, Vars.locateIn, KDecoded.vars_locate d _ (show Space.global ≠ .shared by decide)]
  simp [Vars.locate, e]

theorem locate_shared (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) {w : Win}
    (hw : w = .sp .shared ∨ w = .cluster) (c t : Nat)
    (hn : n < 232448) (ha : 1024 % al = 0) (he : n % al = 0) :
    (ℓ.env d c t).locate w al (1024 + n) = some (shared c n) := by
  have h : 1024 + n < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
  have hg : 1024 + n < 1024 + ℓ.dyn := by have := hc.smem; omega
  change ℓ.locate d c t w al (1024 + n) = _
  rcases hw with rfl | rfl <;>
    simp [KLaunch.locate, hc.cluster, Vars.locateIn, Vars.locate, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
      array_at hd, ha, he, hg, shared, Nat.mod_one, KLaunch.clusters]

theorem shared_bytes (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) {w : Win}
    (hw : w = .sp .shared ∨ w = .cluster) (c t : Nat) {k : Nat}
    (hn : n < 232448) (ht : n + k ≤ 232448) (ha : 1024 % al = 0) (he : n % al = 0) :
    (ℓ.env d c t).bytes w al k (1024+n) = some ((List.range k).map fun j => shared c (n+j)) := by
  unfold Env.bytes
  rw [locate_shared hd hc hw _ _ hn ha he]
  change (List.range k).mapM (fun j => (ℓ.env d c t).locate w 1 (1024+n+j)) = _
  apply mapM_some
  intro j hj
  rw [Nat.add_assoc]
  exact locate_shared hd hc hw _ _ (by rw [List.mem_range] at hj; omega) (by decide) (Nat.mod_one _)

theorem map_admitted (ha : ℓ.Admits d) (hm : m ∈ mapAt ℓ d i) :
    m.Ok ∧ (ℓ.allocLoc 16 m.base).isSome := by
  obtain ⟨q, -, hq⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨left, right, he, -⟩ := List.lookup_eq_some_iff.mp hq
  have hf := ha.2.2.2.2.2.2.2.2.1 (paramGeneric + q.base, m) (by rw [he]; simp)
  exact ⟨hf.1, Tmap.allocated hf.2.2⟩

/-- A tile's rows are 128 bytes, so its map has no padding. -/
theorem Tile.unpadded (hm : Tile m) (ok : m.Ok) : m.pad = 0 := by
  obtain ⟨a, b, c, e, he, hs, ha, _⟩ := hm.axes
  exact ok.unpadded (a := a) (by rw [he]; rfl) (by simp [hs, ha])

theorem Tile.bytes_some (hm : Tile m) (ho : m.Ok) (ha : m.base % 16 = 0)
    (x y z r : Int) (sh : Nat) :
    (m.bytes [64*x,y,z,r] sh).isSome := by
  obtain ⟨a, b, c, e, he, hst, _⟩ := hm.axes
  have ht := ho.2.2.1
  simp [he] at ht
  have hu := fun {q} => Tmap.sixteen (m := m) (n := q)
  have h : ((m.base : Int) + (64*x*a.stride + (y*b.stride + (z*c.stride + r*e.stride)))) % 16 = 0 := by
    have hd (q : Nat) (h : q % 16 = 0) (w : Int) : w * (q : Int) % 16 = 0 := by
      have h' : (q : Int) % 16 = 0 := by omega
      rw [Int.mul_emod, h', Int.mul_zero]; rfl
    have hb := hd _ (hu ht.1.2) y
    have hc := hd _ (hu ht.2.1.2) z
    have hr := hd _ (hu ht.2.2.2) r
    rw [hst]
    omega
  have pad := hm.unpadded ho
  have pack := ho.pack_one (a := a) (by rw [he]; rfl) pad (by simp [hst])
  unfold Tmap.bytes
  have hs : ((m.base : Int) + (([64*x,y,z,r].zip m.axes).map fun p => p.1 * (p.2.stride : Int)).sum) % 16 = 0 := by
    simpa [he, List.sum_cons] using h
  have hl : [64*x,y,z,r].length = m.axes.length := by rw [he]; rfl
  have hh : m.axes.head? = some a := by rw [he]; rfl
  simp only [ho, hl, hs, pack, pad, true_or, and_true, Nat.cast_one, Int.emod_one, Int.ediv_one, List.modifyHead_cons, true_and, guard,
    ite_true, hh, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

/-- O's rows, a multiple of 8 halves, end every store's box on 16 bytes. -/
theorem Tile.endsWhole (hm : Tile m) (ok : m.Ok) (h : ∀ a ∈ m.axes.head?, a.size % 8 = 0) (x : Nat) :
    m.endsWhole ((64*x : Nat) : Int) := by
  obtain ⟨a, b, c, e, he, hs, ha, _⟩ := hm.axes
  have := h a (by simp [he])
  have pack := ok.pack_one (a := a) (by rw [he]; rfl) (hm.unpadded ok) (by simp [hs])
  simp only [Tmap.endsWhole, he, List.head?_cons, Option.any_some, pack, hs, ha, decide_eq_true_eq]
  omega

theorem Tile.footprint (hm : Tile m) {cs : List Int} {ps : List (Option Nat × Nat)}
    (h : m.bytes cs sh = some ps) (ha : sh % 128 = 0) :
    (ps.map Prod.snd).Perm ((List.range 16384).map (sh + ·)) := by
  obtain ⟨a, b, c, e, he, hs, ha', h1, hb, h2, hc, h3, hd, h4⟩ := hm.axes
  have hp := Tmap.packed_rows h ha (by simp [he, hs, ha']) (by simp [he, h1, h2, h3, h4])
  simpa [he, hb, hc, hd] using hp

theorem Tile.credit (hm : Tile m) {cs : List Int} {ps : List (Option Nat × Nat)}
    (h : m.bytes cs sh = some ps) (ha : sh % 128 = 0) : ps.length = 16384 := by
  simpa using (hm.footprint h ha).length_eq

theorem lse_bytes (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (c t : Nat)
    {u r : Nat} (hu : u < tiles ℓ) (hr : r < seqQ ℓ) :
    let n := lseAt ℓ r (head ℓ u) (batch ℓ u)
    ∃ fp, (ℓ.env d c t).bytes (.sp .global) 4 4 n = some fp ∧
      ∀ l ∈ fp, ∃ j < 4, ℓ.allocLoc 1 (n+j) = some l := by
  intro n
  obtain ⟨ha, hg, -⟩ := hc.lse _ hr _ (hc.head_lt u) _ (hc.batch_lt hu)
  have he : ℓ.allocLoc 4 n = ℓ.allocLoc 1 n := by
    unfold KLaunch.allocLoc
    simp only [show n % 4 = 0 from ha, Nat.mod_one, ite_true]
  have hb : (ℓ.allocLoc 1 n).isSome := by simpa [n] using hg 0 (by decide)
  obtain ⟨fp, h⟩ := Option.isSome_iff_exists.mp (mapM_isSome (l := List.range 4) (f := fun j => ℓ.allocLoc 1 (n+j))
    (fun j hj => hg j (List.mem_range.mp hj)))
  refine ⟨fp, ?_, fun l hl => ?_⟩
  · simp only [Env.bytes, locate_global hd, he, hb, guard, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def, h]
  · obtain ⟨j, hj, e⟩ := mapM_mem h l hl
    exact ⟨j, List.mem_range.mp hj, e⟩

end Lachesis.FA4
