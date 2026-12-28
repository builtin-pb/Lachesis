import Kernels.FA4Backward.Contract
import Proofs.Exist.Launches
import Proofs.Kit.Launches
import Proofs.Kit.Value.Observe

/-! # Physical bytes shared by the five launches

Use the allocation offsets of the first launch throughout. A buffer may
occupy only part of an allocation. Freshness distinguishes every byte in
scratch or an output, even when two inputs overlap. At a K or V accumulator
the initial value comes from a real initialization event for each byte.
-/

namespace Lachesis.Backward.Invocation
open Front Exec

variable {S : Launches} {ds : List KDecoded} {c : Call} {a m q k v : Launched}
    (inv : Invocation c a m q k v) (hs : S.launches = [a,m,q,k,v]) (ha : S.Admits ds)
    {x y : Buffer} {o p n u : Nat} {ls rs : List Loc} {l : Loc}

local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host

include inv

/-- The first access must be to a fresh buffer. The second may be to any
buffer at all. Admission is unnecessary once the two lookups succeed. -/
theorem fresh_byte (hx : x.input = false) (ho : o < c.bytes x) (hp : p < c.bytes y)
    (left : a.ℓ.allocLoc 1 (c.base x + o) = some l)
    (right : a.ℓ.allocLoc 1 (c.base y + p) = some l) :
    x = y ∧ o = p := by
  have eq := allocLoc_inj left right
  by_cases same : x = y
  · subst y; exact ⟨rfl,Nat.add_left_cancel eq⟩
  have := inv.memory.fresh x y hx same
  unfold Apart at this
  omega

theorem fresh_overlap (hx : x.input = false) (ho : o+n ≤ c.bytes x) (hp : p+u ≤ c.bytes y)
    (left : bytesAt a.ℓ (c.base x + o) n = some ls)
    (right : bytesAt a.ℓ (c.base y + p) u = some rs)
    (hl : l ∈ ls) (hr : l ∈ rs) : x = y ∧ o < p+u ∧ p < o+n := by
  obtain ⟨i,hi,h⟩ := mapM_mem left l hl
  obtain ⟨j,hj,h'⟩ := mapM_mem right l hr
  rw [List.mem_range] at hi hj
  rw [Nat.add_assoc] at h h'
  obtain ⟨eq,off⟩ := inv.fresh_byte hx (by omega) (by omega) h h'
  exact ⟨eq,by omega,by omega⟩

/-- Sharing even one byte forces the same element, for any common width. -/
theorem fresh_cell (hx : x.input = false)
    (ho : n*o+n ≤ c.bytes x) (hp : n*p+n ≤ c.bytes y)
    (left : bytesAt a.ℓ (c.base x + n*o) n = some ls)
    (right : bytesAt a.ℓ (c.base y + n*p) n = some rs)
    (hl : l ∈ ls) (hr : l ∈ rs) : x = y ∧ o = p := by
  obtain ⟨eq,h₁,h₂⟩ := inv.fresh_overlap hx ho hp left right hl hr
  rw [← Nat.mul_succ] at h₁ h₂
  exact ⟨eq,le_antisymm
    (Nat.le_of_not_gt fun h => h₁.not_ge (Nat.mul_le_mul_left _ h))
    (Nat.le_of_not_gt fun h => h₂.not_ge (Nat.mul_le_mul_left _ h))⟩

include hs

private theorem common_at (κ : Fin S.launches.length) :
    S.launches[κ].memory = id ∧ S.launches[κ].multi = [] ∧
      S.launches[κ].ℓ.allocs = a.ℓ.allocs :=
  (inv.common _ (by rw [← hs]; exact List.getElem_mem κ.isLt)).2.2.2

/-- Both a thread access and an asynchronous unit see this footprint
after the model applies its byte map (`fp_own`, `fp_unit`). -/
theorem mapped_bytes {b : Nat} (bytes : bytesAt a.ℓ b n = some ls)
    (κ : Fin S.launches.length) :
    (ls.map (some κ.val, ·)).map (I).byte = ls.map (none, ·) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  obtain ⟨i,j,rfl⟩ := bytesAt.heap bytes hl
  have same : (S.launches[κ.val]'κ.isLt).memory = id := (inv.common_at hs κ).1
  dsimp only [Function.comp_apply]
  rw [Launches.byte_heap (List.getElem?_eq_getElem κ.isLt),same]
  rfl

/-- The proxy's address is also the same across launches. It is the base
of the allocation containing the first byte, possibly below the buffer. -/
theorem common_address {b : Nat} (bytes : bytesAt a.ℓ b n = some ls) (hl : l ∈ ls) :
    ∃ addr, ∀ (κ : Fin S.launches.length) tail,
      S.host.address ((some κ.val,l) :: tail) = some addr := by
  obtain ⟨_,_,loc⟩ := mapM_mem bytes l hl
  obtain ⟨i,A,hi,_,_,rfl⟩ := allocLoc_byte loc
  refine ⟨A.base,fun κ tail => ?_⟩
  obtain ⟨_,plain,allocs⟩ := inv.common_at hs κ
  have same : (S.launches[κ.val]'κ.isLt).ℓ.allocs = a.ℓ.allocs := allocs
  rw [Launches.address_heap (List.getElem?_eq_getElem κ.isLt) plain,same,hi]
  rfl

include ha

omit inv in
private theorem first_admits : a.ℓ.Admits a.d :=
  (ha.2.1 a (by rw [hs]; simp)).2.1

private theorem same_init {i : Nat} {A : Alloc} (h : a.ℓ.allocs[i]? = some A) :
    A.init = S.init i := by
  have h' := (ha.2.1 a (by rw [hs]; simp)).2.2.2.1 i A h
  rw [(inv.common a (by simp)).2.2.2.1] at h'
  exact h'

omit inv hs in
private theorem no_global (κ : Fin S.launches.length) (c t al b : Nat) :
    (S.launches[κ].d.vars S.launches[κ].ℓ.dyn).locate c t .global al b = none := by
  rw [KDecoded.vars_locate _ _ (by decide)]
  cases h : S.launches[κ].d.V.locate c t .global al b with
  | none => rfl
  | some l =>
    unfold Vars.locate at h
    obtain ⟨z,hz,_⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨hm,hz⟩ := List.mem_filter.mp hz
    exact ((ha.2.1 _ (List.getElem_mem κ.isLt)).2.2.1 z hm (by simpa using hz)).elim

theorem locate (t : S.Thread) {w : Win} (hw : w = .sp .global ∨ w = .generic)
    {b al : Nat} (align : b % al = 0) (loc : a.ℓ.allocLoc 1 b = some l) :
    (S.prog.env t).locate w al b = some (some t.1.val,l) := by
  have ren : (S.prog.env t).locate w al b =
      (S.launches[t.1].ℓ.locate S.launches[t.1].d t.2.1 t.2.2 w al b).map
        (fun l => (some t.1.val,l)) := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have same := (inv.common_at hs t.1).2.2
  have named : S.launches[t.1].ℓ.allocLoc al b = some l := by
    simpa only [KLaunch.allocLoc,same,align,Nat.mod_one,↓reduceIte] using loc
  have hn := no_global ha t.1 t.2.1 t.2.2 al b
  rw [ren]
  rcases hw with rfl|rfl
  · simp only [KLaunch.locate,Vars.locateIn,hn,named]; rfl
  · obtain ⟨_,A,hA,lo,hi,_⟩ := allocLoc_byte loc
    rw [← same] at hA
    have adm := (ha.2.1 _ (List.getElem_mem t.1.isLt)).2.1
    have out (s : Space) (base size : Nat)
        (h : genericWindow (PTX.vol S.launches[t.1].ℓ.cluster) s = some (base,size)) :
        ¬(base ≤ b ∧ b-base < size) := by
      have := adm.windows A (List.mem_of_getElem? hA) s base size h
      omega
    have sh := out .shared sharedGeneric (PTX.vol S.launches[t.1].ℓ.cluster * PTX.ctaSharedWindow) rfl
    have lo := out .local localGeneric slotSpace rfl
    simp only [KLaunch.locate,Vars.locateIn_generic,KLaunch.clusters,sh,lo,↓reduceIte,hn,named]
    rfl

/-- A scalar, vector or bulk transfer may have a different alignment from
its byte count. Every launch sees the very bytes used in the final result. -/
theorem buffer_bytes (hn : 0 < n) (bound : o+n ≤ c.bytes x) :
    c.base x + o + n ≤ 2^64 ∧
    ∃ ls, bytesAt a.ℓ (c.base x + o) n = some ls ∧
      ∀ (t : S.Thread) (w : Win), w = .sp .global ∨ w = .generic →
        ∀ al, (c.base x + o) % al = 0 →
          (S.prog.env t).bytes w al n (c.base x + o) = some (ls.map (some t.1.val, ·)) := by
  obtain ⟨A,hA,lo,hi⟩ := (inv.memory.allocated x).2.2
  obtain ⟨i,hiA⟩ := List.mem_iff_getElem?.mp hA
  have adm := first_admits hs ha
  have limit := adm.below A hA
  let f (j : Nat) := Loc.heap i (c.base x + o + j - A.base)
  have at_ (j : Nat) (hj : j < n) : a.ℓ.allocLoc 1 (c.base x + o + j) = some (f j) :=
    allocLoc_eq _ hiA (by omega) (by omega) (Nat.mod_one _) Nat.one_pos
      (fun k B hB => adm.apart k i B A hB hiA)
  refine ⟨by omega, (List.range n).map f, mapM_some (fun j hj => at_ j (List.mem_range.mp hj)), ?_⟩
  intro t w hw al hal
  have first : a.ℓ.allocLoc 1 (c.base x + o) = some (f 0) := at_ 0 hn
  simp only [Env.bytes,inv.locate hs ha t hw hal first,Option.isSome_some,guard,
    ↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some,List.map_map]
  apply mapM_some
  intro j hj
  exact inv.locate hs ha t hw (Nat.mod_one _) (at_ j (List.mem_range.mp hj))

theorem input_written (hx : x.input = true) (ho : o+n ≤ c.bytes x)
    (bytes : bytesAt a.ℓ (c.base x + o) n = some ls) (hl : l ∈ ls) :
    S.prog.init (none,l) ≠ .leftover := by
  obtain ⟨j,hj,loc⟩ := mapM_mem bytes l hl
  rw [List.mem_range] at hj
  have ready := (inv.memory.ready x hx).init (first_admits hs ha) (by constructor <;> omega) loc
  obtain ⟨i,A,hA,_,_,rfl⟩ := allocLoc_byte loc
  simpa only [Launches.prog,KLaunch.init,Loc.init,hA,Option.bind_some,inv.same_init hs ha hA] using ready

theorem zero_byte {d : Grad} (hd : d ≠ .q) (ho : o < c.bytes (.accum d))
    (loc : a.ℓ.allocLoc 1 (c.base (.accum d) + o) = some l) :
    S.prog.init (none,l) = .num 0 := by
  obtain ⟨A,hA,lo,hi,h⟩ := inv.memory.zero d (by cases d <;> simp_all) o ho
  obtain ⟨i,hiA⟩ := List.mem_iff_getElem?.mp hA
  have z := h 0 Nat.one_pos
  rw [inv.same_init hs ha hiA, Nat.add_zero, Nat.zero_div, Nat.zero_mod] at z
  obtain ⟨r,hr,eq⟩ := Option.map_eq_some_iff.mp z
  have adm := first_admits hs ha
  have h' := allocLoc_eq _ hiA lo hi (Nat.mod_one _) Nat.one_pos
    (fun j B hj => adm.apart j i B A hj hiA)
  rw [Option.some.inj (loc.symm.trans h')]
  simp only [Launches.prog,hr,eq]

/-- These are the per-byte witnesses in the K/V branch of `Collect.collect`.
They include all padding and do not assume an earlier device store. -/
theorem zero_events {d : Grad} (hd : d ≠ .q) (ho : o+n ≤ c.bytes (.accum d))
    (bytes : bytesAt a.ℓ (c.base (.accum d) + o) n = some ls)
    {runs} {E : Type} {X : Exec (I) E} (ex : S.prog.Executes runs X) :
    ∀ l ∈ ls, ∃ z, X.ev z = .init (none,l) (.num 0) := by
  intro l hl
  obtain ⟨j,hj,loc⟩ := mapM_mem bytes l hl
  rw [List.mem_range] at hj
  rw [Nat.add_assoc] at loc
  have val := inv.zero_byte hs ha hd (by omega) loc
  obtain ⟨name,_,cov,agree,_⟩ := ex
  obtain ⟨z,hz⟩ := cov (.init (none,l)) (by simp [Prog.evAt])
  have eq := agree z
  rw [hz] at eq
  refine ⟨z,?_⟩
  cases he : X.ev z <;> simp [he,Prog.evAt,Event.mapE,val] at eq ⊢
  exact ⟨eq.1.symm,eq.2.symm⟩

end Lachesis.Backward.Invocation

#print axioms Lachesis.Backward.Invocation.buffer_bytes
#print axioms Lachesis.Backward.Invocation.fresh_cell
#print axioms Lachesis.Backward.Invocation.zero_events
