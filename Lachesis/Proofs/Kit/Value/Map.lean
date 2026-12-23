import Proofs.Kit.Copy
import Proofs.Kit.Matrix.Operands

/-! # Tensor copies and MMA reads, by byte

A tile load partitions the tensor map's pairs. An in-bounds pair has the same index in the read and in the copy, even when other pairs were clipped. An out-of-bounds pair has a destination in the zero write. A descriptor's operand list uses the MMA's row, element and byte order independently of the shared layout.
-/

namespace Lachesis

open Front

theorem range_flatMap_at {α : Type} {f : Nat → List α} {m n i j : Nat}
    (hl : ∀ r, (f r).length = n) (hi : i < m) (hj : j < n) :
    ((List.range m).flatMap f)[n*i+j]? = (f i)[j]? := by
  rw [List.flatMap_def, flatten_getElem? _ hj, List.getElem?_map, List.getElem?_range hi]
  · rfl
  · rintro _ h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact hl r

/-- The byte at `(r,k,b)` in the MMA's shared operand footprint. -/
theorem Desc.offsets_byte (d : Desc) (kind : MmaKind) (tr : Bool) {m r k b : Nat}
    (hr : r < m) (hk : k < kind.k * kind.bits / 8 / kind.bytes) (hb : b < kind.bytes) :
    (d.offsets kind tr m)[kind.k * kind.bits / 8 / kind.bytes * kind.bytes * r + kind.bytes * k + b]? =
      some (d.address tr kind.bytes r k + b) := by
  have hj := Nat.mul_le_mul_left kind.bytes hk
  rw [Nat.mul_succ, Nat.mul_comm kind.bytes (kind.k * kind.bits / 8 / kind.bytes)] at hj
  rw [Desc.offsets, Nat.add_assoc, range_flatMap_at _ hr (by omega),
    range_flatMap_at _ hk hb, List.getElem?_map, List.getElem?_range hb]
  · rfl
  · intro; simp
  · intro; simp only [List.length_flatMap,List.length_map,List.length_range,
      List.map_const',List.sum_replicate_nat]

private theorem tileRec_footprints {L : Type} {ls ld lm lf ls' ld' lm' lf' : List L}
    {k k' : Nat} {v w v' w' : Val}
    (h : tileRec ls ld lm lf k v w = tileRec ls' ld' lm' lf' k' v' w') :
    ls = ls' ∧ ld = ld' ∧ lf = lf' := by
  cases lf <;> cases lf' <;> simp [tileRec] at h ⊢ <;> tauto

/-- A selected source or a zero in a tensor load, including a load whose shared destination
was redirected to a peer. Each in-bounds byte has the same index on both sides. -/
theorem load_byte {L : Type} {ps : List (Option Nat × Nat)} {src dst : Nat → Option L}
    {ls ld lf : List L}
    (hls : (ps.filterMap (·.1)).mapM src = some ls)
    (hld : (ps.filter (·.1.isSome)).mapM (fun p => dst p.2) = some ld)
    (hlf : (ps.filter (·.1.isNone)).mapM (fun p => dst p.2) = some lf) :
    ∀ {g a l}, (g,a) ∈ ps → dst a = some l →
      match g with
      | some x => ∃ i : Nat, ld[i]? = some l ∧ ∃ u, ls[i]? = some u ∧ src x = some u
      | none => l ∈ lf := by
  rintro (_|x) a l hp hl
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mpr ⟨hp,rfl⟩ :
      (none,a) ∈ ps.filter (·.1.isNone))
    exact List.mem_iff_getElem?.mpr ⟨i,by rw [← (mapM_getElem? hlf).2,hi]; exact hl⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mpr ⟨hp,rfl⟩ :
      (some x,a) ∈ ps.filter (·.1.isSome))
    have hg : (ps.filterMap (·.1))[i]? = some x := by
      have he := congrArg (·[i]?) (List.map_filterMap_some_eq_filter_map_isSome (l := ps) (f := Prod.fst))
      simp only [List.filter_map,List.getElem?_map,Function.comp_def,hi,Option.map_some] at he
      simpa using he
    refine ⟨i,by rw [← (mapM_getElem? hld).2,hi]; exact hl,?_⟩
    have hi' : i < ls.length := by rw [(mapM_getElem? hls).1]; exact (List.getElem?_eq_some_iff.mp hg).1
    refine ⟨_,List.getElem?_eq_getElem hi',?_⟩
    simpa [hg,List.getElem?_eq_getElem hi'] using (mapM_getElem? hls).2 i

/-- Read the source and destination indices of any sample from the actual record. No alignment or tensor size assumptions beyond a successful step. -/
theorem step_cpTile_byte {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R}
    {dw : Win} {dst src mb : Src R} {cs : List (Src R)}
    {c : Choice (Instr.cpBulk dw (.sp .global) dst src (.tile [cs]) (some mb) none false)}
    {ls ld lm lf : List L} {k : Nat} {v w : Val}
    (h : Instr.step env s (.cpBulk dw (.sp .global) dst src (.tile [cs]) (some mb) none false) c =
      some (tileRec ls ld lm lf k v w, s')) :
    ∃ m ps, env.tmap (s.num env src) = some m ∧
      m.bytes (cs.map fun x => toInt 32 (s.num env x)) (s.num env dst) = some ps ∧
      ∀ {g a l}, (g,a) ∈ ps → env.locate dw 1 a = some l →
        match g with
        | some x => ∃ i : Nat, ld[i]? = some l ∧ ∃ u, ls[i]? = some u ∧ env.locate (.sp .global) 1 x = some u
        | none => l ∈ lf := by
  have ht : (env.tmap (s.num env src)).isSome := by
    obtain ⟨ns, hns⟩ : ∃ n, s.val env src = some n := by
      cases hx : s.val env src with
      | none => simp [Instr.step, hx] at h
      | some n => exact ⟨n, rfl⟩
    rw [TState.num_of_val hns]
    cases hm : env.tmap ns with
    | some _ => rfl
    | none =>
      rcases c with ⟨_ | _, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩ <;>
        simp [Instr.step, Env.dests, Option.bind_eq_some_iff, tileRec, hns, hm] at h
  obtain ⟨m,ps,_,_,_,_,_,_,hm,hb,hls,hld,hlf,_,he,_⟩ := step_cpTile ht h
  obtain ⟨rfl,rfl,rfl⟩ := tileRec_footprints he
  exact ⟨m,ps,hm,hb,load_byte hls hld hlf⟩

end Lachesis
