import Kernels.GatedDelta.TruthLeader
import Kernels.GatedDelta.HostTile
import Kernels.GatedDelta.HostParts

/-! # What a tile's copy to global memory writes

It writes where the map that it read says; with a map of the output no longer than its rows this lies in the output. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

theorem box_in (k : KLaunch) {n : Nat} (h1 : 1 ≤ n) {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : (view k 3 n).bytes cs sh = some ps) :
    ∀ p ∈ ps, ∀ g, p.1 = some g → Arr.out.addr k ≤ g ∧ g < Arr.out.addr k + n * 8192 := by
  have ax : (view k 3 n).axes = [⟨128, 2, 64, 1⟩, ⟨n, 8192, 64, 1⟩, ⟨2, 256, 1, 1⟩, ⟨16, 512, 1, 1⟩] := rfl
  have bs : (view k 3 n).base = Arr.out.addr k := view_base k 3 n
  unfold Tmap.bytes at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, exists_const] at h
  obtain ⟨a0, h0, -, ⟨-, hlen, -⟩, rfl⟩ := h
  rw [ax] at h0 hlen; cases h0
  intro p hp g hg
  obtain ⟨⟨q, i⟩, -, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  have hb := List.mem_range.1 hb
  simp only at hg hb
  split at hg
  · rename_i hall
    simp only [Option.map_some, Option.some.injEq] at hg
    rw [ax] at hall hg
    generalize cs.modifyHead (· / ((view k 3 n).pack : Int)) = ds at hall hg hlen
    match ds, hlen with
    | [c0, c1, c2, c3], _ =>
      rw [← hg, bs]
      rcases q with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, q⟩⟩⟩⟩ <;>
        simp only [List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hall ⊢ <;> omega
  · simp at hg

/-- **A write of a tile's store**: its unit has read a map, and the byte is one that the map gives. -/
theorem store_unit (s : Setup k d) (t : Thread k) {st z : State} {dst src : Src Nat} {cs : List (Src Nat)} {u : Told} {p : Pick} {r : Rec} {D : Nat}
    (h : Instr.step (env k d t) st u p (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false) = some (r, z))
    (hD : st.val (env k d t) dst = some D) (hm : (env k d t).tmap D = none) {us : List (Access Loc Nat .unit)} (hu : us ∈ r.unit)
    {b : Access Loc Nat .unit} (hb : b ∈ us) (hw : b.op.writes) {l : Loc} (hl : l ∈ b.fp) :
    ∃ v m xs sh ps g, us[0]? = some ⟨gl k D 128, .read .weak (.feed (.map D)) (.num v)⟩ ∧ k.mapOf v = some m ∧ m.bytes xs sh = some ps ∧ (∃ q ∈ ps, q.1 = some g) ∧ k.allocLoc 1 g = some l ∧ r.unit = [us] ∧ r.own = [[.issue .bulkGroup]] := by
  have whole : r.unit = [us] ∧ r.own = [[.issue .bulkGroup]] := by
    obtain ⟨_, _, _, cm', lm, -, -, hb', hcm, -, -, len, -, h⟩ := bulk_units h
    cases hb'; cases hcm
    have one : ((env k d t).dests (.sp .global) none).length = 1 := rfl
    rw [one] at len
    obtain ⟨us', e⟩ := List.length_eq_one_iff.1 len
    rw [e, List.mem_singleton] at hu; subst hu
    refine ⟨e, ?_⟩
    rcases h with ⟨l', rfl, h⟩ | ⟨_, _, -, -, -, h⟩
    · have : us ∈ r.unit := by rw [e]; simp
      rw [h] at this
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 this
      simp at hb; subst hb; cases hw
    · rw [h, e]; rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
  obtain ⟨D', a, _, cm', lm, hd, ha, hb', hcm, hlm, hln, h⟩ := bulk_unit h hi
  cases hb'; cases hcm
  rw [hD] at hd; cases hd
  simp only [reduceCtorEq, Win.sp.injEq, ite_false] at hlm hln h
  cases lm with
  | none => exact (hln rfl (by simp) hm).elim
  | some lm =>
  have hlm := bytes_global s t (hlm lm rfl).1
  subst hlm
  rcases h with ⟨_, e, rfl⟩ | ⟨w, ad, lb, ps, ls, ld, lf, hds, hps, -, hld, hlf, hlb, -, rfl⟩
  · cases e; simp at hb; subst hb; cases hw
  have hlb : lb = none := by cases lb <;> simp at hlb ⊢
  subst hlb
  simp only [Option.isSome_some, ite_true, Env.copies_tile, reduceCtorEq, Win.sp.injEq, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hps
  obtain ⟨xs, -, m, hm, _, -, _, -, qs, hqs, rfl⟩ := hps
  have hda : w = .sp .global ∧ ad = some := by
    simp only [Env.dests] at hds
    rcases i with _ | i <;> simp at hds
    exact ⟨hds.1.symm, hds.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hda
  cases hv : u.unit 0 0 with
  | num v =>
    rw [hv] at hm
    simp only [List.partition_eq_filter_filter, storePairs_some, not_comp_isSome, storePairs_none, List.mapM_nil, Option.pure_def, Option.some.injEq] at hld hlf
    subst hlf
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.length_singleton, Option.map_none, Option.toList_none, List.append_nil, List.isEmpty_nil, ite_true, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    refine ⟨v, m, xs, a, qs, ?_⟩
    rcases hb with rfl | rfl | rfl
    · cases hw
    · cases hw
    obtain ⟨q, hq, hg⟩ := mapM_mem hld l hl
    obtain ⟨q', hq', hg'⟩ := List.mem_filterMap.1 hq
    obtain ⟨g, h1, rfl⟩ := Option.map_eq_some_iff.1 hg'
    refine ⟨g, by simp [hv], hm, hqs, ⟨q', hq', h1⟩, ?_⟩
    simp only [Option.bind_some, s.global] at hg
    exact ⟨hg, by rw [hv] at whole; exact whole⟩
  | _ => rw [hv] at hm; simp at hm

/-- With a map of the output it stays in the output. -/
theorem store_out {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ T k) {xs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : (view k 3 n).bytes xs sh = some ps) {g : Nat} (hg : ∃ q ∈ ps, q.1 = some g) :
    ∃ y < Arr.out.size k, Arr.out.addr k + y = g := by
  obtain ⟨q, hq, e⟩ := hg
  have := box_in k h1 h q hq g e
  exact ⟨g - Arr.out.addr k, by simp only [Arr.size]; omega, by omega⟩

end Lachesis.GatedDelta
