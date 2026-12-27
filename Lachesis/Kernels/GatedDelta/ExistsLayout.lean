import Proofs.Exist.Cluster.Arrays
import Proofs.Kit.Realizable.SingleWrites

/-! # The footprint of a transfer after reading its map

A memory descriptor gives the same destination addresses as that descriptor in
a launch parameter. Reuse the placement proof at the descriptor actually read.
A failed transfer leaves only a read of the descriptor itself. -/

namespace Lachesis.Exist.Cluster

open Front Realizable Realizable.Single

variable {k : KLaunch} {d : KDecoded} {c t : Nat}

private theorem copyDistinct {s : TState Reg} {dw sw : Win} {dst src : Nat}
    {sz : Span Reg} {m : Option Tmap} {ps : List (Option Nat × Nat)}
    (width : ∀ p, m = some p → ∀ ax, p.axes.head? = some ax → ax.stride ≤ 16)
    (copy : (k.env d c t).copies s dw sw dst src m sz = some ps) :
    (ps.map Prod.snd).Nodup := by
  let q := {k with maps := m.toList.map (0, ·)}
  have at0 : (q.env d c t).tmap 0 = m := by
    change (m.toList.map (0, ·)).lookup 0 = m
    cases m <;> rfl
  have val : s.val (q.env d c t) = s.val (k.env d c t) := by
    funext x
    cases x <;> rfl
  apply Layout.copies (ℓ := q) (d := d) (c := c) (t := t) (s := s) (dw := dw) (sw := sw)
      (dst := dst) (src := src) (a := 0) (sz := sz)
  · intro p hp
    obtain ⟨m',h,rfl⟩ := List.mem_map.mp hp
    exact width m' (Option.mem_toList.mp h)
  · rw [at0]
    cases sz <;> unfold Env.copies at copy ⊢ <;> simp only [val] <;> exact copy

private theorem dest (geo : Frame k d) (valid : c < k.nctas) {w : Win}
    {ps xs : List (Option Nat × Nat)} {ls : List Loc}
    (nd : (ps.map Prod.snd).Nodup) (sub : xs.Sublist ps)
    (h : (xs.mapM fun p => (k.env d c t).locate w 1 p.2) = some ls) :
    DataFp ls ∧ ls.Nodup := by
  obtain ⟨uniq,_,bytes⟩ := mapped h (nd.sublist (sub.map Prod.snd))
    (fun _ _ _ _ _ ha hb => geo.injective valid ha hb) (fun _ _ _ hx => Layout.locate hx)
  exact ⟨⟨w,bytes⟩,uniq⟩

set_option maxHeartbeats 750000 in
theorem mapWork (geo : Frame k d) (valid : c < k.nctas)
    {s z : TState Reg} {r : StepOut Loc} {dw sw dst src sz mb g told pick a}
    (h : Instr.step (k.env d c t) s told pick (.cpBulk dw sw dst src sz mb none g) = some (r,z))
    (box : ∀ k, sz ≠ .bytes k)
    (addr : s.val (k.env d c t) (if sw = .sp .global then src else dst) = some a)
    (mem : (k.env d c t).tmap a = none)
    (width : ∀ bits, told.unit 0 0 = .num bits → ∀ p, k.mapOf bits = some p →
      ∀ ax, p.axes.head? = some ax → ax.stride ≤ 16) :
    ∀ u ∈ r.unit, Work u := by
  intro u hu
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨b,c',_,cm,l,hb,hc,_,hcm,bytes,absent,step⟩ := Front.bulk_unit h hi
  have ea : (if sw = .sp .global then c' else b) = a := by
    split at addr <;> simp_all only [↓reduceIte,Option.some.injEq]
  rw [ea] at bytes absent step
  obtain ⟨ls,rfl⟩ := Option.ne_none_iff_exists'.mp (show l ≠ none from fun hl => absent hl box mem)
  have map := (geo.bytes valid (bytes ls rfl).1).2.2
  cases hcm
  rcases step with ⟨_,_,rfl⟩ | ⟨w,ad,lb,ps,rs,ld,lf,hd,hp,hs,hw,hf,_,bar,rfl⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨⟨_,map⟩,fun h => by cases h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hd))
  have nd := copyDistinct (copy := hp) (by
    simp only [Option.isSome_some,↓reduceIte]
    cases e : told.unit 0 0 with
    | num n => exact width n e
    | _ => intro _ hm; cases hm)
  obtain ⟨dst,ud⟩ := dest geo valid nd subcopy.1 (by simpa only [Option.bind_some] using hw)
  obtain ⟨fill,uf⟩ := dest geo valid nd subcopy.2 (by simpa only [Option.bind_some] using hf)
  intro x hx
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with ((rfl | rfl | rfl) | hs') | hf'
  · exact ⟨⟨_,map⟩,fun h => by cases h⟩
  · refine ⟨⟨sw, fun l hl => ?_⟩, fun h => by cases h⟩
    obtain ⟨_,_,hh⟩ := mapM_mem hs _ hl
    exact Layout.locate hh
  · exact ⟨dst,fun _ => ud⟩
  · obtain ⟨m,rfl,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hs')
    obtain ⟨_,_,-,hm,-⟩ := bar _ rfl
    obtain ⟨unique,_,data⟩ := geo.bytes valid hm
    exact ⟨⟨_,data⟩,fun _ => unique⟩
  · split at hf'
    · contradiction
    obtain rfl := List.mem_singleton.mp hf'
    exact ⟨fill,fun _ => uf⟩

end Lachesis.Exist.Cluster
