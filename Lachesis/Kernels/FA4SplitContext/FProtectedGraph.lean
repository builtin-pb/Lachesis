import Kernels.FA4SplitContext.FSharedValue
import Kernels.FA4SplitContext.FProtectedRun
import Kernels.FA4SplitContext.FForwardHeap
import Kernels.FA4SplitContext.TileStream

/-! # From the byte hit by a write back to the source read of its copy -/
namespace Lachesis.FA4SplitContext.Numeric
open Front Flow Exec Tile
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {e : H.E} {x j : Nat}

private theorem outside_data (lo : 316 ≤ j) (hi : j < 2368 ∨ 2384 ≤ j) :
    ¬ Outside ctrls (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := by
  intro h
  refine h x j ?_ rfl
  apply Bool.eq_false_iff.mpr
  intro hb
  simp only [Tile.ctrls,Tile.control,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at hb
  omega

private theorem source_heap (H : History c S p f a) {s i : H.E} {fp v}
    (he : H.X.ev s = .unit i ⟨fp,.read .weak (.feed .src) v⟩)
    (heap : ∀ l ∈ fp, ∃ x off, l = (some 1,.heap x off)) :
    ∀ l, H.X.In s l → Data l := by
  intro l hl
  rw [In,fp_unit he] at hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
  obtain ⟨m,o,rfl⟩ := heap _ hy
  have key := H.heap_names (i:=1) (ls:=[.heap m o]) (by rw [H.launches]; simp)
    (by intro l hl; cases List.mem_singleton.mp hl; exact ⟨_,_,rfl⟩)
  simp only [List.map_singleton,List.cons.injEq] at key
  rw [key.1]
  exact .heap _ _

theorem shared_link (F : Frame H) (wr : H.X.Writes e)
    (lo : 316 ≤ j) (hi : j < 2368 ∨ 2384 ≤ j) (ni : ¬H.X.IsInit e)
    (hl : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j)) : Link H e := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  have bad := outside_data (x:=x) lo hi
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner he hl)).symm
    obtain ⟨i,h,rfl,own⟩ := H.own he
    obtain ⟨r,hr,he'⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he'
    obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Writes,acc?,he] at wr ⊢
    rw [In,fp_own he] at hl
    have raw := lone.mem.mp hl
    simp only [Writes,acc?,he,Option.any_some,Warp.writes_mapR] at wr
    rcases (protect_run F ht he hr).own st (List.mem_of_getElem? hs) b
        (List.mem_of_getElem? hj) wr with out|⟨sem,v,op⟩
    · exact (bad (out _ raw)).elim
    obtain ⟨fp,op'⟩ := b
    cases op
    intro obj
    rw [wv,acc?,he] at obj
    cases obj
  | unit i b =>
    obtain ⟨name,inj,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn he
    simp only [Access.mk.injEq] at hb
    rw [In,fp_unit he,hb.1] at hl
    have raw := lone.mem.mp hl
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
    have mem := List.mem_of_getElem? hj
    have at_ := List.mem_of_getElem? hs
    have ht : u.1.val = 1 := by
      obtain ⟨q,rfl⟩ := H.raw_record hr
      obtain ⟨y,_,rfl⟩ := Launches.mem_unit
        (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
      exact Option.some.inj (Prod.mk.inj eq).1
    obtain ⟨w,n',_,z,_,_,issue⟩ := H.issuer he
    obtain ⟨n'',m,eq,em,_⟩ := Prog.own_name hn issue
    have idx := (Prod.mk.inj eq).2
    subst n''
    cases em.symm.trans hi'
    have written := wr
    simp only [Writes,acc?,he,Option.any_some] at wr
    rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at wr
    rcases (protect_run F ht issue hr).unit st at_ y mem wr with out|⟨sem,v,op⟩|⟨j,fp,v,op,read,heap⟩
    · exact (bad (out _ raw)).elim
    · have eq := hb.2
      rw [op] at eq
      obtain ⟨ls,op'⟩ := b
      cases op' <;> simp [Op.mapR] at eq
      intro obj
      rw [wv,acc?,he] at obj
      cases obj
    have eq := hb.2
    rw [op] at eq
    obtain ⟨ls,op'⟩ := b
    cases op' <;> simp [Op.mapR] at eq
    rename_i src
    obtain ⟨i',⟨fp',op'⟩,ev,hn',hb'⟩ := Prog.unit_ev hn eq hr
      (b0:=⟨fp,.read .weak (.feed .src) v⟩) (by rw [hs]; exact read)
    cases inj (hn'.trans hi'.symm)
    cases op' <;> simp [Op.mapR] at hb'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hb'
    intro obj
    rw [wv,acc?,he] at obj
    refine ⟨src,.inr (.single (.inr (.inl ⟨?_,?_,written⟩))),?_,obj,source_heap H ev heap⟩
    · exact ⟨_,by rw [issueOf,ev],by rw [issueOf,he]⟩
    · simp [Writes,acc?,ev,Op.writes]
    rw [Exec.Reads,acc?,ev]
    rfl

theorem links (F : Frame H) : Links H := by
  intro w l wr ni hit data
  cases data with
  | shared _ _ lo hi => exact shared_link F wr lo hi ni hit
  | heap m j =>
    obtain ⟨u,who,_⟩ := H.by_thread ni
    have sp : H.X.space (none,.heap m j) = .global := by rw [H.graph.space]; rfl
    have lt := u.1.isLt
    have len : S.launches.length = 3 := by rw [H.launches]; rfl
    rcases show u.1.val = 0 ∨ u.1.val = 1 ∨ u.1.val = 2 by omega with ht|ht|ht
    · intro obj
      rw [prepare F ht who wr hit sp] at obj
      contradiction
    · exact heap_link F ht who wr hit
    intro obj
    rw [combine ht who wr hit sp] at obj
    contradiction

theorem numeric (F : Frame H) (cells : Cells H) : Numeric H :=
  words (shared_source F (links F)) cells

end Lachesis.FA4SplitContext.Numeric
#print axioms Lachesis.FA4SplitContext.Numeric.links
