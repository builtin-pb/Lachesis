import Kernels.FA4Backward.Pre.SafeAux
import Kernels.FA4Backward.Post.Owner
import Kernels.FA4Backward.Post.Unique

/-! # All accesses in either converter

A register spill is classified by its scatter offset. For a reload
retain the gather ordinal, even on a tail CTA where some output
branches skip their final stores. -/

namespace Lachesis.Backward.Post
open Front Setup Script Exec
open AllReduce (readVec writeVec)

set_option maxRecDepth 8192
set_option maxHeartbeats 1150000

variable {S : Launches} {D : Setup S} {H : History S} {x : Grad}
    {t : S.Thread} {e : H.E} {l : Place} {p i j k : Nat}

open private record no_units from Kernels.FA4Backward.Post.Joined in
theorem Active.isThread (h : Active D x t) (ok : H.Sound) (who : H.X.thOf e = some t) :
    H.X.IsThread e := by
  cases he : H.X.ev e with
  | init => simp [thOf,he] at who
  | own => exact ⟨_,_,_,_,he⟩
  | unit b z =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,j,q,_,_,hr,hj,issuer,_⟩ := Prog.unit_name hn he
    have valid := hn b
    rw [issuer,Prog.evAt] at valid
    obtain ⟨y,atY,_⟩ := Option.map_eq_some_iff.mp valid
    have hi := Prog.ev_own hn issuer atY
    simp only [thOf,he,hi] at who
    obtain rfl : u = t := Option.some.inj who
    have U := control D x ok
    unfold Post.plan at U
    have empty := no_units (record U h.launch hr ⟨_,_,_,hi⟩)
    simp [empty] at hj

inductive SharedEvent (H : History S) (e : H.E) (x : Grad) (t : S.Thread) (l : Place) : Prop where
  | spill (i j k z : Nat) (hj : j < 16) (hk : k < 4)
      (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨sharedWord t (scatter x t j) k,.write .weak z⟩))
      (hit : l ∈ sharedWord t (scatter x t j) k)
  | load (i j k : Nat) (v : Val) (hj : j < 16) (hk : k < 4)
      (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨sharedWord t (gather t j) k,.read .weak .ret v⟩))
      (hit : l ∈ sharedWord t (gather t j) k)

theorem shared_fp {op : Op Empty .thread}
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨sharedWord t p k,op⟩)) :
    H.X.fp e = sharedWord t p k := by
  rw [fp_own he]
  simp only [Ev.fp,sharedWord,List.map_map]
  rfl

theorem SharedEvent.space (event : SharedEvent H e x t l) : H.X.space l = .shared := by
  cases event with
  | spill _ _ _ _ _ _ _ hit | load _ _ _ _ _ _ _ hit =>
    obtain ⟨_,_,rfl⟩ := shared_mem.mp hit
    rw [H.graph.space]
    change ((some t.1.val).bind (S.launches[·]?)).elim Space.global
      (·.d.V.spaceOf _) = .shared
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]; rfl

theorem Active.events (h : Active D x t) (ok : H.Sound) (who : H.X.thOf e = some t)
    (hi : H.X.In e l) :
    Auxiliary H e l ∨ SharedEvent H e x t l ∨
    HeapEvent D H e t (fun b => b = .accum x) (fun b => b = .result x) := by
  obtain ⟨i,k,j,y,he,atJ⟩ := H.thread_event who (h.isThread ok who)
  have entry := atJ
  obtain ⟨q,hr,hk⟩ := Option.bind_eq_some_iff.mp entry
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
  have mem := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  obtain ⟨_,seen⟩ := (control D x ok).logged D (simulate h) h.launch
  rcases seen hr ⟨_,_,_,he⟩ with quiet|⟨a,m,form,_⟩
  · exact .inl (Auxiliary.quiet D quiet he mem hi)
  change Shape D x t a m q at form
  cases a <;> simp only [Shape] at form
  case start | exit | fence =>
    subst q
    simp [Entry.start,exitRecord,fence] at mem
    subst y
    simp [In,fp_own he,Ev.fp] at hi
  case sync =>
    unfold meeting at form
    split at form
    · obtain ⟨_,rfl⟩ := form
      exact .inl (Auxiliary.shuffle he mem hi)
    obtain ⟨_,_,rfl⟩ := form
    exact .inl (Auxiliary.barrier he mem hi)
  case load =>
    obtain ⟨hj,_,rfl⟩ := form
    obtain ⟨rfl,part,rfl⟩ := (h.source_access hj).load (w:=8) (n:=2) hr atJ
    exact .inr (.inr ⟨_,_,_,i,part,.inl ⟨rfl,_,he⟩⟩)
  case store =>
    obtain ⟨_,live,_,rfl⟩ := form
    obtain ⟨rfl,part,_,rfl⟩ := (h.dest_access live).store (w:=4) (n:=4) hr atJ
    exact .inr (.inr ⟨_,_,_,i,part,.inr ⟨rfl,_,he⟩⟩)
  case spill =>
    obtain ⟨hv,_,rfl⟩ := form
    cases k with
    | succ k => cases hs
    | zero =>
      have hj : j < 4 := by
        have small := (List.getElem?_eq_some_iff.mp hy).1
        obtain rfl := Option.some.inj hs
        exact small
      obtain rfl := Option.some.inj (atJ.symm.trans (spill_at hr hj))
      rw [In,shared_fp he] at hi
      exact .inr (.inl (.spill _ _ _ _ hv hj he hi))
  case reload =>
    obtain ⟨hv,_,rfl⟩ := form
    cases k with
    | succ k => cases hs
    | zero =>
      have hj : j < 4 := by
        have small := (List.getElem?_eq_some_iff.mp hy).1
        obtain rfl := Option.some.inj hs
        exact small
      obtain rfl := Option.some.inj (atJ.symm.trans (reload_at hr hj))
      rw [In,shared_fp he] at hi
      exact .inr (.inl (.load _ _ _ _ hv hj he hi))

theorem global_event (D : Setup S) (x : Grad) (ok : H.Sound)
    (k : (H.X.ctaOf e).1 = launchId x) (ni : ¬H.X.IsInit e)
    (hi : H.X.In e l) (sp : H.X.space l = .global) :
    ∃ t : S.Thread, Active D x t ∧
      HeapEvent D H e t (fun b => b = .accum x) (fun b => b = .result x) := by
  obtain ⟨t,who,launch⟩ := H.issuer ni
  have h : Active D x t := ⟨launch.symm.trans k⟩
  refine ⟨t,h,?_⟩
  rcases h.events ok who hi with aux|shared|heap
  · exact (aux.not_global sp).elim
  · cases shared.space.symm.trans sp
  exact heap

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.global_event
