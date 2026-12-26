import Kernels.TopkMask.RangeOverlap
import Kernels.TopkMask.CommonWord
import Kernels.TopkMask.RangeSafe
import Kernels.TopkMask.RangeState

/-! # Recovering the exact PTX word of a global state event

The shared allocation is partitioned into 3104-byte records. Reading
the first byte of a mapped access recovers the exact launch-local
location, including the offset within the record. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread}
    {e : H.E} {p o g b n : Nat}

theorem state_address {state k : Nat} {op : Op Empty .thread} (hc : Call state t.1.val S.launches[t.1])
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t o,op⟩)) :
    H.X.address e = some state := by
  rw [address_own he]
  exact global_address hc.slots.1 (3104*(t.2.1.val/3)+o) _

theorem state_basic {k : Nat} {op : Op Empty .thread}
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t o,op⟩)) :
    H.X.tcgen05 e = false ∧ H.X.proxy e = .generic := by
  have first : H.X.In e (none,.heap 0 (3104*(t.2.1.val/3)+o+0)) := by
    rw [In,state_fp he]; exact List.mem_cons_self
  exact data_basic he first (by rw [H.heap_global]; decide)

private theorem state_align (ht : H.X.thOf e = some t) (hm : H.X.IsMemOp e)
    (hl : H.X.In e (none,.heap 0 b)) :
    ∃ p, p%4 = 0 ∧ p/3104 = t.2.1.val/3 ∧ b/4 = p/4 ∧
      H.X.fp e = (List.range 4).map fun i => (none,.heap 0 (p+i)) := by
  have hi : ¬H.X.IsInit e := by
    rintro ⟨_,_,he⟩
    simp [thOf,he] at ht
  obtain ⟨u,p,al,_,group,h,fp⟩ := H.state_access hm hi hl
  obtain rfl := Option.some.inj (h.symm.trans ht)
  refine ⟨p,al,group,?_,fp⟩
  rw [In,fp] at hl
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hi
  have := (Loc.heap.inj (Prod.mk.inj eq).2).2
  omega

theorem state_event (ht : H.X.thOf e = some t) (hm : H.X.IsMemOp e)
    (fp : H.X.fp e = (List.range 4).map fun i => (none,.heap 0 (p+i))) :
    p/3104 = t.2.1.val/3 ∧ p%4 = 0 ∧
      ∃ n k op, H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t (p%3104),op⟩) := by
  have hl : H.X.In e (none,.heap 0 p) := by rw [In,fp]; exact List.mem_cons_self
  obtain ⟨q,al,group,_,h⟩ := state_align ht hm hl
  have first : Loc.heap 0 p = .heap 0 q :=
    (Prod.mk.inj (Option.some.inj (congrArg (fun xs => xs[0]?) (fp.symm.trans h)))).2
  have same := (Loc.heap.inj first).2
  subst q
  refine ⟨group,al,?_⟩
  have hi : ¬H.X.IsInit e := by
    rintro ⟨_,_,he⟩
    simp [thOf,he] at ht
  have hg := H.heap_global 0 p
  obtain ⟨u,n,k,⟨ls,op⟩,he,win,_⟩ := H.scalar hi hm hl (by rw [hg]; decide)
  have hu : H.X.thOf e = some u := by simp [thOf,he]
  have ueq : u = t := Option.some.inj (hu.symm.trans ht)
  subst u
  change Window t ls at win
  cases win with
  | heap a d =>
    obtain ⟨_,c⟩ := H.call t.1
    have raw := congrArg (fun xs => xs[0]?) fp
    rw [fp_own he] at raw
    have eq : Loc.heap (memory t.1.val a) d = .heap 0 p := by
      have first : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte
          (some t.1.val,.heap a d) = (none,.heap 0 p) := Option.some.inj raw
      rw [c.byte] at first
      exact (Prod.mk.inj first).2
    obtain ⟨ha,hp⟩ := Loc.heap.inj eq
    subst d
    obtain rfl : a = 0 := by unfold memory at ha; split at ha <;> omega
    have off : 3104*(t.2.1.val/3)+p%3104 = p := by omega
    exact ⟨n,k,op,by rw [stateWord,off]; exact he⟩
  | shared _ => exact (not_shared hl hg he).elim
  | flag =>
    rw [In,flag_fp he] at hl
    obtain ⟨_,_,bad⟩ := List.mem_map.mp hl
    cases bad
  | param arg =>
    rw [In,fp_own he] at hl
    simp only [Ev.fp,List.map_map] at hl
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hl
    have bad : Space.param = .global := (H.param_space arg t.1 i).symm.trans ((congrArg H.X.space eq).trans hg)
    cases bad

theorem store_event (hs : Store H.X n e (none,.heap 0 (3104*g+o+b)))
    (hb : b < 4) (ho : o%4 = 0) (bound : o+4 ≤ 3104) :
    ∃ t : S.Thread, t.1.val = n ∧ t.2.1.val/3 = g ∧
      (∃ i k op, H.X.ev e = .own t (t,i) k (.acc ⟨stateWord t o,op⟩)) ∧
      H.X.fp e = (List.range 4).map fun i => (none,.heap 0 (3104*g+o+i)) := by
  obtain ⟨hw,hl,t,ht,hn⟩ := hs
  obtain ⟨p,hp,hg,he,fp⟩ := state_align ht (.inr hw) hl
  have eq : p = 3104*g+o := by omega
  have event := (state_event ht (.inr hw) fp).2.2
  rw [show p%3104 = o by omega] at event
  exact ⟨t,(H.launch t).symm.trans hn,by omega,event,by rw [eq] at fp; exact fp⟩

theorem state_conflict (H : History S) (race : H.X.RaceAt (none,.heap 0 b)) :
    ∃ (t u : S.Thread) (e f : H.E) (o n k m l : Nat) (op op' : Op Empty .thread),
      t.1 = u.1 ∧ t.2.1.val/3 = u.2.1.val/3 ∧ e ≠ f ∧ o%4 = 0 ∧ o+4 ≤ 3104 ∧
      H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t o,op⟩) ∧
      H.X.ev f = .own u (u,m) l (.acc ⟨stateWord u o,op'⟩) ∧
      H.X.Writes e ∧ H.X.IsMemOp f ∧ ¬H.X.AtomicWith e f ∧
      ¬H.X.Cause e f ∧ ¬H.X.Cause f e := by
  obtain ⟨t,u,e,f,p,hk,hg,ne,al,_,w,⟨_,_,_,_,hu,_⟩,fp,mem,na,ef,fe⟩ := H.state_race race
  have form : H.X.fp e = (List.range 4).map fun i => (none,.heap 0 (p+i)) := w.footprint
  obtain ⟨_,_,n,k,op,he⟩ := state_event w.thread (.inr w.writes) form
  obtain ⟨_,_,m,l,op',hf⟩ := state_event hu mem (fp.trans form)
  exact ⟨t,u,e,f,p%3104,n,k,m,l,op,op',hk,hg,ne,by omega,by omega,
    he,hf,w.writes,mem,na,ef,fe⟩

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.store_event
#print axioms Lachesis.TopkMask.History.state_conflict
