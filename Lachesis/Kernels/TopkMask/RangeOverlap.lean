import Kernels.TopkMask.Decision
import Kernels.TopkMask.RadixConflict
import Kernels.TopkMask.RangeAllowed

/-! # Shared words are private to one launch and block

The static flag cannot alias the dynamic array. For either array
the logical footprint survives the embedding in the program. -/

namespace Lachesis.TopkMask
open Front Exec
variable {S : Launches} {t u : S.Thread} {o p : Nat} {l : Option Nat × Loc}

namespace Lane
private theorem block {a b : String} {f g : Nat → Nat}
    (hl : l ∈ (List.range 4).map (fun i =>
      (some t.1.val, Loc.byte a (some (t.2.1.val,none)) (f i))))
    (hr : l ∈ (List.range 4).map (fun i =>
      (some u.1.val, Loc.byte b (some (u.2.1.val,none)) (g i)))) :
    t.1 = u.1 ∧ t.2.1.val = u.2.1.val ∧ a = b := by
  obtain ⟨_,_,e⟩ := List.mem_map.mp hl
  obtain ⟨_,_,h⟩ := List.mem_map.mp hr
  obtain ⟨hk,eq⟩ := Prod.mk.inj (e.trans h.symm)
  obtain ⟨hn,hc,_⟩ := Loc.byte.inj eq
  exact ⟨Fin.ext (Option.some.inj hk),(Prod.mk.inj (Option.some.inj hc)).1,hn⟩

theorem shared_overlap (ho : o%4 = 0) (hp : p%4 = 0)
    (hl : l ∈ sharedWord t o) (hr : l ∈ sharedWord u p) :
    t.1 = u.1 ∧ t.2.1.val = u.2.1.val ∧ o = p := by
  obtain ⟨hk,hc,_⟩ := block (t := t) (u := u) (f := (o+·)) (g := (p+·)) hl hr
  exact ⟨hk,hc,Radix.Access.shared_offset ho hp hl hr⟩

theorem flag_overlap (hl : l ∈ Reset.flag t) (hr : l ∈ Reset.flag u) :
    t.1 = u.1 ∧ t.2.1.val = u.2.1.val := by
  obtain ⟨hk,hc,_⟩ := block (t := t) (u := u) (f := id) (g := id) hl hr
  exact ⟨hk,hc⟩

theorem flag_disjoint (hl : l ∈ Reset.flag t) (hr : l ∈ sharedWord u p) : False :=
  flag_ne_smem (block (t := t) (u := u) (f := id) (g := (p+·)) hl hr).2.2

end Lane

namespace History
variable {H : History S} {e : H.E} {q : S.Thread × Nat} {k : Nat} {op : Op Empty .thread}

theorem shared_fp (he : H.X.ev e = .own t q k (.acc ⟨Lane.sharedWord t o,op⟩)) :
    H.X.fp e = Lane.sharedWord t o := by
  rw [fp_own he]
  simp only [Ev.fp,Lane.sharedWord,List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem flag_fp (he : H.X.ev e = .own t q k (.acc ⟨Reset.flag t,op⟩)) :
    H.X.fp e = Reset.flag t := by
  rw [fp_own he]
  simp only [Ev.fp,Reset.flag,List.map_map]
  exact List.map_congr_left fun _ _ => rfl

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Lane.shared_overlap
#print axioms Lachesis.TopkMask.Lane.flag_disjoint
