import Kernels.TopkMask.RadixSimultaneous
import Kernels.TopkMask.RangeLocation
import Kernels.TopkMask.FlagOrder
import Kernels.TopkMask.LaneOffered

/-! # Shared-memory safety over the full launch

A byte of a named variable fixes the block. For the dynamic array a
byte fixes a word as well. Two unordered accesses before the key
region must lie in the same turn, and hence may be examined in one
common decomposition of the block. -/

namespace Lachesis.TopkMask
open Front Exec Radix
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {i j k l m o : Nat} {t v : S.Thread} {e f : H.E}
  {a b : Op Empty .thread}

theorem Radix.Row.Uses.crew {r : Radix.Row (T t) i} (h : r.Uses o e a)
    (clean : ¬H.X.Failed) : Nonempty (Crew T t.1 t.2.1.val i) := by
  obtain ⟨_,_,he,_,lt,_⟩ := h.location clean
  obtain ⟨first⟩ := (T t).reached he rfl rfl lt
  have actual := first.limits clean r.live le_rfl
  have selected := r.ordinary
  rw [((T t).value r.live actual).2] at selected
  exact Crew.after_event (T := T) clean he r.live selected lt

namespace History

private theorem scratch (clean : ¬H.X.Failed) (T : ∀ t, H.Trace t)
    (bounds : ∀ {κ c i} (A : Crew T κ c i) {d}, A.Ready d 22 → ∀ j < 256, A.sums d 0 j ≤ maxGlobal)
    (hk : t.1 = v.1) (hc : t.2.1.val = v.2.1.val)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨Lane.sharedWord t o,a⟩))
    (hf : H.X.ev f = .own v (v,j) l (.acc ⟨Lane.sharedWord v o,b⟩))
    (ho : o < 2080) (ne : e ≠ f) (write : H.X.Writes e)
    (ef : ¬H.X.Cause e f) (fe : ¬H.X.Cause f e) : H.X.AtomicWith e f := by
  obtain ⟨p,⟨r⟩,left⟩ := (T t).shared_before he ho
  obtain ⟨q,⟨s⟩,right⟩ := (T v).shared_before hf ho
  have first : r.Uses o e a := left r
  have second : s.Uses o f b := right s
  obtain ⟨_,_,he',no,lo,hi⟩ := first.location clean
  obtain ⟨_,_,hf',nf,lo',hi'⟩ := second.location clean
  rw [he] at he'
  rw [hf] at hf'
  cases he'
  cases hf'
  rw [same_start p hk hc] at lo
  rw [same_start (p+1) hk hc] at hi
  have same : p = q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · have le := (Sites.start_strict S.launches[v.1].ℓ (v.2.1.val/3)).monotone (show p+1 ≤ q from lt)
      exact (ef (shared_order he hf hk hc ((hi.trans_le le).trans lo') no)).elim
    · exact eq
    · have le := (Sites.start_strict S.launches[v.1].ℓ (v.2.1.val/3)).monotone (show q+1 ≤ p from gt)
      exact (fe (shared_order hf he hk.symm hc.symm ((hi'.trans_le le).trans lo) nf)).elim
  subst q
  obtain ⟨A⟩ := first.crew clean
  have hleft : (A.body t.2.2.val).Uses o e a := by
    have row : ∀ r : Radix.Row (T (A.thread t.2.2.val)) p, r.Uses o e a := by
      rw [A.member t rfl rfl]
      exact left
    exact row _
  have hright : (A.body v.2.2.val).Uses o f b := by
    have row : ∀ r : Radix.Row (T (A.thread v.2.2.val)) p, r.Uses o f b := by
      rw [A.member v hk.symm hc.symm]
      exact right
    exact row _
  exact Crew.unordered clean (bounds A) (H.tid t) (H.tid v) ho hleft hright ne write ef fe

theorem shared_safe (H : History S) (clean : ¬H.X.Failed) (T : ∀ t, H.Trace t)
    (bounds : ∀ {κ c i} (A : Crew T κ c i) {d}, A.Ready d 22 → ∀ j < 256, A.sums d 0 j ≤ maxGlobal)
    {l : Option Nat × Loc} (hs : H.X.space l = .shared) : ¬H.X.RaceAt l := by
  rintro ⟨e,f,we,mf,ie,if',le,lf,unit,na,ef,fe,_⟩
  have ne := ne_of_conflict we ie unit na
  obtain ⟨v,j,k,b,h|⟨o,h,ho⟩⟩ := H.shared_access if' mf lf hs
  · obtain ⟨_,_,_,_,hk,hc,g⟩ := flag_competitor h ie we ⟨_,le,lf⟩
    exact ef (flag_order clean hk hc g h we ne)
  obtain ⟨_,_,_,_,hk,hc,_,g⟩ := Crew.overlapping h ho ie we ⟨_,le,lf⟩
  rcases lt_or_ge o 2080 with lt|ge
  · exact na (scratch clean T bounds hk hc g h lt ne we ef fe)
  · exact (H.key_order clean g h ge we hk hc ne).elim ef fe

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.shared_safe
