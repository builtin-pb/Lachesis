import Kernels.TopkMask.LaneAccess
import Kernels.TopkMask.LaneTape

/-! # Alignment of the masked row's seven meetings

There is a barrier before and a barrier after the five shuffles.
The pivot, count and output actions cannot meet or fail and therefore
add no sites. This includes any actual prefix of this list.
-/

namespace Lachesis.TopkMask.Lane
open Front
variable {S : Launches} {t : S.Thread} {m r : Nat} {f : Nat → Nat}

theorem opening_tagged (y : Told) : Tagged t f (opening t y) := by
  apply Tagged.quiet
  intro pc v h
  rcases List.mem_cons.mp h with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact Quiet.reads
  · split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact Quiet.writes
    · cases h

theorem loads_tagged (q : Replies) : Tagged t f (loads t q) := by
  apply Tagged.quiet
  intro pc v h
  obtain ⟨i,_,he⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact Quiet.reads

private theorem shuffles_tagged {steps : Actions} (len : steps.length = 5)
    (replies : ∀ i < 5, ∃ a v l h, steps[i]? = some (Site.shuffle i,a) ∧
      Reply (S.prog.env t) (m+1+i) (Site.shuffle i) v (16 >>> i) a l h)
    (sites : ∀ i < 5, f (m+1+i) = Site.shuffle i) : Tagged t f steps := by
  intro pc v k j x h _ _
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have hi' : i < 5 := by omega
  obtain ⟨a,w,u,z,ha,rep⟩ := replies i hi'
  rw [List.getElem?_eq_getElem hi,he] at ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha)
  exact ⟨_,(sites i hi').symm,.of_reply hi' rep⟩

theorem masked_tagged (p : Nat) (o : Replies) :
    Tagged t f (masked t r p Script.finish 0 m o) := by
  rw [masked,VectorPass.records]
  simp only [Script.finish,List.append_nil]
  apply Tagged.quiet
  intro pc v h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp hi with he|he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Quiet.reads
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp he)
    exact Quiet.writes

theorem Mask.tagged {xs : Actions} (h : Mask t r m xs)
    (hf : f m = Site.pivot) (hg : ∀ i < 5, f (m+1+i) = Site.shuffle i) (hh : f (m+6) = Site.totals) :
    Tagged t f xs := by
  obtain ⟨y,k,u,q,steps,extra,w,o,len,rep,he,rfl⟩ := h
  have extra_ok : Tagged t f extra := by
    rcases he with rfl|⟨v,z,_,_,_,rfl⟩
    · exact Tagged.nil
    · exact Quiet.add.tagged
  simp only [List.append_assoc]
  apply Tagged.append
  · exact opening_tagged y
  apply Tagged.append
  · exact Tagged.bar (pc := Site.pivot) rfl hf
  apply Tagged.append
  · exact loads_tagged q
  apply Tagged.append
  · exact shuffles_tagged len rep hg
  apply Tagged.append
  · exact extra_ok
  apply Tagged.append
  · exact Tagged.bar (pc := Site.totals) rfl hh
  · exact masked_tagged _ o

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Mask.tagged
