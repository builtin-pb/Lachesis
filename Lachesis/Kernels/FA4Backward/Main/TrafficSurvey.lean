import Kernels.FA4Backward.Main.TrafficTail
import Kernels.FA4Backward.Main.TrafficInput
import Kernels.FA4Backward.Main.TrafficIssuer
import Kernels.FA4Backward.Main.LoadReadTagged

/-! # Recovering action ordinals from the memory operands of each role -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

open Section

inductive Located (D : Setup S) (t : S.Thread) : Nat → Act → Prop where
  | load {j : Nat} {a : Act} (site : Load.Site D t j a) : Located D t j a
  | query {j : Nat} {a : Act} (hw : warp t < 4) (op : Query D t a) : Located D t j a
  | turn {i j : Nat} {a : Act} (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
      (hit : (Compute.iteration D t i)[j]? = some a)
      (op : (∃ o k, o ∈ [132096,181248,197632] ∧ k < 4 ∧ a = .store4 t (Compute.offset t o k)) ∨
        a = Compute.copy t) : Located D t ((Load.statBook D t).baseAt i + j) a

def Survey (D : Setup S) (t : S.Thread) (n : Nat) (f : List Act) :=
  ∀ ⦃j a m r⦄, f[j]? = some a → shape t a m r → ¬ Fits skip r → Located D t (n+j) a

namespace Survey

variable {f g : List Act}

theorem join (left : Survey D t n f) (right : Survey D t (n+f.length) g) :
    Survey D t n (f++g) := by
  intro j a m r h hs target
  by_cases hit : j < f.length
  · rw [List.getElem?_append_left hit] at h
    exact left h hs target
  rw [List.getElem?_append_right (by omega)] at h
  rw [show n+j=n+f.length+(j-f.length) by omega]
  exact right h hs target

theorem empty (h : ∀ a ∈ g, Section t (fun _ => False) a) : Survey D t n g :=
  fun {_ a _ _} ha hs target =>
    False.elim (((h a (List.mem_of_getElem? ha)).fits hs).resolve_left target)

theorem issuer (hw : warp t = 12) :
    Survey D t (Load.lead D t).length (Issuer.program D t) := by
  unfold Issuer.program
  refine join (join (join (empty (cons .alloc (cons .bar (one .handle)))) ?_)
    (empty (cons .relinquish (cons .bar (cons .fence (cons .fence (cons .broadcast (cons (.signal (by decide))
      (cons (.poll (by decide)) (cons .fence (one .dealloc))))))))))) (empty (one .exit))
  unfold Issuer.leg
  split
  · rename_i even
    intro j a m r entry hs target
    obtain ⟨elect,p,rfl⟩ := ((Multiply.script a (List.mem_of_getElem? entry)).fits hs).resolve_left target
    have eq : (Load.lead D t).length + (Issuer.start t).length + j = Issuer.site D t j := by
      rw [Load.lead,List.length_append,List.length_singleton,Issuer.site]; omega
    rw [eq]
    exact .load (.mma hw even elect entry)
  exact empty Multiply.odd

theorem loader (h : Active D t) (hw : warp t = 13) :
    Survey D t (Load.lead D t).length (Load.program D t ++ [fixed exitRecord]) := by
  intro j a m r entry hs target
  have actual := ((Input.script a (List.mem_of_getElem? entry)).fits hs).resolve_left target
  have tag := Load.tagged h
  simp only [role,hw,show ¬13<4 by decide,show ¬13<12 by decide,show ¬(13:Nat)=12 by decide,
    ↓reduceIte] at tag
  exact .load (.loader ((tag entry).resolve_left (actual m r hs)))

end Survey
end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.Survey.issuer
