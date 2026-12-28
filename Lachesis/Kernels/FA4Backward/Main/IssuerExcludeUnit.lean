import Kernels.FA4Backward.Main.MoreAvoid
import Kernels.FA4Backward.Main.MmaStep

/-! # Footprints of both units of an issued multiply

The weights, previous accumulators and destinations in Tensor Memory
are cells. For each shared operand the swizzle is a nonnegative
displacement from an array above the handle. The argument works
directly on the lists of accessed bytes and cells. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Handle

set_option maxHeartbeats 650000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {j m q i a b d o : Nat} {acc : Bool}

private theorem array_outside (h : Active D t) {g : Nat → Nat → Nat → Nat}
    (base : ∀ r z y, 292 ≤ g r z y) :
    ∀ l ∈ sharedFp t j m g, ¬Protected l := by
  intro l hl
  obtain ⟨r,_,hz⟩ := List.mem_flatMap.mp hl
  obtain ⟨z,_,hy⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
  rw [h.launch]
  exact shared_outside (c:=block t+j) (n:=1) (.inr (base r z y)) _
    (mem_sharedBytes.mpr ⟨0,by decide,rfl⟩)

private theorem packed_outside : ∀ l ∈ packedFp t j a, ¬Protected l := by
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  obtain ⟨r,_,k,_,rfl⟩ := mem_rectangle.mp hx
  exact cell_outside

private theorem result_outside {x : Mma} : ∀ l ∈ outFp t j x, ¬Protected l := by
  intro l hl
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hl
  exact cell_outside

variable {p : Product t}

private theorem inputs_outside
    (rows : ∀ j, ∀ l ∈ p.rows j, ¬Protected l)
    (cols : ∀ j, ∀ l ∈ p.cols j, ¬Protected l)
    {x : List Place × AsyncOperand} (hx : x ∈ p.inputs j) :
    ∀ l ∈ x.1, ¬Protected l := by
  simp only [Product.inputs,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · exact rows j
  · exact cols 0
  · exact cols 1
  split at hx
  · obtain rfl := List.mem_singleton.mp hx
    exact result_outside
  simp at hx

private theorem unit_outside
    (rows : ∀ j, ∀ l ∈ p.rows j, ¬Protected l)
    (cols : ∀ j, ∀ l ∈ p.cols j, ¬Protected l)
    (j : Nat) (u : Told) (v : Pick) :
    ∀ z ∈ p.unit j u v, ∀ l ∈ z.fp, ¬Protected l := by
  intro z hz
  unfold Product.unit at hz
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨⟨⟨fp,op⟩,k⟩,hk,rfl⟩ := List.mem_map.mp hz
    exact inputs_outside (j:=j) (x:=(fp,op)) rows cols
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hk))
  obtain rfl := List.mem_singleton.mp hz
  exact result_outside

private theorem product_outside
    (rows : ∀ j, ∀ l ∈ p.rows j, ¬Protected l)
    (cols : ∀ j, ∀ l ∈ p.cols j, ¬Protected l) :
    Outside t (.mma p) := by
  rintro m r ⟨⟨u,v,rfl⟩,_⟩
  refine ⟨by simp [Product.record,Ev.fp],?_⟩
  intro st hs
  change st ∈ [p.unit 0 u v,p.unit 1 u v] at hs
  rcases List.mem_cons.mp hs with rfl|hs
  · exact unit_outside rows cols 0 u v
  obtain rfl := List.mem_singleton.mp hs
  exact unit_outside rows cols 1 u v

theorem dq_mma_outside (h : Active D t) : Outside t (.mma (.dq t q i acc)) := by
  refine product_outside (p:=.dq t q i acc) ?_ ?_
  all_goals
    intro j
    dsimp only [Product.dq]
    refine array_outside h ?_
    intro r z y
    omega

theorem score_mma_outside (h : Active D t) (ha : 292 ≤ a) (hb : 292 ≤ b) :
    Outside t (.mma (.score t a b d i)) := by
  refine product_outside (p:=.score t a b d i) ?_ ?_
  · intro j
    dsimp only [Product.score]
    refine array_outside h ?_
    intro r z y
    unfold FA4Causal.spot2
    omega
  intro j
  dsimp only [Product.score]
  refine array_outside h ?_
  intro r z y
  omega

theorem kv_mma_outside (h : Active D t) (ho : 292 ≤ o) :
    Outside t (.mma (.kv t a o i acc)) := by
  refine product_outside (p:=.kv t a o i acc) ?_ ?_
  · intro j
    exact packed_outside (t:=t) (j:=j) (a:=a+8*i)
  intro j
  dsimp only [Product.kv]
  refine array_outside h ?_
  intro r z y
  omega

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.dq_mma_outside
#print axioms Lachesis.Backward.Main.Issuer.score_mma_outside
#print axioms Lachesis.Backward.Main.Issuer.kv_mma_outside
