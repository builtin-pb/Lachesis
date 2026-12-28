import Kernels.FA4Backward.Main.Basic
import Kernels.FA4Backward.Main.IssuerExcludeUnit
import Kernels.FA4Backward.Main.Bundle
import Kernels.FA4Backward.Main.Between

/-! # Handle exclusion for each multiply group and multicast commit

For dQ each instruction includes a separate election. In all other
groups a single election covers all eight instructions. The two units
of a commit use the same offset on different CTAs. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Handle Chunks Main.Bundle

set_option maxHeartbeats 600000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread}
    {pc p q a b d o i loop : Nat}

theorem waitAt_basic (sep : p ∈ Init.offsets) :
    Basic D t (waitAt t p q) := Basic.poll sep

theorem report_basic (sep : p ∈ Init.offsets) :
    ∀ x ∈ report D t pc p, Basic D t x := by
  unfold report
  refine picked_basic (one_basic ?_)
  exact Basic.report sep

private theorem eight_basic (xs : Nat → Product t)
    (ok : ∀ j, Basic D t (.mma (xs j))) :
    ∀ x ∈ eight D t pc xs, Basic D t x := by
  unfold eight
  refine picked_basic ?_
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact ok j

theorem score_basic (h : Active D t) (ha : 1024 ≤ a) (hb : 1024 ≤ b) :
    ∀ x ∈ score D t pc a b d, Basic D t x :=
  eight_basic (D:=D) (pc:=pc) (Product.score t a b d)
    (fun _ => Basic.score ha hb)

theorem kv_basic (h : Active D t) (ho : 1024 ≤ o) :
    ∀ x ∈ kv D t pc a o i, Basic D t x := by
  unfold kv
  refine eight_basic _ ?_
  intro j
  exact Basic.kv ho

theorem dq_basic (h : Active D t) :
    ∀ x ∈ dq D t loop q, Basic D t x := by
  intro x hx
  unfold Chunks.dq at hx
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hx
  suffices ∀ y ∈ dqIssue D t loop q j, Basic D t y from this x hit
  unfold dqIssue
  exact picked_basic (one_basic (Basic.dq))

private theorem triple {g : List Act} {u v w x y z : Nat}
    (rest : ∀ a ∈ g, Basic D t a) :
    ∀ a ∈ Act.broadcast u x :: .broadcast v y :: .broadcast w z :: g, Basic D t a :=
  cons_basic Basic.broadcast (cons_basic Basic.broadcast
    (cons_basic Basic.broadcast rest))

theorem a887_basic (h : Active D t) : ∀ x ∈ a887 D t, Basic D t x := by
  unfold a887
  refine triple ?_
  exact score_basic h (by decide) (by decide)

theorem a960_basic (h : Active D t) : ∀ x ∈ a960 D t, Basic D t x := by
  unfold a960
  refine triple ?_
  exact score_basic h (by decide) (by decide)

theorem a1026_basic (h : Active D t) : ∀ x ∈ a1026 D t, Basic D t x := by
  unfold a1026
  refine triple ?_
  exact kv_basic h (by decide)

theorem aK_basic (h : Active D t) : ∀ x ∈ aK D t p i, Basic D t x := by
  unfold aK
  refine triple ?_
  exact kv_basic h (by decide)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.report_basic
#print axioms Lachesis.Backward.Main.Issuer.dq_basic
#print axioms Lachesis.Backward.Main.Issuer.aK_basic
