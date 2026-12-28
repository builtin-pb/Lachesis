import Kernels.FA4SplitContext.CombineBranches
import Kernels.FA4SplitContext.CombineLayout

/-! # The proposal and the loop bound in the decoded combine

The entry continuation is entitled to visit all proposing lanes, and
only indices below this request's count. A warp with no proposals goes
straight to the final drain with zeroes in both result registers.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow
open Lachesis.Float (f32)
open FA4Causal (negInf)

variable {L Q T : Type} {e : Env Nat L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m W d : Nat} {b : Regs} {q : Q}
  (code : OfText e combine.line 567 W)
include code

/-- C316–317. No restriction on the bits read from a live log. -/
theorem proposal {l v : Nat} (lane : b.lookup 177 = some l) (log : b.lookup 229 = some v)
    (pad : d ≤ l → v = negInf)
    (next : ∀ p r, (r = 0xffffffff ∨ r = l ∧ l < d) →
      Go e Ok P K n 266 m ((249,r)::(248,p)::b) q) :
    Go e Ok P K (n+2) 264 m b q := by
  refine Go.any (ns := [v,negInf]) code rfl rfl ?_ rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  · simp [vals,opd,log,negInf]
  intro p hp
  refine Go.any (ns := [l,0xffffffff,p]) code rfl rfl ?_ rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  · simp [vals,opd,List.lookup_cons,lane]
  exact fun r hr => next p r (propose pad hp hr)

/-- C379–383. The last slot was published by lane zero and then read
back into r25. C381–382 initialize the result, even for zero trips. -/
theorem entry {u v : Nat → Nat} (hd : d ≤ 9)
    (hu : ∀ i < 32, u i = 0xffffffff ∨ u i = i ∧ i < d) (maxima : Maxima u v 1)
    (last : b.lookup 311 = some (v 0))
    (drain : ∀ p, (∀ i < 32, u i ≠ i) →
      Go e Ok P K n 555 m ((315,0)::(314,0)::(313,p)::(312,0)::b) q)
    (enter : ∀ visits, 0 < visits → visits ≤ d → v 0 = visits-1 →
      (∀ i < 32, u i = i → i < visits) →
      Go e Ok P K n 330 m ((315,0)::(314,0)::(313,0)::(312,visits)::b) q) :
    Go e Ok P K (n+5) 325 m b q := by
  refine Go.any (ns := [v 0,1]) code rfl rfl ?_ rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  · simp [vals,opd,last]
  intro visits inc
  refine Go.any (ns := [v 0,2147483646]) code rfl rfl ?_ rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  · simp [vals,opd,List.lookup_cons,last]
  intro p pred
  obtain ⟨cap,skip,idx,all⟩ := iteration_count hd hu maxima inc pred
  refine Go.alu (ns := [0]) (w := 0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns := [0]) (w := 0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (w := p) code rfl rfl rfl ?_ ?_
  · intro hp
    have := skip.mp hp
    subst visits
    exact drain p fun i hi eq => Nat.not_lt_zero _ (all i hi eq)
  · intro hp
    have hn : 0 < visits := Nat.pos_of_ne_zero fun hz => skip.mpr hz hp
    subst p
    exact enter visits hn cap (idx hn) all

end Lachesis.FA4SplitContext.Combine
