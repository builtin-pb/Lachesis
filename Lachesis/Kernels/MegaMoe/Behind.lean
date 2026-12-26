import Kernels.MegaMoe.Crowd
import Kernels.MegaMoe.Full
import Kernels.MegaMoe.Count

/-! # Where the mates of a waiting lane are -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **A lane that has come to no more meetings than its mate at a meeting stands where the mate has been with it.** -/
theorem behind {t u : Thread k} (hm : Mate t u) {i F : Nat} (hi : i < (W.runs t).length) (hF : F ≤ (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u F)
    (h1 : (line (W.pc t i)).2.mask.isSome) (hn : (W.st u F).meets ≤ (W.st t i).meets) : ∃ j ≤ i, Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) j F := by
  have P := prem W
  refine agree_to (W.tape t) (W.tape u) (W.mates hm) hi hF h1 hn (fun h h3 h4 => W.clean hp h h3 h4) (fun h h3 h4 => W.clean hp' h h3 h4) ?_ ?_
  · intro j j' r r' hj hj' hr hr' hnn l o o' y y' h3 h4
    obtain ⟨-, hl, -⟩ := meets_at hr h3
    obtain ⟨⟨a, b, h3'⟩, a', b', h4'⟩ := And.intro h3 h4
    have e1 : ownAt W.runs t j a b = some (.meet l o y) := by simp only [ownAt, hr, Option.bind_eq_bind, Option.bind_some]; exact h3'
    have e2 : ownAt W.runs u j' a' b' = some (.meet l o' y') := by simp only [ownAt, hr', Option.bind_eq_bind, Option.bind_some]; exact h4'
    refine ⟨⟨((k.prog d).env t).lane, o, (W.met _ _ _ _ _ _ _ e1 _ _).2 ⟨t, j, a, b, y, e1, rfl⟩⟩, ?_⟩
    funext q
    apply Option.ext
    intro x
    change y q = some x ↔ y' q = some x
    rw [W.met _ _ _ _ _ _ _ e1 q x, W.met _ _ _ _ _ _ _ e2 q x]
  · intro j j' hj hj' hT hpc hSp
    exact P.spec hm trivial (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) (fun h3 h4 h5 => W.clean hp (by omega) h4 h5) (fun h3 h4 h5 => W.clean hp' (by omega) h4 h5) hT hpc hSp
/-- So it has been at a line of all lanes at most as often. -/
theorem behind_cnt {t u : Thread k} (hm : Mate t u) {i F : Nat} (hi : i < (W.runs t).length) (hF : F ≤ (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u F)
    (h1 : (line (W.pc t i)).2.mask.isSome) (hn : (W.st u F).meets ≤ (W.st t i).meets) {K : Nat} (hK : together K = true) : cnt (W.st u) K F ≤ cnt (W.st t) K i := by
  obtain ⟨j, hj, T⟩ := behind hm hi hF hp hp' h1 hn
  rw [← T.cnt K hK]; exact (W.way t).cnt_mono hj
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.behind_cnt
