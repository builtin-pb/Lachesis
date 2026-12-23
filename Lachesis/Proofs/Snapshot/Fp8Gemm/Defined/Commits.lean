import Proofs.Snapshot.Fp8Gemm.Defined.Sites

/-! # A commit reaches the CTAs of its mask -/
namespace Lachesis.Project.Defined
/-- One destination of a masked access holds its barrier. -/
theorem lands {L : Type} {e : Env Nat L} {x y q : Nat} (here : (e.locate .cluster 1 x).isSome) (go : e.mapa x q = some y)
    (room : (e.mbar .cluster y).isSome) :
    ((do guard (e.locate .cluster 1 x).isSome; e.mapa x q : Option Nat).bind (e.mbar .cluster)).isSome := by
  simp [here,go,room]
end Lachesis.Project.Defined

namespace Lachesis.Gemm.Defined.Access
open Traffic Front Project Project.Defined Flow Barriers Warp

variable {ℓ : KLaunch} {a b c u k : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
local notation "E" => ℓ.env program u t
local notation "S" => x.st k

include h start le in
/-- A commit reaches the CTAs of its mask. -/
theorem committed {g : Guard Nat} {addr cm : Src Nat} {m : Nat} (site : program.body[(S).pc]? = some (g,.commit addr (some cm)))
    (hm : (S).val E cm = some m) (small : m < 16) : Can E S (.commit addr (some cm)) := by
  have hr := h.rank_lt u
  obtain ⟨ns,vals,ok⟩ := Traffic.placed h x start le site (by cases g <;> simp [inspect])
  obtain ⟨v,ha,rfl⟩ := mapM_one (by cases g <;> exact vals)
  have spot : ∃ off, off + 8 ≤ 230400 ∧ off % 8 = 0 ∧ v = base (ℓ.clusters.rank u) off := by
    simp only [profile,Bool.or_eq_true,Bool.and_eq_true,in_slots] at ok
    rcases ok with ⟨-,i,hi,rfl⟩|⟨-,i,hi,rfl⟩
    · exact ⟨_,by omega,by omega,rfl⟩
    exact ⟨_,by omega,by omega,rfl⟩
  obtain ⟨off,room,al,rfl⟩ := spot
  refine commits ha hm fun z hz => ?_
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  have lt : q < 4 := by
    by_contra! big
    have := (List.mem_filter.mp hq).2
    rw [Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) big : 2^4 ≤ 2^q))] at this
    cases this
  exact lands (by rw [h.located layout (.there _ hr) (by omega) (by decide) (Nat.mod_one _)]; rfl)
    (h.mapa (u := u) (t := t) hr lt (by omega)) (by rw [h.barrier layout (.there _ lt) room al]; rfl)

end Lachesis.Gemm.Defined.Access
