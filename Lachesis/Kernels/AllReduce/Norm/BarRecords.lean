import Kernels.AllReduce.Norm.Plan

/-! # The positions of the two block barriers -/

namespace Lachesis.AllReduce.Norm.Plan
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t} {j r n x u : Nat} (N : Plan P j r n x u)

theorem count_record : P.recd (entry t.1.val+48) = barrier (S := S) t 0 N.count := by
  apply (N.front.path.record _).2.2
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inr (by simp [arrivals]))))))

theorem sync_record (lane : t.2.2.val = u) : P.recd (atSync u (N.saveAt+61+15)) = barrier (S := S) t 6 N.sync := by
  subst u
  apply (N.front.path.record _).2.2
  simp only [List.mem_append]
  exact .inl (.inr (by simp [warp]))

end Lachesis.AllReduce.Norm.Plan
