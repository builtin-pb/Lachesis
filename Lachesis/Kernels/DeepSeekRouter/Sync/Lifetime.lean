import Kernels.DeepSeekRouter.Sync.RoundPath
import Kernels.DeepSeekRouter.Sync.BarIndex
import Kernels.DeepSeekRouter.Exit

/-! # The interval in which another CTA's storage is accessed

A remote operation follows every home CTA's first arrival and precedes
its second wait. An exit at home must follow that wait. -/

namespace Lachesis.Router.History
open Front Exec

variable {gate : Gate} {S : Launches} {A B : Launched} (H : History gate S A B)
    {t u : S.Thread} {i j k l p q m n r pc site endPc : Nat} {a b : H.E}
    {x : Ev Location} {v w z : Told}

theorem round_lifetime (ha : H.X.ev a = .own t (t,i) k x) (ht : t.1.val = 1) (hu : u.1.val = 1)
    (first : (H.runs t)[p]? = some (Cluster.wait (S:=S) t m pc 0 v)) (pi : p < i)
    (last : (H.runs t)[q]? = some (Cluster.arrive (S:=S) t n site 1 w)) (iq : i < q)
    (home : (H.runs u)[j]? = some (Cluster.wait (S:=S) u r endPc 1 z))
    {key} (ex : H.X.ev b = .own u key l .exit)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *]) :
    H.X.InLifetime (u.1.val,u.2.1.val) a := by
  obtain ⟨_,_,_,_,o,_,ho,path⟩ := H.round_arrival ha hu ht first pi ta
  refine ⟨⟨o,⟨_,_,_,_,ho⟩,?_,.inl path.reach⟩,b,⟨_,_,_,ex⟩,?_,?_⟩
  · rw [ctaOf_own ho,H.cta_location]
  · rw [ctaOf_own ex,H.cta_location]
  obtain ⟨h,rfl,hex,len,rfl,_⟩ := H.exit_pos ex
  have lt : j < h := by
    have hj := (List.getElem?_eq_some_iff.mp home).1
    have ne : j ≠ h := by
      rintro rfl
      rw [hex] at home
      simp [Cluster.wait,Dispatch.rendezvous] at home
    omega
  exact .inl (H.round_path ha ex ht hu last iq home lt ta (by simp [tcgen05,ex])).reach

theorem no_cancel_in {l : Location} : ¬H.X.CancelIn a l := by
  rintro ⟨_,i,r,_,hc⟩
  unfold asyncOp at hc
  cases h : H.X.ev i with
  | own t q k x =>
    rw [h] at hc
    cases x <;> simp at hc
    subst_vars
    exact H.no_request h
  | _ => rw [h] at hc; contradiction

end Lachesis.Router.History
