import Kernels.FA4SplitContext.MatrixGateLaw

/-! # An acquiring lane has all 416 releases in its causal past -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location}

open Exec Exec.Ring2
variable {u : S.Thread} {a' b : H.E} {v z' : Val}

theorem joined (F : Frame H)
    (wait : At H x u m j) (arr : H.X.ev a' = .own u (u,j) 2 (inc x v))
    (seen : H.X.ev b = .own u (u,j) 3 (checkPhase x v z'))
    (ht : t.1.val = 1) (cta : t.2.1.val = x) (lane : t.2.2.val < 416) :
    ∃ i w d, At H x t m i ∧ H.X.ev w = .own t (t,i) 2 (inc x d) ∧
      H.X.Before w b ∧ H.X.Sync w b := by
  have waited : (phases H).wait x (m+1) b := ⟨u,m,j,a',v,z',wait,rfl,arr,seen⟩
  have reached := (((rules F).good H.ok b).wait waited).reached
  obtain ⟨w,⟨t',i,d,atT,seat,ev⟩,before,ordered⟩ := reached m (Nat.lt_succ_self m) _ lane
  obtain rfl : t=t' := Combine.same_thread (ht.trans atT.launch.symm) (cta.trans atT.cta.symm) seat
  have sameCta : H.X.ctaOf w=H.X.ctaOf b := by
    rw [ctaOf_own ev,ctaOf_own seen,H.cta_location,H.cta_location,atT.launch,wait.launch,atT.cta,wait.cta]
  have strong := MorallyStrong.of_cta ev seen sameCta rfl rfl
  exact ⟨i,w,d,atT,ev,before,(ordered strong).2
    (by rw [rel,acc?,ev]; rfl) (by rw [acq,acc?,seen]; rfl)⟩

theorem Standing.first (F : Frame H) (h : Standing H u j s)
    (ht : u.1.val = 1) (ev : H.X.ev b = .own u (u,j) k y)
    (one : rank (u.2.2.val/32) (region s.pc) = 1) :
    ∃ i < j, ∃ w q v z, At H u.2.1.val u 0 i ∧
      H.X.ev w = .own u (u,i) 2 (inc u.2.1.val v) ∧
      H.X.ev q = .own u (u,i) 3 (checkPhase u.2.1.val v z) := by
  obtain ⟨i,lt,hit⟩ := h.past.early one
  obtain ⟨s,d,c,hr,_,_⟩ := id hit
  have vis := H.visible_before ev lt hr
  obtain ⟨_,prep⟩ := vis (k:=0) (j:=0) rfl
  have here := located F ht prep hit
  obtain ⟨v,z,ha,hq⟩ := here.raw rfl
  obtain ⟨w,arr⟩ := H.earlier ev (.inl lt) ha
  obtain ⟨q,wait⟩ := H.earlier ev (.inl lt) hq
  exact ⟨i,lt,w,q,v,z,here,arr,wait⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.joined
