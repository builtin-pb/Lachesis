import Kernels.FA4Backward.Main.LoadReadEvents
import Kernels.FA4Backward.Main.LoadReadMatrix

/-! # Placement of a paired asynchronous access

An overlapping shared operand is nonempty. Its first shared byte
therefore determines both the performing CTA and the proxy address.
This applies also to a remote read and to a partial zero fill.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 950000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t u : S.Thread} {a : Lachesis.Access Place H.E .unit}
    {o x : H.E} {c k n : Nat} {op : AsyncOp}

theorem shared_space (D : Setup S) (H : History S) (c p : Nat) :
    H.X.space (some 1,sm c p) = .shared := by
  rw [H.graph.space]
  simp [Launches.prog,D.ls,sm_eq,Vars.spaceOf]

theorem shared_unit (D : Setup S) (own : H.X.ev o = .own u (u,n) 0 (.issue op))
    (ev : H.X.ev x = .unit o a)
    (dom : ∀ l ∈ a.fp, ∃ p, l = (some 1,sm c p))
    (live : a.fp ≠ []) :
    H.X.ctaOf x = (1,c) ∧ H.X.address x = some 0 ∧
      ∀ l ∈ a.fp, H.X.space l ≠ .tmem := by
  have all (l : Place) (h : l ∈ a.fp) : H.X.space l = .shared := by
    obtain ⟨p,rfl⟩ := dom _ h
    exact shared_space D H c p
  obtain ⟨l,f,head⟩ := List.exists_cons_of_ne_nil live
  obtain ⟨p,rfl⟩ := dom l (by rw [head]; exact .head _)
  have who : H.X.thOf x = some u := by simp only [thOf,ev,own]
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  refine ⟨?_,?_,fun z hz => by simp [all _ hz]⟩
  · rw [ctaOf,ev,who]
    simp only [head,List.find?_cons,shared_space D H,decide_true,
      Option.map_some,Option.getD_some,home]
    simp [sm_eq,Launches.prog,Loc.home]
  rw [Exec.address,ev]
  change S.host.address a.fp = some 0
  rw [head]
  exact Launches.address_own (by simp [sm_eq]) _

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.shared_unit
