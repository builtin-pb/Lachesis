import Kernels.FA4Backward.Pre.Inputs

/-! # Signalling dependent launches

The instruction can publish either outcome. The stream contract supplies
the same prerequisite edges in both cases. Reload the two block coordinates
that will index the scratch stores. -/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {A : Type} {p : Script A}
  {n u v : Nat} {K : State → Prop} {a : A} {f : List A} {l : List Record}

def signal (b : Bool) : Record := ⟨[[.launchDependents b]],[]⟩

def saved (D : Setup S) (t : S.Thread) (u v : Nat) : Regs :=
  [(198,pack D t),(196,batch D t)] ++ afterLog D t u v

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem dependents (h : Active D t) (x : Inputs)
    (meet : p.meetings a = 0) (shape : ∀ b, p.shape a 0 (signal b))
    (cont : ∀ b, p.Walk t K n 158 0 (x.regs ++ saved D t u v) f (signal b :: l)) :
    p.Walk t K (n+5) 153 0 (x.regs ++ afterLog D t u v) (a::f) l := by
  have tx := D.preText t h.launch
  have gridok := D.inv.sizes.grid
  obtain ⟨_,_,hp,hb⟩ := h.bounds
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=batch D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pack D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Script.record tx rfl rfl (fun s _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨q,w,step⟩
  change some (signal (w.num 0 != 0), s.adv) = some (r,z) at step
  cases step
  rw [meet]
  refine ⟨shape _,fun _ => ⟨rfl,_,_,hs.next,Go.sel ?_ (cont _)⟩⟩
  repeat' first | exact True.intro | exact rfl | constructor

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.dependents
