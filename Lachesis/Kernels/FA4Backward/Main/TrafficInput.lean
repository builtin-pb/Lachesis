import Kernels.FA4Backward.Main.TrafficAccess

/-! # The shared payload accesses of warp 13 all have loader labels -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

namespace Input
open Section Load

def actual (t : S.Thread) (a : Act) :=
  ∀ m r, shape t a m r → ¬Off Load.offsets t a

theorem copy {ls ld lf : List Place} {v w : Val} (hp : p ∈ Load.offsets)
    (check : Port.Good (· ∉ Load.offsets) 0 (tileRec ls ld (sharedBytes c p 8) lf k v w)) :
    False := by
  have good := check.2 _ (.head _) _ (.tail _ (.tail _ (.head _)))
  change ∃ d q, q ∉ Load.offsets ∧ sharedBytes c p 8 = sharedBytes d q 8 at good
  obtain ⟨d,q,out,eq⟩ := good
  exact out ((Port.same eq).2 ▸ hp)

theorem matrix {z : Tile.Plane} :
    ∀ y ∈ tensor D t pc z i j, Section t (actual t) y := by
  refine chosen (one (.access ?_))
  intro m r sh notIt
  have check := Port.off notIt sh
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  unfold Tile.record at check
  exact copy (p:=z.barrier) (by cases z <;> decide) check

theorem statsCopy {b : Buffer} {o : Nat} (hp : p ∈ Load.offsets) :
    ∀ y ∈ stats D t pc b i o p, Section t (actual t) y := by
  refine chosen (one (.access ?_))
  intro m r sh notIt
  have check := Port.off notIt sh
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  unfold Load.record at check
  exact copy hp check

theorem arm {b : Nat} (hp : p ∈ Init.offsets) :
    ∀ y ∈ expect D t pc p b, Section t (actual t) y :=
  chosen (one (.signal hp))

theorem first : ∀ y ∈ start D t, Section t (actual t) y := by
  unfold start
  repeat' first
    | refine Section.append ?_ ?_
    | exact matrix
    | exact statsCopy (by decide)
    | exact arm (by decide)
    | refine Section.cons ?_ ?_
    | exact Section.fence
    | exact Section.broadcast
    | exact Section.poll (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem loop : ∀ y ∈ Load.step D t i, Section t (actual t) y := by
  unfold Load.step
  repeat' first
    | refine Section.append ?_ ?_
    | exact matrix
    | exact statsCopy (by decide)
    | exact arm (by decide)
    | refine Section.cons ?_ ?_
    | exact Section.fence
    | exact Section.broadcast
    | exact Section.poll (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem last : ∀ y ∈ drain D t i, Section t (actual t) y := by
  unfold drain Load.waits Load.wake
  repeat' first
    | exact chosen (one (.signal (p:=328) (by decide)))
    | refine Section.append ?_ ?_
    | exact matrix
    | exact statsCopy (by decide)
    | exact arm (by decide)
    | refine Section.cons ?_ ?_
    | exact Section.fence
    | exact Section.broadcast
    | exact Section.poll (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem script : ∀ y ∈ Load.program D t ++ [fixed exitRecord], Section t (actual t) y := by
  unfold Load.program
  refine Section.append (Section.append first (Section.append ?_ last)) (one .exit)
  intro a ha
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ha
  exact loop (i:=j) a hit

end Input
end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.Input.script
