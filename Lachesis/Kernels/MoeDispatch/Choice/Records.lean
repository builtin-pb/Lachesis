import Kernels.MoeDispatch.Choice.Times

/-! # The counter and the two map entries on an elected lane's path -/

namespace Lachesis.Dispatch.Send.Plan
open Front
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u : Nat}
    (p : Plan P j r n z u) (hn : n ≠ 0) (hu : u < 8)

include hn hu in
theorem add_record (won : p.elected) :
    P.recd p.addStep = increment t.1.val r (At.sent (rank (p.a.lane.expert u)))
      .relaxed p.a.lane.counter := by
  apply fun h => (p.walk.path.record (p.publish_mem hn hu h)).2.2
  apply List.mem_append_left
  apply List.mem_append_left
  rw [allocation,ite_eq_left (show leads (p.a.lane.expert u) u (p.a.lane.peers u) from won)]
  exact .tail _ (.head _)

include hn hu in
private theorem map_record {i y} (mem : (i,y) ∈ maps (S:=S) t p.mapStep C.capacity
    (C.buffer r r) r z u (p.a.lane.peer u) (p.a.lane.ticket u)) : P.recd i = y :=
  (p.walk.path.record (p.publish_mem hn hu
    (List.mem_append_left _ (List.mem_append_right _ mem)))).2.2

include hn hu in
theorem rank_record :
    P.recd (p.mapStep+6) = writeVec (heapVec t.1.val r (At.ranks+(32*z+4*u)) 4 1)
      .weak 4 [p.a.lane.peer u] :=
  p.map_record hn hu (.tail _ (.head _))

include hn hu in
theorem index_record :
    P.recd (p.mapStep+10) =
      writeVec (heapVec t.1.val r (At.indices C.capacity+(32*z+4*u)) 4 1)
        .weak 4 [p.a.lane.ticket u] :=
  p.map_record hn hu (.tail _ (.tail _ (.tail _ (.head _))))

include hu in
theorem map_gate : p.mapStep+15 < p.gate :=
  (p.map_cell 0).trans (p.before_gate hu 0 (by decide))

end Lachesis.Dispatch.Send.Plan
