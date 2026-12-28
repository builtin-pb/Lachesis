import Kernels.FA4Backward.Main.ComputeValueHigh

/-! # A completed multiplication and the lane reading a cell -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {w : Grad}

theorem matrix_fetch (s : Matrix D H pos t c r d a z k)
    (q : Fetch D H pos u c r d e i x g)
    (path : Load.Evidence D H pos) (root : Pairing D t c) :
    Encounter H a e (2*k) (2*lastStat i x) := by
  have rank := q.cta.trans root.rank
  have mod : c%2 < 2 := by omega
  by_cases le : k ≤ lastStat i x
  · have head := stat_header path root.toSelected q.act.active rank mod q.role q.turn
      q.act.here (read_ready D u i x g)
    exact ahead_read (by omega) q.reads (s.feed path q.act head le)
  apply behind (by omega)
  have lo := q.lo
  have hi := q.hi
  have hg := q.half
  rcases s.past_stat q.axis (i:=i) (by omega) (by omega) (by omega) with late|⟨rfl,j,rfl,late⟩
  · exact read_to_packed path root.toSelected q.act s.act rank mod q.role q.turn q.axis
      q.half (by unfold site; omega)
  exact next_score_read path root.toSelected q.act s.act rank mod q.role q.turn q.half
    (by unfold site; omega)

theorem matrix_query (s : Matrix D H pos t c r d a z k)
    (q : Query D H pos u c r d e i g)
    (path : Load.Evidence D H pos) (root : Pairing D t c) :
    Encounter H a e (2*k) (2*dqAt D t i 1 7) := by
  have rank := q.cta.trans root.rank
  have mod : c%2 < 2 := by omega
  by_cases le : k ≤ dqAt D t i 1 7
  · have head := query_header path root.toSelected q.act.active rank mod q.role q.turn
      q.act.here (by omega)
    exact ahead_read (by omega) q.reads (s.feed path q.act head le)
  have step := q.turn.trans_eq (root.turn q.cta)
  exact behind (by omega)
    (return_query path root.toSelected q.act s.act rank mod q.role q.turn q.half
      (s.past_query q.lo q.hi step (by omega)))

theorem matrix_final (s : Matrix D H pos t c r d a z k)
    (q : Burst D H pos u c r d e w g)
    (path : Load.Evidence D H pos) (root : Pairing D t c) :
    Encounter H a e (2*k) (2*lastFinal D t w) := by
  have head := final_header path root.toSelected q.act.active (q.cta.trans root.rank)
    (by omega) q.role w g q.act.here
  have le := s.before_final (w:=w) q.lo q.hi
  exact ahead_read (by omega) q.reads (s.feed path q.act head le)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.matrix_fetch
#print axioms Lachesis.Backward.Main.Tensor.matrix_query
#print axioms Lachesis.Backward.Main.Tensor.matrix_final
