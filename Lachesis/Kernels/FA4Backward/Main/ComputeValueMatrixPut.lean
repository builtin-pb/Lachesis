import Kernels.FA4Backward.Main.ComputeValueMatrixLoad

/-! # Packed A and the writes surrounding it -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {w : Grad}

theorem matrix_put (s : Matrix D H pos t c r d a z k)
    (q : Put D H pos u c r d e i x g)
    (path : Load.Evidence D H pos) (root : Pairing D t c) :
    k ≤ lastStat i x ∧ H.X.BaseCause a e ∨
      lastStat i x < k ∧ H.X.BaseCause e a := by
  have rank := q.cta.trans root.rank
  have mod : c%2 < 2 := by omega
  by_cases le : k ≤ lastStat i x
  · have head := stat_header path root.toSelected q.act.active rank mod q.role q.turn
      q.act.here (write_ready D u i x q.half)
    exact .inl ⟨le,s.feed path q.act head le⟩
  obtain ⟨lo,hi⟩ := put_bounds q
  have hg := q.half
  have late : consumeAt D t i x < k := s.past_low q.axis (i:=i) (by omega) (by omega)
    (by omega) (by decide : 0 < 8)
  exact .inr ⟨by omega,store_to_packed path root.toSelected q.act s.act rank mod q.role q.turn
    q.axis q.half (by unfold site; omega)⟩

theorem Factor.before (q : Factor D H pos t c r d e i x j)
    (s : Matrix D H pos t c r d a z k)
    (path : Load.Evidence D H pos) (wr : H.X.Writes a)
    (lt : kvAt D t i x j < k) : H.X.BaseCause e a := by
  have key := (s.rw.resolve_right fun no => s.act.payload.2.2 no.1 wr).2
  obtain ⟨_,first,hf⟩ := q.act.work
  obtain ⟨_,second,hs⟩ := s.act.work
  apply BasePath.reach
  exact Pipe.base ⟨_,_,issueAt (256*x+128),issueAt z,⟨hf,by rw [asyncOp,first]⟩,
    ⟨hs,by rw [asyncOp,second]⟩,H.po first second
      (.inl ((path.emb s.act.active).mono (by unfold site; omega))),
    by rw [q.operand,key]; rfl,nofun⟩

theorem matrix_factor (s : Matrix D H pos t c r d a z k)
    (q : Factor D H pos t c r d e i x j)
    (path : Load.Evidence D H pos) (root : Pairing D t c)
    (wr : H.X.Writes a) :
    Encounter H a e (2*k) (2*lastStat i x+1) := by
  by_cases le : k ≤ lastStat i x
  · obtain ⟨p,act⟩ := s.as_product
    have lo := consumer_lower D t x le_rfl q.turn j
    exact ahead (by omega) (to_packed (product:=p) (x:=x) path root.toSelected act q.act
      q.turn le (by unfold site; omega))
  have lo := q.lo
  have hi := q.hi
  have hj := q.chunk
  exact behind (by omega) (q.before s path wr (s.past_low q.axis (i:=i)
    (by omega) (by omega) (by omega) q.chunk))

theorem matrix_order (s : Matrix D H pos t c r d a z k)
    (q : Item D H pos t c r d e n)
    (path : Load.Evidence D H pos) (root : Pairing D t c)
    (wr : H.X.Writes a) : Encounter H a e (2*k) n := by
  cases q with
  | matrix q => exact matrix_pair s q path root wr
  | factor q => exact matrix_factor s q path root wr
  | put q =>
    rcases matrix_put s q path root with ⟨lt,edge⟩|⟨lt,edge⟩
    · exact ahead (by omega) edge
    exact behind (by omega) edge
  | fetch q => exact matrix_fetch s q path root
  | query q => exact matrix_query s q path root
  | burst q => exact matrix_final s q path root

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.matrix_order
