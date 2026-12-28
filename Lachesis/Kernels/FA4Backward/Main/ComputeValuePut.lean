import Kernels.FA4Backward.Main.ComputeValueMatrixPut

/-! # The one packing lane and its neighbors in time -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u v : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g h : Nat}
  {a e : H.E} {w : Grad}

theorem Put.unique (s : Put D H pos u c r d a i x g)
    (q : Put D H pos v c r d e i x h) : a = e := by
  obtain ⟨lo,hi⟩ := put_bounds s
  obtain ⟨left,right⟩ := put_bounds q
  obtain rfl : g=h := by omega
  have first := s.lo
  have last := s.hi
  have one := q.lo
  have two := q.hi
  unfold Compute.writeCol at first last one two
  have eq : Final.group u = Final.group v := by omega
  have ru := s.role
  have rv := q.role
  have row := s.row
  have row' := q.row
  obtain rfl : u = v := Setup.thread_ext
    (s.act.active.launch.trans q.act.active.launch.symm) (s.cta.trans q.cta.symm)
    (by unfold Final.group at eq; unfold warp at eq ru rv; omega)
  obtain ⟨_,_,_,_,hr⟩ := s.source
  exact store_unique hr s.act.work q.act.work s.act.touch.hit q.act.touch.hit

theorem put_put (s : Put D H pos u c r d a i x g)
    (q : Put D H pos v c r d e j y h) (path : Load.Evidence D H pos) :
    Encounter H a e (2*lastStat i x+1) (2*lastStat j y+1) := by
  obtain ⟨lo,hi⟩ := put_bounds s
  obtain ⟨left,right⟩ := put_bounds q
  have := s.half
  have := q.half
  have same : x = y := by omega
  subst y
  have cta := s.cta.trans q.cta.symm
  rcases lt_trichotomy i j with lt|rfl|gt
  · have := stat_strict lt x
    exact ahead (by omega) (write_then_next path s.act q.act s.role q.role s.turn q.turn
      s.half cta lt (stored_after_turn D v j x h))
  · exact ⟨fun bad => (lt_irrefl _ bad).elim,fun bad => (lt_irrefl _ bad).elim,
      fun _ => .inl (s.unique q)⟩
  have := stat_strict gt x
  exact behind (by omega) (write_then_next path q.act s.act q.role s.role q.turn s.turn
    q.half cta.symm gt (stored_after_turn D u i x g))

theorem put_fetch (s : Put D H pos u c r d a i x g)
    (q : Fetch D H pos v c r d e j y h) (path : Load.Evidence D H pos) :
    Encounter H a e (2*lastStat i x+1) (2*lastStat j y) := by
  obtain ⟨lo,hi⟩ := put_bounds s
  have := s.half
  have := q.lo
  have := q.hi
  have := q.half
  have same : x = y := by omega
  subst y
  obtain rfl : h=0 := by omega
  have cta := s.cta.trans q.cta.symm
  by_cases lt : i < j
  · have := stat_strict lt x
    exact ahead (by omega) (write_then_next path s.act q.act s.role q.role s.turn q.turn
      s.half cta lt (read_after_turn D v j x 0))
  have := stat_mono (le_of_not_gt lt) x
  exact behind (by omega) (read_then_write path q.act s.act q.role s.role q.turn s.turn
    s.half cta.symm (by omega))

theorem put_factor (s : Put D H pos u c r d a i x g)
    (q : Factor D H pos t c r d e j y h)
    (path : Load.Evidence D H pos) (root : Pairing D t c) :
    Encounter H a e (2*lastStat i x+1) (2*lastStat j y+1) := by
  obtain ⟨lo,hi⟩ := put_bounds s
  have := s.half
  have := q.lo
  have := q.hi
  have := q.chunk
  have same : x = y := by omega
  subst y
  have rank := s.cta.trans root.rank
  by_cases le : i ≤ j
  · have := stat_mono le x
    have := consumer_lower D t x le q.turn h
    exact ahead_read (by omega) q.reads (store_to_packed path root.toSelected s.act q.act
      rank (by omega) s.role s.turn s.axis s.half (by unfold site; omega))
  have lt := lt_of_not_ge le
  have := stat_strict lt x
  apply behind (by omega)
  have head := stat_header path root.toSelected s.act.active rank (by omega) s.role s.turn
    s.act.here (write_ready D u i x s.half)
  have work := q.act.work
  have plain := q.act.payload.1.1
  have early := consumer_older D t x lt q.chunk
  by_cases axis : x = 0
  · subst x
    exact head.used (product:=.kv t 0 82944 h false) path work plain (q.act.touch.cell D) early.le s.act
  obtain rfl : x = 1 := by have := s.axis; omega
  exact head.used (product:=.kv t 256 99328 h false) path work plain (q.act.touch.cell D) early.le s.act

theorem put_order (s : Put D H pos u c r d a i x g)
    (q : Item D H pos t c r d e n)
    (path : Load.Evidence D H pos) (root : Pairing D t c) :
    Encounter H a e (2*lastStat i x+1) n := by
  cases q with
  | matrix q =>
    rcases matrix_put q s path root with ⟨lt,edge⟩|⟨lt,edge⟩
    · exact behind (by omega) edge
    exact ahead (by omega) edge
  | factor q => exact put_factor s q path root
  | put q => exact put_put s q path
  | fetch q => exact put_fetch s q path
  | query q =>
    have := s.axis
    have := s.half
    have := put_bounds s
    have := q.lo
    have := q.hi
    omega
  | burst q =>
    have := s.axis
    have := s.half
    have := put_bounds s
    have lo := q.lo
    have hi := q.hi
    split_ifs at lo hi <;> omega

theorem encounter (path : Load.Evidence D H pos) (root : Pairing D t c)
    (s : Item D H pos t c r d a i) (q : Item D H pos t c r d e j) (wr : H.X.Writes a) :
    Encounter H a e i j := by
  cases s with
  | matrix s => exact matrix_order s q path root wr
  | put s => exact put_order s q path root
  | fetch s | query s | burst s | factor s => exact (s.act.payload.2.2 s.reads wr).elim

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.encounter
