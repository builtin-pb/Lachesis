import Kernels.SpeculativeTree.FineStallSource
import Kernels.SpeculativeTree.FineStallTicks

/-! # Recover the last posted meeting at a stall -/

namespace Lachesis.SpeculativeTree.Stall.Schedule
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {σ : Stall S n calls} {t : S.Thread}
  {i j m k N last cut : Nat} {r : Record} {f : Nat → Bool}
  {allow : Record → Prop} {T : Track (S.prog.env t) allow}
  (q : Schedule σ.H t T N last cut f)

include q

private theorem previous (hi : i ≤ cut) {e : σ.H.E} {y}
    (he : σ.H.X.ev e = .own t (t,i) k y) :
    (∀ j < (T.state i).meets, σ.Offered t j) ∧
      ∀ p < ticks f (T.state i).meets, σ.Arrived t p := by
  constructor
  · intro j hj
    obtain ⟨b,hb,h⟩ := q.past (hi.trans q.le) hj
    exact h.arrive (q.agree b (hb.trans_le hi)) (fun {_ _} => σ.H.earlier he (.inl hb))
  intro p hp
  rw [← q.count hi] at hp
  obtain ⟨b,hb,⟨pc,m,v,hr⟩,ord⟩ := σ.H.barIndex_before t hp
  exact ⟨b,m,pc,v,hr,fun {_ _} => σ.H.earlier he (.inl hb),ord⟩

private theorem complete (done : σ.Finished t) : σ.Position t N N f := by
  obtain ⟨key,k,e,he⟩ := done
  obtain ⟨i,rfl,hr,_,rfl,_⟩ := σ.H.exit_pos he
  have hi := q.finish e i he
  have h := q.previous hi.le he
  rw [q.exit hi hr] at h
  exact ⟨fun j _ => h.1 j,h.2,.inl ⟨rfl,_,_,_,he⟩⟩

theorem position (seen : σ.Finished t ∨ ∃ b, σ.Waiting t b) : ∃ m, σ.Position t m N f := by
  rcases seen with done|⟨b,w⟩
  · exact ⟨N,q.complete done⟩
  obtain ⟨_,i,e,μ,m,o,v,he,post,wait⟩ := σ.pending_offer w
  obtain ⟨hi,lt,⟨a,plan⟩,bar⟩ := q.align e i _ _ _ he
  obtain ⟨_,path⟩ := q.route
  obtain ⟨hm,s⟩ := q.now lt plan
  have num := Meet.ordinal path lt plan
  have fullmask : μ = full := by
    unfold EventAt at s
    split at s
    · obtain ⟨_,_,eq⟩ := s
      rw [eq] at plan
      obtain ⟨st,hs,ha⟩ := plan.mem
      simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> simp [History.meet] at ha
      exact ha.1.1
    obtain ⟨_,_,_,eq⟩ := s
    rw [eq] at plan
    obtain ⟨st,hs,ha⟩ := plan.mem
    simp [Dispatch.ballot,Dispatch.rendezvous] at hs
    rcases hs with rfl|rfl <;> simp [History.meet] at ha
    exact ha.1.1
  have prev := q.previous hi he
  refine ⟨(T.state i).meets,?_,prev.2,.inr ⟨hm,?_⟩⟩
  · intro j hj _
    rcases hj.eq_or_lt with rfl|h
    · rw [num]
      exact post fullmask
    exact prev.1 j h
  rcases wait with w|⟨hb,w⟩
  · left
    rw [num]
    exact w fullmask
  right
  rw [q.count hi] at w
  exact ⟨(s.barrier (q.agree _ (bar hb))).mp hb,w⟩

end Lachesis.SpeculativeTree.Stall.Schedule
