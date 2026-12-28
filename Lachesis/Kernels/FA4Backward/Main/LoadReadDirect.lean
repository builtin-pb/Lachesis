import Kernels.FA4Backward.Main.LoadReadRaw

/-! # Receipts for the calling thread's own mbarrier accesses -/

namespace Lachesis.Backward.Main.Receipt
open Front Setup Exec

set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e : H.E} {j c p k : Nat} {u : Told}
  {arr : Word → Nat → Nat → H.E → Prop} {wait : Word → Nat → H.E → Prop}
  {sc : Scope} {wr : Wr} {odd : Bool}

private theorem local_cta {n : Nat} {x : Ev Place}
    (h : Active D t) (ev : H.X.ev e = .own t (t,n) k x) :
    H.X.ctaOf e = (1,block t) := by
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  rw [ctaOf_own ev,ct]
  exact Prod.ext h.launch rfl

theorem poll {rd : Rd} (h : Active D t) (kind : sc = .cta ∨ sc = .cluster)
    (later : (Cluster.pair D pos t 0).wait < pos t j)
    (hr : (H.runs t)[pos t j]? = some (pollRecord (sharedBytes (block t) p 8) sc odd u rd))
    (atEvent : AtIssue H t (pos t j) e)
    (acq : H.X.ev e = .own t (t,pos t j) 1
      (.acc ⟨sharedBytes (block t) p 8,.read (.strong rd sc) (.wait (.parity odd)) (u.own 1)⟩) →
      ∃ i, wait (.mb (block t) p) i e) :
    Receipt D H pos t j e (block t) p arr wait := by
  obtain ⟨k,m,x,hit,ev⟩ := atEvent.direct hr rfl
  have owner := local_cta h ev
  rcases k with _|_|k <;> cases m <;> simp [pollRecord] at hit
  all_goals
    subst x
    refine ⟨h,rfl,(fp_own ev).trans (Reduction.shared_map S _ _ 8),
      by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Reads,acc?,ev]; rfl,?_,.inl owner,
      ⟨_,_,_,ev,.inl rfl,later,by simp [tcgen05,ev]⟩,
      fun ne => False.elim (ne rfl),by simp [Writes,acc?,ev,Op.writes],?_⟩
    · rcases kind with rfl | rfl
      · exact .inl ⟨by rw [scope?,acc?,ev]; rfl,owner⟩
      exact .inr (by rw [scope?,acc?,ev]; rfl)
  · simp [blocks,acc?,ev,Op.blocks]
  exact fun _ => acq ev

theorem signal (h : Active D t) (anchor : c-c%2 = block t-block t%2)
    (kind : (sc = .cta ∧ block t = c) ∨ sc = .cluster)
    (later : (Cluster.pair D pos t 0).wait < pos t j)
    (hr : (H.runs t)[pos t j]? = some (signalRecord (sharedBytes c p 8) sc wr k u))
    (atEvent : AtIssue H t (pos t j) e)
    (label : H.X.ev e = .own t (t,pos t j) 0
        (.acc ⟨sharedBytes c p 8,
          .rmw (.strong (.relaxed,wr) sc) (.mb 1 k) (some .ret) (u.own 0)⟩) →
      ∃ i r, arr (.mb c p) i r e) :
    Receipt D H pos t j e c p arr wait := by
  obtain ⟨i,m,x,hit,ev⟩ := atEvent.direct hr rfl
  have owner := local_cta h ev
  cases i <;> cases m <;> simp [signalRecord] at hit
  subst x
  refine ⟨h,anchor,(fp_own ev).trans (Reduction.shared_map S _ _ 8),
    by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Reads,acc?,ev]; rfl,?_,.inr owner,
    ⟨_,_,_,ev,.inl rfl,later,by simp [tcgen05,ev]⟩,
    fun _ => by rw [Writes,acc?,ev]; rfl,fun _ => label ev,by simp [blocks,acc?,ev,Op.blocks]⟩
  rcases kind with ⟨rfl,rfl⟩ | rfl
  · exact .inl ⟨by rw [scope?,acc?,ev]; rfl,owner⟩
  exact .inr (by rw [scope?,acc?,ev]; rfl)

end Lachesis.Backward.Main.Receipt
#print axioms Lachesis.Backward.Main.Receipt.poll
#print axioms Lachesis.Backward.Main.Receipt.signal
