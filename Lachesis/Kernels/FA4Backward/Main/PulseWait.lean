import Kernels.FA4Backward.Main.LoadReadFloor
import Kernels.FA4Backward.Ring.Exchange

/-! # Tests on the fifteen internal counters

A phase label carries an increasing sequence of earlier tests, one
per positive phase through this one. To use it in a prefix we need
only the last instruction. Its predecessors are already present.
The initial empty test has label zero and requires no predecessors. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

def offsets := [64,72,80,88,96,104,112,120,144,152,296,328,336,344,352]

def poll (t : S.Thread) (p m : Nat) :=
  Act.poll (sharedBytes (block t) p 8) .cluster (m%2 == 0) (pollOrder p)

structure Series (D : Setup S) (t : S.Thread) (p : Nat) (f : Nat → Nat) (m : Nat) : Prop where
  hit : (Main.actions D t)[f m]? = some (poll t p m)
  earlier : ∀ j, 0 < j → j < m →
    (Main.actions D t)[f j]? = some (poll t p j) ∧ f j < f m
  ordered : ∀ i j, 0 < i → i < j → j < m → f i < f j

variable {f : Nat → Nat}

theorem Series.prev (h : Series D t p f (j+2)) : Series D t p f (j+1) := by
  refine ⟨(h.earlier _ (by omega) (by omega)).1,?_,?_⟩
  · intro i lo lt
    exact ⟨(h.earlier i lo (by omega)).1,h.ordered i _ lo lt (by omega)⟩
  exact fun _ _ a b _ => h.ordered _ _ a b (by omega)

def Wait (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (w : Word) (m : Nat) (q : H.E) : Prop :=
  ∃ t p f v, Active D t ∧ p ∈ offsets ∧ Series D t p f m ∧ w = .mb (block t) p ∧
    H.X.ev q = .own t (t,pos t (f m)) 1
      (.acc ⟨sharedBytes (block t) p 8,
        .read (.strong (pollOrder p) .cluster) (.wait (.parity (m%2 == 0))) v⟩)

theorem Wait.words (h : Wait D H pos w m q) : ∃ c p, w = .mb c p ∧ p ∈ offsets := by
  obtain ⟨_,_,_,_,_,port,_,eq,_⟩ := h
  exact ⟨_,_,eq,port⟩

theorem Wait.blocking (h : Wait D H pos w m q) :
    Ring.Blocking H.X q (.parity (m%2 == 0)) := by
  obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := h
  exact ⟨_,_,_,_,_,_,_,ev⟩

theorem Wait.bytes (h : Wait D H pos w m q) : H.X.fp q = w.bytes := by
  obtain ⟨_,_,_,_,_,_,_,rfl,ev⟩ := h
  exact (fp_own ev).trans (Reduction.shared_map S _ _ 8)

theorem Series.prior (s : Series D t p f m) (h : Active D t) (port : p ∈ offsets)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    {x} (present : H.X.ev q = .own t (t,n) k x) (lt : pos t (f m) < n) :
    ∃ r, Wait D H pos (.mb (block t) p) m r ∧ H.X.po r q := by
  obtain ⟨_,_,hr,form,_⟩ := emb.prior (i:=n) ⟨q,k,x,present⟩ lt s.hit
  obtain ⟨u,rfl⟩ := form.1.1
  obtain ⟨a,ev⟩ := H.earlier present (n:=1) (j:=0)
    (z:=.acc ⟨sharedBytes (block t) p 8,
       .read (.strong (pollOrder p) .cluster) (.wait (.parity (m%2 == 0))) (u.own 1)⟩)
    (.inl lt) (by rw [ownAt,hr]; rfl)
  exact ⟨a,⟨t,p,f,u.own 1,h,port,s,rfl,ev⟩,H.po ev present (.inl lt)⟩

theorem Wait.floor (h : Wait D H pos w (j+2) q)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t)) :
    ∃ r, Wait D H pos w (j+1) r ∧ H.X.po r q := by
  obtain ⟨t,p,f,v,ht,port,s,rfl,ev⟩ := h
  exact s.prev.prior ht port (emb ht) ev ((emb ht).mono
    (s.earlier (j+1) (by omega) (by omega)).2)

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Wait.floor
