import Kernels.DeepSeekRouter.Cluster.Writers
import Kernels.DeepSeekRouter.Cluster.Classify

/-! # Overlapping cluster stores at global addresses are the same event

The event's name includes the position within a vector instruction.
This prevents any appeal to equality of labels as equality of events.
The walk need only cover visible stores. -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j k m l n val val' : Nat} {a b : H.E}
    {ls ls' : List Location} {sem sem' : Strength Wr}
    {V : Values A.ℓ} {weight : Nat → Nat}

theorem Seen.of_path {allow : Record → Prop} {events : Events}
    {P : H.Prefix t allow} (aligned : P.Aligned)
    (p : P.toTrack.Path 0 i events) (long : P.cut ≤ i) : Seen H t events := by
  intro e j k ls sem val ev
  have lt := aligned.seen ev
  refine ⟨P.recd j,?_,P.agree j lt⟩
  rcases (p.at_step (Nat.zero_le j) (lt.trans_le long)).2 with no|h
  · obtain ⟨a,hit⟩ := P.own aligned ev
    rw [no] at hit
    simp at hit
  · exact h

theorem Trace.origin {R : Trace t V weight} (ht : t.1.val = 1)
    (seen : Seen H t R.events)
    (ev : H.X.ev a = .own t (t,i) k (.acc ⟨ls,.write sem val⟩))
    (read : ownAt H.runs t i k l = some (.acc ⟨ls,.write sem val⟩))
    (gl : ∃ l, H.X.In a l ∧ H.X.space l = .global) :
    k = 0 ∧ sem = .weak ∧ ∃ x p, R.Origin i l x p val ∧ p < x.length A.ℓ ∧
      H.X.fp a = spanBytes A.ℓ x (x.width g * p) (x.width g) := by
  obtain ⟨r,step,hit⟩ := seen.hit ev read
  obtain ⟨hz,hs,h|h⟩ := R.classify H ht step hit
  · obtain ⟨x,p,src,rfl⟩ := h
    have lt := (src.bounds H ht).2.2.trans_le (written_le A.ℓ V x)
    exact ⟨hz,hs,x,p,src,lt,H.array_fp
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt) ev⟩
  · rcases h with ⟨_,⟨_,eq,_⟩|⟨_,_,eq,_⟩|⟨_,eq,_⟩⟩ <;>
      exact (global_ne_word ev gl eq).elim

theorem writes_eq (H : History g S A B) (V : Values A.ℓ) (weight : Nat → Nat)
    (ticket : Tickets A.ℓ V.expert V.ticket)
    (seen : ∀ t : S.Thread, t.1.val = 1 → ∃ R : Trace t V weight, Seen H t R.events)
    {a b : H.E} (ht : t.1.val = 1) (hu : u.1.val = 1)
    (ha : H.X.ev a = .own t (t,i) k (.acc ⟨ls,.write sem val⟩))
    (hb : H.X.ev b = .own u (u,j) m (.acc ⟨ls',.write sem' val'⟩))
    (gl : ∃ l, H.X.In a l ∧ H.X.space l = .global)
    (ov : H.X.Overlap a b) : a = b := by
  classical
  choose R h using seen
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,l,eq,an,ar⟩ := Prog.own_name hn ha
  obtain ⟨_,n,eq',bn,br⟩ := Prog.own_name hn hb
  cases (Prod.mk.inj eq).2
  cases (Prod.mk.inj eq').2
  obtain ⟨rfl,_,x,p,src,st,fa⟩ := Trace.origin ht (h t ht) ha ar gl
  obtain ⟨loc,la,lb⟩ := ov
  obtain ⟨rfl,_,y,q,dst,su,fb⟩ := Trace.origin hu (h u hu) hb br (global_of_span fa la lb)
  rw [Exec.In,fa] at la
  rw [Exec.In,fb] at lb
  obtain ⟨rfl,rfl⟩ := H.same_cell st su la lb
  obtain rfl := src.writer dst H ticket ht hu rfl
  obtain ⟨rfl,rfl⟩ := src.unique dst H.contract rfl
  exact inj (an.trans bn.symm)

end Lachesis.Router.Cluster

#print axioms Lachesis.Router.Cluster.writes_eq
