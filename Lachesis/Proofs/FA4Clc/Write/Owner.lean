import Proofs.FA4Clc.Output.Verified
import Proofs.FA4Clc.Input.Global
import Proofs.FA4Clc.Write.Step

/-!
# Which store can write a global byte?

For O the box coordinates recover the query, head, batch, half and
column group. For LSE an aligned element recovers the row, head and
batch, and hence the correction lane. A tile belongs to just one
started CTA at one position in its cancellation stream. At that
position a lane cannot issue the same output instruction twice.
-/

namespace Lachesis.FA4Clc.Proof.Out

open Front Flow Flow.Barriers
open FA4 (Thread mapAt lseAt seqQ Reaches)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {n n' pc k k' u u' : Nat} {p p' : Point} {l : Loc}

structure Visit (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Mailbox.Stream)
    (t : Thread ℓ) (n : Nat) (p : Point) (pc : Nat) : Prop where
  reached : n < (runs t).length
  seen : (spec t.2.val (choice (ℓ := ℓ) win t)).Observes ((ℓ.prog d).env t) ((tape t).st n)
  site : ((tape t).st n).pc = pc
  turn : stepAt tape win t n ≤ (v t.1).extra
  tile : point (ℓ := ℓ) v t (stepAt tape win t n) = p

variable (tr : Trace G tape win v)
include tr

theorem Visit.inside (h : Visit tape win v t n p pc) : Inside ℓ.grid p := by
  rw [←h.tile]
  exact tr.inside _ _ h.turn

theorem Visit.before (h : Visit tape win v t n p pc) (h' : Visit tape win v t n' p' pc)
    (lt : n < n') : stepAt tape win t n < stepAt tape win t n' := by
  obtain ⟨g,i,line,on_,look⟩ := h'.seen
  obtain ⟨srcs,read⟩ := Option.isSome_iff_exists.mp look
  have atN := List.getElem?_eq_getElem h'.reached
  obtain ⟨_,_,_,_,_,prior⟩ := tr.atStep t n' h'.reached.le ((tape t).step atN).fault line on_ read
  exact prior n lt (h.site.trans h'.site.symm) h.seen

variable (hd : decodeKernelText text = .ok d)
include hd

omit tr in
private theorem Visit.started (h : Visit tape win v t n p pc) (single : ℓ.cluster = (1,1,1)) :
    (ℓ.prog d).Started runs t.1.val := by
  refine ⟨t,by simp [KLaunch.prog,KLaunch.clusters,single,Clusters.clu],?_⟩
  intro nil
  have := h.reached
  simp [nil] at this

theorem Visit.same (h : Visit tape win v t n p pc) (h' : Visit tape win v t' n' p' pc)
    (eq : strip ℓ p = strip ℓ p') (lane : t.1 = t'.1 → t.2.val = t'.2.val) (single : ℓ.cluster = (1,1,1)) :
    t = t' ∧ n = n' := by
  rw [←h.tile,←h'.tile] at eq
  obtain ⟨cta,turn⟩ := tr.owner (h.started hd single) (h'.started hd single) h.turn h'.turn eq
  obtain rfl := Prod.ext cta (Fin.ext (lane cta))
  refine ⟨rfl,le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · exact fun lt => (h'.before tr h lt).ne turn.symm
  exact fun lt => (h.before tr h' lt).ne turn

omit hd tr in
inductive Writer (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Mailbox.Stream)
    (l : Loc) : Name (Thread ℓ) Loc → Prop where
  | scalar {t : Thread ℓ} {n p k}
      (visit : Visit tape win v t n p (6592+10*k)) (half : k < 2)
      (lane : 256 ≤ t.2.val ∧ t.2.val < 384)
      (valid : row ℓ p k (t.2.val%128) < seqQ ℓ)
      (byte : ∃ j < 4, ℓ.allocLoc 1 (lseAt ℓ (row ℓ p k (t.2.val%128)) (head ℓ p) (batch ℓ p)+j) = some l) :
      Writer tape win v l (.own t n 0 0)
  | tensor {t : Thread ℓ} {n p k u}
      (visit : Visit tape win v t n p (Output.storePC k u)) (half : k < 2)
      (lane : t.2.val/32 = 13 ∧ choice (ℓ := ℓ) win t)
      (byte : ∃ m ∈ mapAt ℓ d 8, ∃ ps, m.bytes (tile ℓ p k u) (base k u) = some ps ∧
        ∃ a z, (some a,z) ∈ ps ∧ ℓ.allocLoc 1 a = some l) :
      Writer tape win v l (.unit t n 0 1)

variable {x y : Name (Thread ℓ) Loc} (hc : Contract ℓ d)
include hc

omit hd in
theorem Writer.separate {e : E} (h : Writer tape win v l x)
    (read : FA4.Staging.Input d G e) (hit : G.In e l) : False := by
  cases h with
  | scalar visit _ _ valid byte =>
    obtain ⟨_,hh,hb,_⟩ := hc.bounds (visit.inside tr)
    obtain ⟨_,hj,loc⟩ := byte
    exact Input.lse hc read hit valid hh hb hj loc
  | tensor _ _ _ byte =>
    obtain ⟨m,hm,_,box,_,_,atB,loc⟩ := byte
    exact Input.output hc read hit hm ⟨_,_,_,_,box,atB,rfl⟩ loc

omit hd in
private theorem apart (h : Visit tape win v t n p pc)
    (valid : row ℓ p k (t.2.val%128) < seqQ ℓ)
    (scalar : ∃ j < 4, ℓ.allocLoc 1 (lseAt ℓ (row ℓ p k (t.2.val%128)) (head ℓ p) (batch ℓ p)+j) = some l)
    (tensor : ∃ m ∈ mapAt ℓ d 8, ∃ ps, m.bytes (tile ℓ p' k' u') (base k' u') = some ps ∧
      ∃ a z, (some a,z) ∈ ps ∧ ℓ.allocLoc 1 a = some l) : False := by
  obtain ⟨_,hh,hb,_⟩ := hc.bounds (h.inside tr)
  obtain ⟨j,hj,loc⟩ := scalar
  obtain ⟨m,hm,_,box,_,_,atB,loc'⟩ := tensor
  obtain rfl := allocLoc_inj loc loc'
  exact (hc.lse _ valid _ hh _ hb).2.2 8 (by simp) m hm j hj ⟨_,_,_,_,box,atB,rfl⟩

theorem Writer.unique (h : Writer tape win v l x) (h' : Writer tape win v l y) : x = y := by
  cases h <;> cases h'
  case scalar.scalar t n p k visit hk lane valid byte t' n' p' k' visit' hk' lane' valid' byte' =>
    obtain ⟨_,hj,loc⟩ := byte
    obtain ⟨_,hj',loc'⟩ := byte'
    have same := allocLoc_inj loc loc'
    have hp := visit.inside tr
    have hp' := visit'.inside tr
    obtain ⟨_,hh,hb,_⟩ := hc.bounds hp
    obtain ⟨_,hh',hb',_⟩ := hc.bounds hp'
    have := (hc.lse _ valid _ hh _ hb).1
    have := (hc.lse _ valid' _ hh' _ hb').1
    obtain ⟨hr,eh,eb⟩ := hc.lseDistinct _ valid _ hh _ hb _ valid' _ hh' _ hb' (by omega)
    unfold row at hr
    obtain rfl : k = k' := by omega
    obtain ⟨rfl,rfl⟩ := visit.same tr hd visit' (hc.equal hp hp' (by omega) eh eb) (by intro; omega) hc.cluster
    rfl
  case scalar.tensor _ _ _ _ visit _ _ valid byte _ _ _ _ _ _ _ _ byte' =>
    exact (apart tr hc visit valid byte byte').elim
  case tensor.scalar _ _ _ _ _ _ _ _ byte _ _ _ _ visit _ _ valid byte' =>
    exact (apart tr hc visit valid byte' byte).elim
  case tensor.tensor t n p k u visit hk lane byte t' n' p' k' u' visit' hk' lane' byte' =>
    obtain ⟨m,hm,_,box,_,_,atB,loc⟩ := byte
    obtain ⟨m',hm',_,box',_,_,atB',loc'⟩ := byte'
    obtain rfl := allocLoc_inj loc loc'
    obtain rfl : m = m' := Option.some.inj (Eq.trans hm.symm hm')
    obtain ⟨a,ha,shape⟩ := hc.maps 8 (by decide)
    obtain rfl : m = a := Option.some.inj (Eq.trans hm.symm ha)
    obtain ⟨eq,eh,eb,rfl,rfl⟩ := shape.o_parts hk hk' box box' atB atB'
    have stripEq := hc.equal (visit.inside tr) (visit'.inside tr) eq eh eb
    have lanes (cta : t.1 = t'.1) : t.2.val = t'.2.val := by
      simp only [choice,beq_iff_eq,cta] at lane lane'
      have same : t.2.val%32 = t'.2.val%32 := by rw [lane.2,lane'.2,lane.1,lane'.1]
      omega
    obtain ⟨rfl,rfl⟩ := visit.same tr hd visit' stripEq lanes hc.cluster
    rfl

#print axioms Writer.unique
end Lachesis.FA4Clc.Proof.Out
