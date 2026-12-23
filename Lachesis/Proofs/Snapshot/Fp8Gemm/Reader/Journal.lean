import Proofs.Snapshot.Fp8Gemm.Reader.Cover
import Proofs.Snapshot.Fp8Gemm.Scheduler.Locations

/-!
# One response history per participating lane

The query, load and proxy fence are at the same relative positions
for every lane. A scheduling lane takes one extra step before the
release fence. A history describes candidate positions in *one*
trace. Its final turn may or may not be present.
-/
namespace Lachesis.Gemm.Reader
open Front Project Flow Scheduler

structure Journal where
  last : Nat
  wake : Nat → Nat
  raw : Nat → Nat
  dest : Nat
  gap : Nat

namespace Journal

def read (w : Journal) (i : Nat) := w.wake i + 3
def proxy (w : Journal) (i : Nat) := w.wake i + 12
def release (w : Journal) (i : Nat) := w.wake i + w.gap
def ack (w : Journal) (i : Nat) := w.release i + 4

variable {e : Env Nat Loc} {rs : List (StepOut Loc)}
structure Receives (x : Trace e rs) (w : Journal) (r : Nat) : Prop where
  space : 12 < w.gap
  next : ∀ i ≤ w.last, w.ack i < w.wake (i+1)
  ok : ∀ i < w.last, (w.raw i).testBit 64
  failed : (w.raw w.last).testBit 64 = false
  complete : Exited e (x.st rs.length) → w.ack w.last < rs.length
  wait : ∀ i ≤ w.last, x.Says (w.wake i)
    (.wait .acquire .cta (base r (Scheduler.word 208 i)) (phase i))
  load : ∀ i ≤ w.last, x.Says (w.read i)
    (.load .weak (.sp .shared) 16 w.dest (base r (payload i)) (w.raw i))
  fence : ∀ i ≤ w.last, x.Says (w.proxy i) (.fence (.proxy (.sp .shared)))
  send : ∀ i ≤ w.last, x.Says (w.release i) (.fence (.restricted (.sharedCta true)))
  post : ∀ i ≤ w.last, x.Says (w.ack i) (arrive (localAt 224 i) 0)

def empty (p : Nat) : Journal := ⟨0,fun i => p+i*20,fun _ => 0,0,13⟩

theorem absent {p : Nat} (x : Trace e rs) (r : Nat) (late : rs.length < p)
    (more : ¬Exited e (x.st rs.length)) : (empty p).Receives x r := by
  refine ⟨Nat.lt_succ_self 12,?_,by intro; intros; contradiction,by simp [empty],fun h => (more h).elim,
    ?_,?_,?_,?_,?_⟩
  · simp [empty,ack,release]
  all_goals
    intro i _ _ atP
    have := (List.getElem?_eq_some_iff.mp atP).choose
    simp only [empty,ack,release,read,proxy] at this
    omega

def worker (d : Client) (n : Nat) (site : Nat → Nat)
    (values : Nat → Nat) : Journal :=
  ⟨n,fun i => site i + 5,values,(sites d).raw,13⟩

def delayToWait (l : Nat) := if (duty l).leads then 38 else 34

def controller (p l n : Nat) (v : Nat → Nat) : Journal :=
  ⟨n,fun i => pos p l i + delayToWait l,v,647,14⟩

theorem controller_ack (p l n i : Nat) (v : Nat → Nat) :
    (controller p l n v).ack i = pos p l i + Scheduler.delay l := by
  simp only [controller,ack,release,Scheduler.delay,delayToWait]
  split <;> omega

end Journal

open Journal
variable {ℓ : KLaunch} {u t p n l : Nat} {rs : List (StepOut Loc)}
  {d : Client} {x : Trace (ℓ.env program u t) rs}
  {head site v : Nat → Nat}
local notation "R" => ℓ.clusters.rank u

noncomputable def history (d : Client) (x : Trace (ℓ.env program u t) rs)
    (n : Nat) (site : Nat → Nat) :=
  worker d n site (fun i => answer d x (site i))

theorem Session.receives (s : Session d x p n head site) :
    (history d x n site).Receives x R := by
  refine ⟨Nat.lt_succ_self 12,?_,s.visits.earlier,s.visits.last,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have lo := (s.span hi).2
    have step := (s.visits.order (i+1)).1
    change site i+5+13+4 < site (i+1)+5
    omega
  · intro done
    have := s.terminal done
    change site n+5+13+4 < rs.length
    omega
  all_goals
    intro i hi
    simp only [history,worker,Journal.read,release,proxy,ack,Nat.add_assoc]
    apply (s.visits.run i hi).events.says
    unfold readAt
    cases (answer d x (site i)).testBit 64 <;> rfl

theorem scheduled (s : Schedule x p l n v) (root : R = 0)
    (entered : Exited (ℓ.env program u t) (x.st rs.length) → p ≤ rs.length) :
    (controller p l n v).Receives x R := by
  rw [root]
  refine ⟨by change 12 < 14; decide,?_,s.ok,s.failed,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [controller_ack]
    change _ < pos p l (i+1) + delayToWait l
    rw [pos_succ]
    unfold Scheduler.delay delayToWait Scheduler.span
    split <;> omega
  · intro done
    have bound := s.complete (entered done) done
    change (controller p l n v).ack n < rs.length
    rw [controller_ack]
    rw [pos_succ] at bound
    unfold Scheduler.span at bound
    unfold Scheduler.delay
    split <;> split at bound <;> omega
  all_goals
    intro i hi
    simp only [controller,Journal.read,release,proxy,ack,Nat.add_assoc]
    apply (s.visits i hi).says
    unfold Scheduler.round delayToWait
    cases duty l <;> cases (v i).testBit 64 <;> rfl

end Lachesis.Gemm.Reader
