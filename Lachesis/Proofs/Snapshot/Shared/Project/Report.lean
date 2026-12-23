import Proofs.Snapshot.Shared.Project.Effects
import Proofs.Snapshot.Shared.Project.Calculate

/-!
# Observed instructions as requests

The promised record follows from the observed operands and local
legality. An enabled instruction cannot take a failed-step escape.
-/
namespace Lachesis.Project.Trace
open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {j : Nat} {ins : Instr Nat} {op : Request Nat}
    {ρ : Valuation} {u : Bank}

private theorem nil {s : State} : Holds (fun _ => 0) ∅ s := by
  intro d v h
  simp at h

theorem present (start : x.st 0 = e.start) (le : j ≤ rs.length)
    (site : e.code[(x.st j).pc]? = some (none,ins)) (plain : ins.mask = none)
    (can : Request.Responds e ρ (x.st j) ins op u) (silent : ∀ s, op.Return s) :
    Ready e (x.st j) ∧ x.Says j op := by
  have good := x.unfaulted start le site plain
  have ready : Ready e (x.st j) := Can.valid site rfl good can.1
  exact ⟨ready,fun _ row =>
    ⟨(can.2 _ _ (took site rfl good (ready.valid (x.step row)))).1,silent _⟩⟩

theorem atFence {f : Fence}
    (start : x.st 0 = e.start) (le : j ≤ rs.length)
    (site : e.code[(x.st j).pc]? = some (none,.fence f)) :
    Ready e (x.st j) ∧ x.Says j (.fence f) := by
  have good := x.unfaulted start le site rfl
  have ready : Ready e (x.st j) := Can.valid site rfl good
    ⟨(),⟨[[.fence f]],[]⟩,(x.st j).adv,rfl⟩
  refine ⟨ready,?_⟩
  intro r row
  obtain ⟨⟨⟩,step⟩ := took site rfl good (ready.valid (x.step row))
  have eq : (⟨[[.fence f]],[]⟩,(x.st j).adv) = (r,x.st (j+1)) := Option.some.inj step
  exact ⟨(congrArg Prod.fst eq).symm,trivial⟩

theorem atWait {o : Rd} {c : Scope} {d addr n : Nat} {a q hint : Src Nat} {y : Nat}
    (start : x.st 0 = e.start) (le : j ≤ rs.length)
    (site : e.code[(x.st j).pc]? = some (none,.waitLoop o c d a .parity q [] d false (some hint)))
    (args : [a,q,hint].mapM ((x.st j).val e) = some [addr,n,y])
    (mem : ∃ l, e.mbar (.sp .shared) addr = some l) :
    Ready e (x.st j) ∧ x.Says j (.wait o c addr n) := by
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at args
  obtain ⟨_,ha,_,⟨_,hq,_,⟨_,hy,_,rfl,rfl⟩,rfl⟩,eq⟩ := args
  cases eq
  exact present start le site rfl (Request.waiting nil ha hq hy mem) fun _ => trivial

theorem atArrival {o : Strength (Rd × Wr)} {sp : Win} {d addr n tx : Nat} {a q k : Src Nat}
    (start : x.st 0 = e.start) (le : j ≤ rs.length)
    (site : e.code[(x.st j).pc]? = some (none,.arrive o sp d a q k))
    (args : [a,q,k].mapM ((x.st j).val e) = some [addr,n,tx])
    (legal : Request.Legal e (.arrive o sp addr n tx)) :
    Ready e (x.st j) ∧ x.Says j (.arrive o sp addr n tx) := by
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at args
  obtain ⟨_,ha,_,⟨_,hq,_,⟨_,hk,_,rfl,rfl⟩,rfl⟩,eq⟩ := args
  cases eq
  exact present start le site rfl (Request.arrival nil ha hq hk legal) fun _ => trivial

end Lachesis.Project.Trace
