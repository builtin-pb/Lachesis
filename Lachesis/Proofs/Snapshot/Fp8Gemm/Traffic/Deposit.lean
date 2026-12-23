import Proofs.Snapshot.Fp8Gemm.View
import Proofs.Snapshot.Fp8Gemm.Traffic.Inbound
import Proofs.Snapshot.Shared.Project.Flight

/-!
# Physical data and credit of a retained transfer

A loader's event identifies its exact unit among the selected CTAs.
Even if the other CTAs have not issued yet, the complete-tx for
this unit reaches its pair leader with the whole box's byte count.
-/
namespace Lachesis.Gemm.Traffic
open Front Project Flow

variable {ℓ : KLaunch} {a b c : Nat} {A : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) A}
  {h : Host ℓ program a b c} {t : Thread ℓ} {i j k : Nat}
  {e : A} (v : View h runs G)

local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "S" => Trace.st (v.run t) i
local notation "E" => Prog.env (ℓ.prog program) t

theorem deposit {g dst src cs mb cm}
    (pos : v.name e = .unit t i k j)
    (site : program.body[(S).pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true)) :
    inboundPC (S).pc ∧ ∃ (d : Input) (n q : Nat) (unit : List (Access Loc Nat .unit)), n < 8 ∧ d.At (S).pc R ∧ cm.isSome = (d.mask R).isSome ∧
      (d.peers R)[k]? = some q ∧ (S).val E dst = some (base (mate R) (d.offset n)) ∧
      (S).val E src = some d.address ∧ (S).val E mb = some (base (R/2*2) (8*n)) ∧
      (∀ ⦃out : StepOut Loc⦄, (runs t)[i]? = some out → out.unit[k]? = some unit) ∧
      Flight G v.name t i k .bulkMb unit ∧
      Delivery E S cs (base (mate R) (d.offset n)) 8192 (d.tensor ℓ a b) [] unit
        (bytes (ℓ.clusters.cta t.1 (q/2*2)) (8*n) 8) (Input.payload ℓ t.1 q (d.offset n)) := by
  have live := v.index.record (e:=e) (t:=t) (i:=i) (by rw [pos]; rfl)
  have row := List.getElem?_eq_getElem live
  have run := v.index.emitted (v.run t) pos row site
  obtain ⟨pc,d,n,hi,sends,hd,hs,hb,mask,issues,_,contents⟩ := boxAt h (v.run t) (v.start t) live.le site run
  obtain ⟨u,_,unit,_,_,_,_,_,_,issued⟩ := v.index.unitAt pos row
  obtain ⟨q,kth,payment⟩ := contents k _ unit
  refine ⟨pc,d,n,q,u,hi,sends,mask,kth,hd,hs,hb,?_,v.index.flight v.units issued row unit issues,payment⟩
  intro out hr
  cases Option.some.inj (hr.symm.trans row)
  exact unit

end Lachesis.Gemm.Traffic
