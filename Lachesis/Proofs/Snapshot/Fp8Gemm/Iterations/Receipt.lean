import Proofs.Snapshot.Fp8Gemm.Iterations.Classify
import Proofs.Snapshot.Fp8Gemm.Iterations.Location

/-! # Every retained copy goes through an empty-slot acquisition for its absolute turn -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {n i j k : Nat}

open Prologue
namespace Load

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32} {p : Part}
local notation "W" => won win t

local notation "S" => Trace.st X k

open Traffic
variable {d : Input}

variable {m : Nat} {e : E}

theorem Worker.delivery {g dst src cs mb cm} (w : Worker v win t)
    (pos : v.name e = .unit t k m j)
    (site : program.body[(S).pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true)) :
    ∃ (d : Input) (n q : Nat) (unit : List (Access Loc Nat .unit)),
      w.At (fun p => p.copy R d) n k ∧ W ∧ d.sent R ∧
      (d.peers R)[m]? = some q ∧ (S).val Eₜ dst = some (base (mate R) (d.offset (n%8))) ∧
      (S).val Eₜ src = some d.address ∧ (S).val Eₜ mb = some (base (R/2*2) (8*(n%8))) ∧
      (∀ ⦃out : StepOut Loc⦄, (runs t)[k]? = some out → out.unit[m]? = some unit) ∧
      Flight G v.name t k m .bulkMb unit ∧
      Delivery Eₜ S cs (base (mate R) (d.offset (n%8))) 8192 (d.tensor ℓ a b) [] unit
        (bytes (ℓ.clusters.cta t.1 (q/2*2)) (8*(n%8)) 8) (Input.payload ℓ t.1 q (d.offset (n%8))) := by
  obtain ⟨pc,d,r,q,unit,_,at_,_,kth,hd,hs,hb,actual,flight,box⟩ := deposit v pos site
  have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
  have row := List.getElem?_eq_getElem live
  obtain ⟨_,_,present,_⟩ := v.index.unitAt pos row
  have ne : (runs t)[k] ≠ ⟨[],[]⟩ := by intro bad; rw [bad] at present; simp at present
  have on : marked (S).pc := by unfold inboundPC at pc; unfold marked; omega
  obtain ⟨enter,_⟩ := route v (d:=.loader) (show 410 ≤ (S).pc by unfold marked at on; omega)
    (show (S).pc ≤ 643 by unfold marked at on; omega) row ne
  obtain ⟨n,bnd,inside,p,im⟩ := w.visit enter live.le on
  obtain ⟨lo,hi⟩ := im.range inside live.le
  obtain ⟨whereAt,rfl⟩ := Part.kind at_ lo hi site
  have hit : (X).Occurs (w.span n) (p.copy R d) k := ⟨inside.1,inside.2,live.le,whereAt⟩
  obtain ⟨yes,signal⟩ := im.signal hit
  have paired := Option.some.inj (hb.symm.trans signal)
  have eq : r = n % 8 := by unfold base at paired; omega
  subst r
  exact ⟨d,n,q,unit,⟨bnd,p,im,hit⟩,yes,at_.sent,kth,hd,hs,hb,actual,flight,box⟩

theorem Worker.At.before {w : Worker v win t} (a : w.At (fun p => p.copy R d) n k)
    (pos : v.name e = .unit t k m j) :
    ∃ q i, w.At Part.waitAt n i ∧ v.name q = .own t i 1 0 ∧ G.Before q e := by
  obtain ⟨i,lt,wait,hr⟩ := a.acquired (fun p => lt_trans (by cases p <;> decide) (p.copy_within R d).1)
  have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
  obtain ⟨q,atQ,order⟩ := v.index.wait_before (v.index.heldUnit X pos) live lt hr
  exact ⟨q,i,wait,atQ,order⟩

end Load

end Lachesis.Gemm.Iterations
