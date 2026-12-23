import Proofs.Snapshot.Fp8Gemm.Inputs.Batch
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaRelease
import Proofs.Snapshot.Fp8Gemm.Iterations.Earlier

/-! # Mark a contribution by the issuing lane and its absolute loop index -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {x y : Actor} {n k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {ch : Channel} {z : Seat}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

structure Sender (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32) (r : Fin 4) (t : Thread ℓ) : Prop where
  cluster : InCluster ℓ u t
  atRank : ℓ.clusters.rank t.1 = r
  elected : won win t

include h in
theorem Sender.same {t' : Thread ℓ} (a : Sender u win r t) (b : Sender u win r t')
    {job : Client} (loader : job = .loader ∨ job = .mma)
    (one : View.assigned t job) (two : View.assigned t' job) : t = t' := by
  have cta : t.1 = t'.1 := by
    have eq := Clusters.cta_rank h.admits.tiles t.1.isLt t'.1.isLt (b.cluster.trans a.cluster.symm)
    rw [b.atRank,← a.atRank] at eq
    exact Fin.ext ((Clusters.cta_rank h.admits.tiles t.1.isLt t.1.isLt rfl).symm.trans eq)
  have warp : t.2.val/32 = t'.2.val/32 := by
    rcases loader with rfl|rfl
    · exact one.loader_warp.trans two.loader_warp.symm
    exact one.mma_warp.trans two.mma_warp.symm
  have eq := a.elected
  have eq' := b.elected
  simp only [won,beq_iff_eq,cta,warp] at eq eq'
  exact Prod.ext cta (Fin.ext (by omega))

inductive Paid (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32)
    (n : Nat) : Channel → Seat → E → Prop
  | arm {t : Thread ℓ} {k : Nat} {p : Fin 2} {e : E} (worker : Load.Worker v win t) (who : Sender u win (lead p) t)
      (visit : worker.At Load.Part.armAt n k) (pos : v.name e = .own t k 0 0) :
      Paid v u win n (.full p) .arm e
  | copy {t : Thread ℓ} {k : Nat} {p : Fin 2} {d : Input} {side : Fin 2} {e : E} (worker : Load.Worker v win t)
      (who : Sender u win (source p d side) t) (visit : worker.At (fun a => a.copy (ℓ.clusters.rank t.1) d) n k)
      (pos : v.name e = .unit t k (which p d side) 2) :
      Paid v u win n (.full p) (.copy d side) e
  | release {t : Thread ℓ} {k m : Nat} {p : Fin 2} {r : Fin 4} {e : E} (worker : Mma.Worker v win t) (who : Sender u win (lead p) t)
      (visit : worker.At 997 n k) (aim : (Iterations.returned (lead p))[m]? = some r.val) (pos : v.name e = .unit t k m 0) :
      Paid v u win n (.empty r) (.release p) e

theorem Paid.unique (a : Paid v u win n ch z e) (b : Paid v u win n ch z f) : e = f := by
  apply v.index.inj
  cases a with
  | arm w src hit pos =>
    cases b with
    | arm y issuer again pos' =>
      cases src.same (h:=h) issuer (.inl rfl) w.role y.role
      rw [pos,pos',hit.single again (fun im => ⟨_,im.arm⟩)]
  | copy w src hit pos =>
    cases b with
    | copy y issuer again pos' =>
      cases src.same (h:=h) issuer (.inl rfl) w.role y.role
      rw [pos,pos',hit.copy again]
  | release w src hit aim pos =>
    cases b with
    | release y issuer again aim' pos' =>
      cases src.same (h:=h) issuer (.inr rfl) w.role y.role
      rw [pos,pos',hit.unique again,Iterations.returned_inj aim aim']

theorem separate {t : Thread ℓ} {w : Load.Worker v win t} {d d' : Input}
    (one : d.sent R) (two : d'.sent R)
    (a : w.At (fun p => p.copy R d) n k) (b : w.At (fun p => p.copy R d') n k) : d = d' := by
  obtain ⟨_,p,_,hp⟩ := a
  obtain ⟨_,q,_,hq⟩ := b
  exact Load.Part.copy_inj one two (hp.pc.symm.trans hq.pc)

theorem Sender.sends {side : Fin 2} (a : Sender u win (source p d side) t) : d.sent R := by
  rw [a.atRank]; exact (Inputs.sends p d side).1

theorem Paid.label {z' : Seat} (a : Paid v u win n ch z e) (b : Paid v u win m ch z' e) :
    n = m ∧ z = z' := by
  cases a with
  | arm w src hit pos =>
    cases b with
    | arm y issuer again pos' =>
      cases pos.symm.trans pos'
      exact ⟨hit.index again,rfl⟩
    | copy _ _ _ pos' => cases pos.symm.trans pos'
  | copy w src hit pos =>
    cases b with
    | arm _ _ _ pos' => cases pos.symm.trans pos'
    | copy y issuer again pos' =>
      obtain ⟨rfl,rfl,_⟩ := Name.unit.inj (pos.symm.trans pos')
      obtain rfl := hit.index again
      obtain rfl := separate src.sends issuer.sends hit again
      rw [source_inj _ _ (Fin.ext (src.atRank.symm.trans issuer.atRank))]
      exact ⟨rfl,rfl⟩
  | release w src hit aim pos =>
    cases b with
    | release y issuer again aim' pos' =>
      cases pos.symm.trans pos'
      have same := src.atRank.symm.trans issuer.atRank
      simp only [lead] at same
      exact ⟨hit.index again,congrArg Seat.release (Fin.ext (by omega))⟩

end Lachesis.Gemm.Inputs
