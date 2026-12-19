import Mathlib.Data.Fintype.Prod
import Proofs.FA4Clc.Output.Statement
import Proofs.FA4Clc.Write.Launch
import Proofs.Kit.Barriers.Close

/-!
# Every logical tile is visited

On the full grid the scheduler's three divisions give a permutation.
A cluster that never starts is accounted for by its cancelling request.
That request's index selects the very next tile of the winning stream.
-/

namespace Lachesis.FA4Clc

open Front Flow.Barriers.Mailbox
open Proof.Out (query head batch strip Point flat)
open FA4 (Thread seqQ)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {i h b : Nat}

theorem Shape.covers (hs : Shape ℓ d) (hc : Contract ℓ d) (hi : i < seqQ ℓ)
    (hh : h < heads ℓ) (hb : b < batches ℓ) :
    ∃ p : Point, Inside ℓ.grid p ∧ query ℓ p = i/256 ∧ head ℓ p = h ∧ batch ℓ p = b := by
  let p := fun c : Fin ℓ.nctas => pos ℓ.grid c.val
  have hp (c) : Inside ℓ.grid (p c) := (inside_pos c.isLt).1
  let locate : Fin ℓ.nctas → Fin (blocks ℓ) × Fin (heads ℓ) × Fin (batches ℓ) := fun c =>
    ⟨⟨query ℓ (p c),by have := (hc.range (hp c)).1; unfold query; omega⟩,
      ⟨head ℓ (p c),(hc.bounds (hp c)).2.1⟩,⟨batch ℓ (p c),(hc.bounds (hp c)).2.2.1⟩⟩
  have flat' (c) : flat ℓ (p c) = c.val := by
    unfold flat
    rw [← hs.grid.1,← hs.grid.2]
    exact linearIndex_pos _ _
  have inj : Function.Injective locate := by
    intro c c' e
    have e₀ := congrArg (fun x => x.1.val) e
    have e₁ := congrArg (fun x => x.2.1.val) e
    have e₂ := congrArg (fun x => x.2.2.val) e
    have eq := dec_inj hc.positive.1 (hc.equal (hp c) (hp c') e₀ e₁ e₂)
    rw [flat',flat'] at eq
    exact Fin.ext eq
  have all := (Fintype.bijective_iff_injective_and_card locate).mpr ⟨inj,by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin]
    simp [KLaunch.nctas,PTX.vol,batches,hs.grid.1,hs.grid.2,Nat.mul_assoc]⟩
  obtain ⟨c,e⟩ := all.2 (⟨i/256,by have := hs.queryBlocks; omega⟩,⟨h,hh⟩,⟨b,hb⟩)
  exact ⟨p c,hp c,congrArg (fun x => x.1.val) e,
    congrArg (fun x => x.2.1.val) e,congrArg (fun x => x.2.2.val) e⟩

private theorem first_pc (hd : decodeKernelText text = .ok d) : d.body[0]?.isSome := by
  have ok : (decodeKernelText text).toOption.map (fun d => d.body[0]?.isSome) = some true := by
    native_decide
  exact FA4.of_decode ok hd

theorem owner (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (he : (ℓ.prog d).Executes runs G) (done : (ℓ.prog d).Complete runs)
    {v : Fin ℓ.nctas → Stream} {index}
    (hist : ∀ c, History G index c (v c)) {p : Point} (hp : Inside ℓ.grid p) :
    ∃ c : Fin ℓ.nctas, (ℓ.prog d).Started runs c.val ∧
      ∃ m ≤ (v c).extra, (v c).tile (ℓ := ℓ) c m = p := by
  let j : Fin ℓ.nctas := ⟨linearIndex ℓ.grid p,hp.linear.1⟩
  have red (t : Thread ℓ) : (ℓ.prog d).clu ((ℓ.prog d).cta t) = t.1.val := by
    simp [KLaunch.prog,KLaunch.clusters,hc.cluster,Clusters.clu]
  let t : Thread ℓ := (j,⟨0,by simp [KLaunch.nthreads,block_of hd hc.admits,PTX.vol]⟩)
  obtain ⟨s,run,exit|⟨u,n,r,k,issue,yes⟩⟩ := done t
  · refine ⟨j,⟨t,red t,?_⟩,0,Nat.zero_le _,hp.linear.2⟩
    intro nil
    rw [nil] at run
    cases run
    have h := first_pc hd
    change d.body[0]? = none at exit
    simp [exit] at h
  rw [red] at yes
  obtain ⟨e,ev⟩ := he.own_event issue
  have started := he.started ev
  rw [red] at started
  let m := index u (u,n)
  have req : G.Request index u.1.val m e := by
    obtain ⟨_,_,_,_,_,ct,cl,-⟩ := he
    exact ⟨_,_,_,_,ev,by rw [ct,cl]; exact red u,rfl⟩
  have eq := (hist u.1).2.2 req ev
  have ok : r.testBit clcSuccess := by
    change clcAnswer (ℓ.clusters) r = some (some _) at yes
    cases hz : r.testBit clcSuccess
    · simp [clcAnswer,hz] at yes
    rfl
  refine ⟨u.1,started,m+1,((v u.1).more m).mp (by rw [eq]; exact ok),?_⟩
  rw [Stream.tile,eq]
  obtain ⟨hin,hidx⟩ := answer_inside (K := ℓ.clusters) yes
  exact hin.linear.2.symm.trans ((congrArg (pos ℓ.grid) hidx).trans hp.linear.2)

#print axioms Shape.covers
#print axioms owner

end Lachesis.FA4Clc
