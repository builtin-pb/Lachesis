import Proofs.FA4Clc.Output.History
import Proofs.FA4Clc.Output.Coverage
import Proofs.FA4Clc.Memory

/-! # Selecting the execution of a requested row -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)
open Lachesis.Float (bf16)
open FA4.Out (Values)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

private theorem Payload.shared_byte {n c : Nat} (lo : 284 ≤ n) (hi : n < 2332 ∨ 3072 ≤ n) :
    Payload ℓ d (FA4.shared c n) := by
  refine ⟨?_,?_,(by intro h; cases h),fun _ _ _ h => nomatch h⟩
  · rintro ⟨_,hit|⟨w,hit,s⟩⟩
    · simp [Mailbox.span,FA4.shared] at hit
      obtain ⟨_,_,_,_⟩ := hit; omega
    cases w with
    | bar => simp only [LocalWord.fp] at hit; split at hit <;> simp [FA4.shared] at hit
    | mb b =>
      have h := s b rfl
      simp [shared,offsets,counters] at h
      simp only [LocalWord.fp] at hit
      split at hit <;> simp [FA4.shared] at hit
      obtain ⟨_,_,_,_⟩ := hit
      rcases h with ⟨_,_,_⟩|_|_ <;> omega
  simp [groupStorage,GrantSlot.span,Mailbox.span,FA4.shared]
  intros; omega

theorem observe {i h b : Nat} {p : Out.Point} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : TileShape ℓ d) (hv : Values bf16 ℓ d) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (done : (ℓ.prog d).Complete runs)
    (hi : i < FA4.seqQ ℓ) (hp : Inside ℓ.grid p) (r : Out.query ℓ p = i/256)
    (head : Out.head ℓ p = h) (batch : Out.batch ℓ p = b) :
    ∃ (w : Work ℓ), ∃ u, ∃ (f : Profile ℓ runs) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)),
      AtRow w u i h b ∧ TileRun w f tape G := by
  obtain ⟨g,name,tape,f,win,v,index,checked,_,inj,hn,A,_,T,H,hist⟩ := observations hd hc hr he ha
  obtain ⟨c,start,u,hu,rfl⟩ := owner hd hc he done hist hp
  let w := Work.ofStream (ℓ:=ℓ) c (v c)
  have cell := Matrix.cells (v:=v) hd checked (block_of hd hc.admits) hc.cluster checked.ready.supports
    hr he ha A.delivery (fun c => (T.stats c).input.matrix)
  have classify {e l} := T.classify (e:=e) (l:=l) hd hc checked hr he inj hn A
  have heap {x k a} (ni : ¬G.IsInit x) (hm : G.IsMemOp x) (hx : G.In x (.heap k a)) :
      Out.Heap G name tape win v (.heap k a) x := classify (Payload.heap _ _ _ _) ni hm hx
  refine ⟨w,u,f,tape,⟨hu,hp,r.symm,head,batch,hi⟩,hd,hc,hs,hv,hr,
    (prefixes hd hc hr he ha).2.1,
    T.stats c,T.output c,fun _ _ => (cell _ _ _).2,⟨g,checked⟩,?_,⟨win,v,rfl,H,T.stores⟩,?_,?_,?_⟩
  · intro t ht
    apply H.prefer
    apply done.active_exit hr.2.2
    have eq : (ℓ.prog d).clu ((ℓ.prog d).cta t) = t.1.val := by
      simp [KLaunch.prog,KLaunch.clusters,hc.cluster,Clusters.clu]
    rw [eq,ht]
    exact start
  · intro r l x read h₁ hw h₂
    have init := Out.Heap.source T.stores hc heap read h₁ hw h₂
    exact ⟨init,Input.initial hc he read h₁ init h₂⟩
  · intro n x lo hi ni mem hit
    obtain ⟨a,eq,use⟩ := classify (Payload.shared_byte lo hi) ni mem hit
    obtain rfl : a = c := Fin.ext eq
    exact use
  intro x y k a nx wx hx ny wy hy
  rcases heap nx (.inr wx) hx with r|s
  · exact (r.no_write wx).elim
  rcases heap ny (.inr wy) hy with r|s'
  · exact (r.no_write wy).elim
  exact inj (s.writer.unique T.stores hd hc s'.writer)

#print axioms observe
end Lachesis.FA4Clc.Proof
