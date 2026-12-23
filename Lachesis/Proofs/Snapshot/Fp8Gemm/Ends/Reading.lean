import Proofs.Snapshot.Fp8Gemm.Ends.Sharing
import Proofs.Snapshot.Fp8Gemm.Cells.Settled

/-! # The multiplies use the other CTA's operands and cells while it lives, and the grant is known to it -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Traffic Reader Iterations Prologue
open Inputs (group lead Sender)

set_option maxRecDepth 64000

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {home j i k : Nat} {t : Thread ℓ} {f y : E} {win : Nat → Nat → Fin 32} {r : Fin 4} {op : AsyncOp}
local notation "T" => place h u

theorem committer_sender : Sender u win (lead (group r)) (T (Accum.committer u win (group r))) := by
  refine ⟨local_to h u _,Gemm.place_rank h u _,?_⟩
  simp only [won,beq_iff_eq,place_lane,place_warp]
  rfl

include D

/-- What the elected lane of a leading MMA warp issues in its loop before a commit comes before a wait of each CTA of its pair. -/
theorem Done.worked (team : Accum.Team v u win) (sent : Sender u win (lead (group r)) t) (role : View.assigned t .mma)
    (hf : G.ev f = .own t (t,k) i (.issue op)) (kind : op.committed) (lo : v.head t 0 ≤ k) (hi : k < v.head t ((v.book t).last+1))
    (pc : ((v.run t).st k).pc < 1013) (issued : G.issueOf y = some f) (data : G.obj y = false) (one : ¬(G.Reads y ∧ G.Writes y)) :
    Seen G (ℓ.clusters.cta u r) y := by
  obtain rfl : t = T (Accum.committer u win (group r)) := sent.same (h := h) committer_sender (.inr rfl) role (Accum.role_mma rfl)
  obtain ⟨_,_,_,_,eq,_,row,_⟩ := Output.located_own v.index.atName hf
  cases eq
  exact D.multiplied team (D.peers sent.cluster (by rintro no; rw [no] at row; simp at row)) r hf kind lo hi pc issued data one

/-- **What reads a shared byte reads its CTA's own, or comes before a wait of its CTA.** -/
theorem Done.read (teams : ∀ u, Accum.Team v u win) (rd : G.Reads y) (pure : ¬G.Writes y) (at_ : G.In y (octet home j)) :
    G.originCta y = home ∨ Seen G home y := by
  by_cases th : G.IsThread y
  · obtain ⟨t,i,o,pos,row,hit⟩ := Inspects.record v.index.atName rd th at_ pure
    obtain ⟨rfl,_⟩ := examines h (v.run t) (v.start t) hit row
    obtain ⟨t',rec,k,x,hy⟩ := th
    obtain ⟨i',_,_,_,rfl,pos',_⟩ := Output.located_own v.index.atName hy
    rw [pos'] at pos
    cases pos
    left
    rw [Exec.originCta,hy]
    exact v.cta_own hy
  rcases Output.unit_reader v D.real (fun u => (teams u).toWorkers) rd th pure at_ with ⟨t,i,s,rfl,_,_,sh⟩|⟨u,B,n,o,used,eq⟩
  · obtain ⟨f,_,_,hy,hf,_⟩ := sh.ev
    left
    rw [Exec.originCta,hy]
    exact v.cta_own hf
  have eq : home = ℓ.clusters.cta u B.receiver := ((Prod.mk.inj (Option.some.inj (Loc.byte.inj eq).2.1)).1).symm
  obtain ⟨t,w,pc,k,i,m,f,op,_,_,src,_,small,hit,_,hf,kind,hy,_⟩ := used.use
  have closed : v.head t ((v.book t).last+1) ≤ (runs t).length := by
    obtain ⟨x,rfl⟩ := place_covers h src.cluster
    refine D.closed w.role ?_
    obtain ⟨_,_,_,_,eq,_,row,_⟩ := Output.located_own v.index.atName hf
    cases eq
    rintro no; rw [no] at row; simp at row
  obtain ⟨low,_,near,_⟩ := Segments.row w.track _ (Nat.zero_le _) hit.bound
  exact .inr (eq ▸ D.worked (teams u) src w.role hf kind (low.trans hit.lo) (hit.hi.trans_lt (near (by omega))) (by rw [hit.pc]; omega)
    (by rw [Exec.issueOf,hy]) (by rw [Exec.obj,Exec.acc?,hy]; rfl) fun both => pure both.2)

end Lachesis.Gemm.Ends
