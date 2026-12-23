import Proofs.Snapshot.Fp8Gemm.Ends.Drain
import Proofs.Snapshot.Fp8Gemm.Shared.Inputs

/-! # The leader's last commit tells the follower of everything before it

After its last visit's multiplies, the elected lane of a pair's leading MMA warp commits to both CTAs of the pair, and
the epilogue of each waits for that commit. So what that lane issued or waited for before comes before a wait in either
CTA: the multiplies on the other CTA's operands and cells, and, through the lane's waits, the tiles loaded there. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Reader Iterations Prologue Inputs

set_option maxRecDepth 64000

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {x : Actor} {j k n : Nat} {t : Thread ℓ} {f g q y : E} {win : Nat → Nat → Fin 32}
  {r : Fin 4} {s : Fin 8} {z : Seat} {ev : Ev Loc} {op : AsyncOp}
local notation "T" => place h u
include D

/-- The last commit of pair `p`, as the CTA of rank `r` sees it. -/
theorem Done.final (team : Accum.Team v u win) (some : ∀ x, runs (T x) ≠ []) (r : Fin 4) :
    let t := T (Accum.committer u win (group r))
    ∃ K g y, G.ev g = .own t (t,K) 0 (.issue .commit) ∧ G.issueOf y = Option.some g ∧ Seen G (ℓ.clusters.cta u r) y ∧
      ∀ j, v.head t 0 ≤ j → j < v.head t ((v.book t).last+1) → ((v.run t).st j).pc < 1013 → j < K := by
  intro t
  have out : View.assigned (T ((r,4),0)) .output := Accum.role_output le_rfl
  have role : View.assigned t .mma := Accum.role_mma rfl
  have same : (v.book t).last = (v.book (T ((r,4),0))).last := D.even role (.inr (.inr out)) (some _)
  obtain ⟨k,live,at_⟩ := D.crossed out (some _) le_rfl (Accum.crosses_wait out le_rfl) (by decide)
  obtain ⟨q,z,pos,hq⟩ := D.polled live (Accum.full_poll out at_)
  generalize hl : (v.book (T ((r,4),0))).last = last at at_ same
  rw [← Accum.unturn last] at at_
  obtain ⟨le,all⟩ := (Accum.matched team).acquired (.full (x := ((r,4),0)) rfl le_rfl at_ pos)
  obtain ⟨y,post,_⟩ := all (last/4) (by omega) _ (Finset.mem_singleton_self _)
  obtain ⟨work,votes⟩ := Accum.worker team (x := Accum.committer u win (group r)) rfl
  have seen := D.ring team post (some _) (local_to h u ((r,4),0))
  cases post.2 with
  | @full _ _ _ _ K _ atY zero posY =>
    obtain ⟨_,_,g,z,_,issue,evy⟩ := Accum.full_event (w := work) votes atY posY
    refine ⟨K,g,y,issue,by rw [Exec.issueOf,evy],seen,fun j lo hi pc => ?_⟩
    by_contra! late
    rw [Accum.unturn,← same] at atY
    rcases late.eq_or_lt with eq|lt
    · rw [← eq,atY.pc] at pc; omega
    have closed := D.closed role (some _)
    have := View.At.past Accum.once.2.1 role le_rfl atY.lo lt hi (hi.le.trans closed) atY.pc.ge
    omega

/-- What that lane issued before a multiply's commit is done by then. -/
theorem Done.multiplied (team : Accum.Team v u win) (some : ∀ x, runs (T x) ≠ []) (r : Fin 4)
    (hg : G.ev f = .own (T (Accum.committer u win (group r))) (T (Accum.committer u win (group r)),j) k (.issue op)) (kind : op.committed)
    (lo : v.head (T (Accum.committer u win (group r))) 0 ≤ j)
    (hi : j < v.head (T (Accum.committer u win (group r))) ((v.book (T (Accum.committer u win (group r)))).last+1))
    (pc : ((v.run (T (Accum.committer u win (group r)))).st j).pc < 1013) (issued : G.issueOf y = Option.some f) (data : G.obj y = false)
    (one : ¬(G.Reads y ∧ G.Writes y)) : Seen G (ℓ.clusters.cta u r) y := by
  obtain ⟨K,g,s,issue,of,seen,before⟩ := D.final team some r
  have lt := before j lo hi pc
  have done := (show G.Issued y f op from ⟨issued,by rw [Exec.asyncOp,hg]⟩).reported data kind
    (v.index.part.events.order hg issue (.inl lt)) (by rw [Exec.asyncOp,issue]) of
  exact seen.of (.single (.inl (.inr (.inr (.inl ⟨done,one⟩)))))

/-- What that lane waited for before its last commit comes before it. -/
theorem Done.relayed (team : Accum.Team v u win) (some : ∀ x, runs (T x) ≠ []) (r : Fin 4)
    (hq : G.ev q = .own (T (Accum.committer u win (group r))) (T (Accum.committer u win (group r)),j) k ev) (blocks : G.blocks q)
    (lo : v.head (T (Accum.committer u win (group r))) 0 ≤ j)
    (hi : j < v.head (T (Accum.committer u win (group r))) ((v.book (T (Accum.committer u win (group r)))).last+1))
    (pc : ((v.run (T (Accum.committer u win (group r)))).st j).pc < 1013) : Seen G (ℓ.clusters.cta u r) q := by
  obtain ⟨K,g,s,issue,of,seen,before⟩ := D.final team some r
  have lt := before j lo hi pc
  refine seen.of (.tail (.single (.inl (.inl ⟨.inl blocks,v.index.part.events.order hq issue (.inl lt),
    .inr ⟨.inr (.inr (.inl ⟨_,of⟩)),.inr (.inl fun no => ?_)⟩⟩))) (.inl (.inr (.inl of))))
  exact absurd no.1 (by simp [Exec.Writes,Exec.acc?,issue])

/-- **A tile landing in any CTA of a pair comes before a wait of that CTA.** -/
theorem Done.landed (team : Accum.Team v u win) (some : ∀ x, runs (T x) ≠ []) {D' : Box} {o : Nat}
    (fill : Fill v u win D' n o y) : Seen G (ℓ.clusters.cta u D'.receiver) y := by
  obtain ⟨wr,_,_,z,post,done⟩ := fill.effect
  have lane : Accum.committer u win (group D'.receiver) = multiplier D'.pair (win (ℓ.clusters.cta u (lead (group D'.receiver))) 0) := by
    rfl
  obtain ⟨k,q,ev,lo,hi,_,pc,hq,blocks,before⟩ := D.used team.toWorkers post some _
  rw [← lane] at lo hi pc hq
  refine (D.relayed team some D'.receiver hq blocks lo hi (by omega)).of (.trans (.single (.inl (.inr (.inr (.inl ⟨done,?_⟩))))) before)
  rintro ⟨rd,_⟩
  obtain ⟨_,_,⟨_,ev⟩|ev⟩ := Shared.fill_event fill <;> simp [Exec.Reads,Exec.acc?,ev,Op.reads] at rd

end Lachesis.Gemm.Ends
