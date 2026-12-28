import Proofs.Kit.Phase
import Proofs.Kit.Commit

/-! # Q and the first output tile use the same bytes

A commit reports MMA reads, not the fills that fed them. The only carrier
used here for the fills from W12 to W8–11 is F2568. The release heads a
pattern on the later commit's *signal* (S:7162–7165). The copy's own
complete-tx supplies the implicit proxy crossing (S:20841–20843).
-/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {G : Exec I E}

/-- From either Q stage (F1958,2083) via the release at F2568 and either
final A commit (F2656,2715) to an epilogue store after the corresponding
wait (F4767,5413). The hypotheses about the mbarrier histories are the two
observations. No program order edge from an ordinary wait to a tensor
issue, or from an issue to its signal, is assumed. -/
theorem q_fill_via_F2568 {x s q f j a r y : E}
    {t tq tr : I.Th} {b bq br : I.Rec} {i iq ir : Nat}
    {fq fa fr : List I.Loc} {vq va vr : Val} {oq or' : Bool}
    (bulk : G.IsBulk x) (done : G.CompletedBy x s) (px : G.proxy x = .async)
    (writes : G.Writes s) (rel : G.rel s = true)
    (acquired : G.Obs s q) (strong : G.MorallyStrong s q)
    (waitQ : G.ev q = .own tq bq iq (.acc ⟨fq, .read (.strong .acquire .cta) (.wait (.parity oq)) vq⟩))
    (before : G.po q f)
    (F2568 : G.ev f = .own t b i (.fence (.thread .release .cta)))
    (after : G.po f j) (commit : G.asyncOp j = some .commit)
    (signal : G.ev a = .unit j (.signal fa (.mb 1 0) va))
    (seen : G.Obs a r) (same : G.ctaOf f = G.ctaOf r)
    (waitA : G.ev r = .own tr br ir (.acc ⟨fr, .read (.strong .acquire .cta) (.wait (.parity or')) vr⟩))
    (store : G.po r y) (plain : G.tcgen05 y = false) (py : G.proxy y = .generic)
    (addr : G.address x = G.address y := by simp) : G.Cause x y := by
  have sq := LemSync.handoff_sync writes rel waitQ
    (by simp [acq, acc?, waitQ, Op.acq]) acquired strong
  have qf := CausalPo.ordinary before (by simp [tcgen05, waitQ]) (by simp [tcgen05, F2568])
  have release : G.RelPattern f a :=
    ⟨by simp [Exec.rel, F2568], .inr ⟨by simp [Exec.strong, scope?, acc?, signal, Access.signal, Op.scope?],
      .inr ⟨by simp [Writes, acc?, F2568], j, by simp [issueOf, signal], by simp [commit], after⟩⟩⟩
  have acquire : G.AcqPattern r r :=
    ⟨⟨_, by simp only [acc?, waitA]; exact rfl, rfl, fun _ => rfl⟩,
      by simp [acq, acc?, waitA, Op.acq], .inl rfl⟩
  have frSync : G.Sync f r := by
    refine ⟨.inr ⟨a, r, release, seen, acquire⟩, ⟨.inr ⟨?_,?_⟩, by simp [proxy,F2568,waitA], ?_⟩,
      by rintro rfl; rw [F2568] at waitA; cases waitA⟩
    · simp [ScopeIncludes, scope?, F2568, same]
    · simp [ScopeIncludes, scope?, acc?, waitA, Op.scope?, Op.mapR, same]
    · rintro (h|h) <;> simp [Reads, Writes, acc?, F2568] at h
  have path : G.BasePath s y :=
    (((sq.base (LemSync.not_restrictedFence_of_writes writes) (not_restrictedFence_acc waitQ)).trans
      qf.base).trans (frSync.base (by simp [IsRestrictedFence,F2568]) (not_restrictedFence_acc waitA))).trans
      (CausalPo.ordinary store (by simp [tcgen05, waitA]) plain).base
  have ne : x ≠ y := by rintro rfl; rw [px] at py; cases py
  exact .inl (.cross ne done.reach
    (.inr (.inr (.inr ⟨bulk, done, .inr fun _ _ _ _ he => by simp [Writes, acc?, he] at writes⟩)))
    (.inl py) path addr)

#print axioms q_fill_via_F2568

end Lachesis.FA4SplitContext
