import Kernels.DeepSeekRouter.Cluster.Collision
import Kernels.DeepSeekRouter.Observe

/-! # Visible stores when a wait may be pending

The first stage of that wait contains no ordinary write. Every store
must therefore be in the matching part of the path. Before all blocks
publish, this part ends within the histogram phase. -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow} {events : Events} {i : Nat}

private theorem seen_before (F : Frame H) (clear : P.Clear)
    (p : P.toTrack.Path 0 i events)
    (early : ∀ ⦃e j k ls sem val⦄,
      H.X.ev e = .own t (t,j) k (.acc ⟨ls,.write sem val⟩) → j < P.cut → j < i) :
    Seen H t events := by
  intro e j k ls sem val ev
  have lt := P.before clear F ev (by intros; simp) (by intros; simp)
  refine ⟨P.recd j,?_,P.agree j lt⟩
  rcases (p.at_step (Nat.zero_le j) (early ev lt)).2 with no|h
  · obtain ⟨a,hit⟩ := H.own_at ev
    rw [ownAt,P.agree _ lt,no] at hit
    cases hit
  exact h

theorem Seen.of_clear (F : Frame H) (clear : P.Clear)
    (p : P.toTrack.Path 0 i events) (long : P.cut ≤ i) : Seen H t events :=
  seen_before F clear p (fun _ _ _ _ _ _ _ lt => lt.trans_le long)

theorem Watch.seen_early (D : Watch H) (missing : ¬D.Published)
    (t : S.Thread) (ht : t.1.val = 1) : ∃ v w d, Seen H t (headEvents t A.ℓ v w d) :=
  ⟨_,_,_,seen_before D.frame (D.clear t ht) (D.view t ht).path.path
    (fun _ _ _ _ _ _ ev _ => D.early ht missing ev rfl)⟩

end Lachesis.Router.Cluster
