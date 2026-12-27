import Kernels.GatedDelta.NumClosing
import Kernels.GatedDelta.HeapSent
import Kernels.GatedDelta.HeapSaved
import Kernels.GatedDelta.HostFinal

/-! # The answer of each head

The block that takes a head's task computes the recurrence, sends its outputs and saves its state. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H}

/-- The task's recurrence is what the host finds. -/
theorem Scene.Books.head (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (done : (k.prog d).Complete H.runs) {c : Fin k.nctas} {i : Nat} (hi : i < tasks k c)
    (A : ∃ O S, Recurrence k (seqNo k c i) (headNo k c i) O S ∧ (∀ a < chunks k c i, ∀ r < 64, ∀ e < 128, ∀ {T}, 10000*(prior k c i + a)+3737 < T → T ≤ 10000*(prior k c i + a)+10000 →
        σ.Kept (bytes c 2 (State.output (prior k c i + a) + entry r e)) T (O (64*a+r) e)) ∧
      ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*(prior k c i + chunks k c i)+50) (S e j)) : _root_.Lachesis.GatedDelta.Head k H.X (seqNo k c i) (headNo k c i) := by
  obtain ⟨O,S,recurs,out,last⟩ := A
  have s := H.setup
  have same {c' : Fin k.nctas} {i' : Nat} (h1 : seqNo k c' i' = seqNo k c i) (h2 : headNo k c' i' = headNo k c i) : c' = c ∧ i' = i := by
    have := s.task_inj c'.isLt c.isLt (show task k c' i' = task k c i by unfold seqNo at h1; unfold headNo at h2; omega)
    exact ⟨Fin.ext this.1,this.2⟩
  refine ⟨O,S,recurs,(K.writes hσ he done).stored s he H.ok (s.seq_lt c.isLt hi) (Nat.mod_lt _ (by decide)) (K.sent_value hσ he done fun c' i' _ h1 h2 a ha r hr _ e he' => ?_) (K.saved_value hσ he done fun c' i' _ h1 h2 => ?_)⟩
  · obtain ⟨rfl,rfl⟩ := same h1 h2
    exact out a ha r hr e he' (by omega) (by omega)
  · obtain ⟨rfl,rfl⟩ := same h1 h2
    exact last

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.head
