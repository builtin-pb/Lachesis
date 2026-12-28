import Kernels.FA4Backward.Main.ExchangeData
import Proofs.Kit.LemLast

/-! # At each byte of dS, the same tile's write is the last possible source -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 680000

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {t : S.Thread} {e y w rd o a : H.E} {i j c p : Nat}

theorem Timeline.rf (clock : Timeline D H pos) (path : Load.Evidence D H pos) {l : Place}
    (writer : Writer D H pos i w) (reader : Reader D H pos i e)
    (hw : H.X.In w l) (he : H.X.In e l) : H.X.rf w l e := by
  obtain ⟨c,p,rfl,hp⟩ := reader.zone he
  have rd := reader.data.2.1
  obtain ⟨_,wr,no,ni⟩ := writer.data
  have ne : w ≠ e := fun eq => no (eq.symm ▸ rd)
  have before := (clock.pair writer reader hw he).1 le_rfl
  obtain ⟨y,rf⟩ := H.ok.wf.rf_total _ _ rd he
  suffices y = w by rwa [← this]
  refine LemLast.reads_last H.ok rf rd.not_init wr hw ni ne before ?_
  intro x hx hl init diff _
  obtain ⟨j,other⟩ := writer_of path hp init hl hx
  rcases lt_trichotomy j i with lt | eq | lt
  · exact .inl (clock.reuse other writer hl hw lt)
  · subst j
    exact (diff (other.unique writer hl hw)).elim
  exact .inr ((clock.pair other reader hl he).2 lt)

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Timeline.rf
