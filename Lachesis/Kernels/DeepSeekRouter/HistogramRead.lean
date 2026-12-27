import Kernels.DeepSeekRouter.Consult
import Kernels.DeepSeekRouter.Bucket
import Kernels.DeepSeekRouter.Scan.Supply
import Kernels.DeepSeekRouter.Cluster.Placed

/-! # Every ordinary histogram load sees the size of its bucket -/

namespace Lachesis.Router.Cluster.Watch.Tallied
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {expert : Nat → Nat} {D : Watch H} (C : D.Tallied expert)

noncomputable def values : Values A.ℓ :=
  C.tickets.values H.contract.tokens.2 (tile_pos H.contract)

theorem reads : HistogramReads H C.values := by
  intro t i b r p v ht ev
  have hl : Region.hist.byte r (4*p+0) ∈ Region.hist.word r p := Region.mem.mpr ⟨0,by decide,rfl⟩
  have hb : H.X.Reads b := by rw [Reads,acc?,ev]; rfl
  have hit := D.consulted (b:=b) (by simp [IsInit,ev]) (.inl hb)
    (by simp [Writes,acc?,ev,Op.writes]) hl (by rwa [In,Region.fp ev])
  have hp := hit.2.1
  obtain ⟨z,hz⟩ := D.reset_exists C.pub hit.1 hp
  have read := (D.counter hz).final_read H.ok hb (Region.fp ev)
    (fun _ hw => D.published_before (hw.imp (fun eq => eq.symm ▸ hz) D.mem_adds.mp) hit)
  have sz : (bucket A.ℓ expert r p).card ≤ 8 * rows A.ℓ := by
    unfold bucket
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  have := H.contract.tokens
  rw [C.card r hp,Nat.mod_eq_of_lt (by omega)] at read
  exact (show H.X.rv b = v by rw [rv,acc?,ev]; rfl).symm.trans read

end Lachesis.Router.Cluster.Watch.Tallied
