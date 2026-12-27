import Kernels.SparseAttention.MmaProfileLast
import Kernels.SparseAttention.OutputDelivery
import Kernels.SparseAttention.MmaProfileVisit
import Kernels.SparseAttention.MmaProfileResult
import Kernels.SparseAttention.OutputUnique
import Kernels.SparseAttention.SoftMaskFeed

/-! # From the memory order of each completed visit to the caller's claim

The order obligations are existential in the profile. An arbitrary
subsequence of similar records need not describe the right iteration.
The active owner of the row, the existence of profiles, uniqueness of
the global writers and the numerical reduction are separate results. -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {c : Fin k.nctas} {r p I : Nat}

structure Mma.Connected (W : Mma.VisitWitness H c r p I)
    (F : Soft.Family k H.runs c r I) : Prop where
  tmem : Mma.Pairs W.events F (Mma.LastCell H.X) (Layout.Between H.X)
  stamped : F.Stamped H.AtTick
  loads : Mma.Ordered W.events W.providers
  peers : F.Ordered H.X
  masks : F.MaskOrder H.X
  timed : F.Timed H p
  stores : Output.Transfers F H.X (Output.Last H.X)

namespace History.Paths

theorem profiles (paths : H.Paths) (full : (k.prog d).Complete H.runs)
    (exe : (k.prog d).Executes H.runs H.X)
    (live : H.runs (H.setup.scheduler c) ≠ []) (v : Visit k c 0 0 (tasks k H.runs c) r p I) :
    Nonempty (Mma.VisitWitness H c r p I) ∧
      ∃ F : Soft.Family k H.runs c r I, F.Timed H p ∧ F.Stamped H.AtTick := by
  have traced : ∀ t : Thread k, t.1 = c → Tree.Traced (H.runs t) (H.AtTick t) 0
      (Tree.program t (tasks k H.runs c)) := by
    intro t same
    obtain ⟨_,_,path⟩ := paths t (active_lane full live same)
    have tr := Tree.Traced.of_path (mark := H.AtTick t) path
      (fun _ _ hx _ tick => History.at_tick path hx tick)
    rwa [same] at tr
  exact ⟨v.witness H exe traced,v.family H H.issued.2.1 traced⟩

theorem output (paths : H.Paths) (full : (k.prog d).Complete H.runs)
    (exe : (k.prog d).Executes H.runs H.X) (start : CLC.Started H H.start)
    (sync : Mma.Synced H) (order : ∀ c r p I, r < rows k → H.runs (H.setup.scheduler c) ≠ [] →
      Visit k c 0 0 (tasks k H.runs c) r p I →
      ∃ (W : Mma.VisitWitness H c r p I) (F : Soft.Family k H.runs c r I), Mma.Connected W F) :
    Output k d H.X := by
  refine ⟨?_,History.outputs start⟩
  intro r hr g hg
  obtain ⟨c,p,I,live,v⟩ := paths.cover full exe start hr
  obtain ⟨W,F,h⟩ := order c r p I hr live v
  have ro : Mma.ReadOnly H.X := by
    intro a ha
    exact History.inputs start a (by rcases ha with rfl|rfl <;> simp)
  have pub : Output.Publication F H.X :=
    ⟨fun _ => Output.sole paths start,Output.delivery exe h.timed h.stores⟩
  have pairs := h.tmem.paired exe sync W.stamp h.stamped
  exact pairs.row h.loads h.peers (F.masks exe H.ok h.masks) pub ro H.setup H.issued.2.1 exe H.ok hr hg

end History.Paths
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.Paths.profiles
#print axioms Lachesis.SparseAttention.History.Paths.output
