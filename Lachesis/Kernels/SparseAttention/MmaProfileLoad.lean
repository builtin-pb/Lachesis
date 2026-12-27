import Kernels.SparseAttention.MmaProfileCommit
import Kernels.SparseAttention.MmaProfileScale

/-! # A commit-backed load of a score or accumulated cell

The wait for a PV tile can be in the next iteration or the epilogue.
The same reporting proof covers both cases. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t lane : Thread k}
    {r p I j h l e b : Nat} {w : Profile t (H.runs t) r p I}
    {F : Soft.Family k H.runs t.1 r I}

theorem Synced.ready (sync : Synced H) (producer : Tree.Stamped (H.AtTick t) w.items w.pos)
    (soft : F.Stamped H.AtTick) : ReadyP H w F := by
  intro j hj b hb h hh
  have step := (F.valid _ hb _ hh).steps _ hj
  have st := (soft _ hb _ hh).steps _ hj
  exact sync.arrive (F.block _ hb _ hh) (by unfold Bank.Cell; decide)
    (tagged st.2 step.handoff.arrive rfl) (tagged producer (w.valueWait hj) rfl)

def Loaded (H : History k d) (wr : H.E) (lane : Thread k) (n col : Nat) :=
  ToLoad H.X (fun x y _ => H.X.Cause x y) wr lane n col

namespace Events
variable (M : Events H.X w) (exe : (k.prog d).Executes H.runs H.X)
    (sync : Synced H) (producer : Tree.Stamped (H.AtTick t) w.items w.pos)

include exe sync producer

theorem fromScore (soft : F.Stamped H.AtTick)
    (hj : j < tiles k r) (hb : b < 2) (hh : h < 64) (hl : l < 64) :
    Loaded H ((M.scores j 17).write true) (F.thread b h)
      (((F.lane b h).stage j).body.pos (4+l/32)) (400+l) := by
  intro rd v x head read
  have step := (F.valid _ hb _ hh).steps _ hj
  have st := (soft _ hb _ hh).steps _ hj
  have prod := M.qk j hj 17 (by decide)
  have before : (M.scores j 17).n < w.pos (scoreDone j) := by
    rw [M.qkIndex _ hj _ (by decide)]
    apply w.placed.mono
    unfold qkAt halfAt scoreDone
    rw [ite_eq_right (by decide : ¬(17:Nat) < 2)]
    omega
  have report := sync.commit (F.block _ hb _ hh).symm
    (by unfold Bank.Cell; omega : Bank.Cell (229432+8*((I+j)%3)))
    (tagged producer (w.scoreCommit hj) rfl)
    (tagged st.1 step.sites.beginScores.scores rfl)
  have write := prod.result
  change H.X.ev ((M.scores j 17).write true) = _ at write
  have unit : H.X.issueOf ((M.scores j 17).write true) = some (M.scores j 17).issuer :=
    by rw [issueOf,write]
  have obj : H.X.obj ((M.scores j 17).write true) = false :=
    by rw [Exec.obj,acc?,write]; rfl
  refine reported (t := F.thread b h) exe write read ?_
    (report.reach exe w.placed step.body (w.scoreCommit hj) step.sites.beginScores.scores
      step.sites.beginScores.after prod.head rfl before unit obj head (by decide)
      (step.body.mono (by omega)))
  rw [F.block _ hb _ hh,F.index _ hb _ hh]
  have hit := List.mem_of_getElem? (dst_at (c := t.1) (a := 400) hh (by omega : 64*b+l < 128))
  rw [show (64*b+l)/(128/2) = b by omega,show (64*b+l)%(128/2) = l by omega,
    Nat.add_comm h] at hit
  exact hit

theorem fromValue {m n afterAt loadAt col : Nat} {xs : List Tree.Item} {pos : Nat → Nat}
    (hj : j < tiles k r) (he : e < 512) (hh : h < 64)
    (cta : lane.1 = t.1) (row : lane.2.val = h+64*(e/128%2)) (cell : col = cellCol e)
    (placed : Tree.Positions (H.runs lane) xs pos)
    (stamp : Tree.Stamped (H.AtTick lane) xs pos)
    (wait : Soft.Site xs 0 m
      (Tree.wait lane.1 (229464+8*((I+j)%3)) ((I+j)/3+1) .done))
    (after : Soft.Site xs afterAt n (Tree.fence .tcAfter .done))
    (lt : 0 < afterAt) (next : afterAt < loadAt) :
    Loaded H (M.result j e) lane (pos loadAt) col := by
  intro rd v x head read
  have hu : e/256 < 2 := by omega
  have prod := M.pv j hj _ hu 3 (by decide)
  have before : (M.values j (e/256) 3).n < w.pos (valueAt (tiles k r) j+11) := by
    rw [M.pvIndex _ hj _ hu _ (by decide)]
    apply w.placed.mono
    unfold pvAt
    omega
  have report := sync.commit cta.symm
    (by unfold Bank.Cell; omega : Bank.Cell (229464+8*((I+j)%3)))
    (tagged producer (w.valueCommit hj) rfl) (tagged stamp wait rfl)
  have write := prod.result
  change H.X.ev ((M.values j (e/256) 3).write ((j != 0) || ((3:Nat) != 0))) = _ at write
  rw [show ((j != 0) || ((3:Nat) != 0)) = true by simp] at write
  have unit : H.X.issueOf (M.result j e) = some (M.values j (e/256) 3).issuer :=
    by rw [result,issueOf,write]
  have obj : H.X.obj (M.result j e) = false := by rw [result,Exec.obj,acc?,write]; rfl
  refine reported (t := lane) exe write read ?_
    (report.reach exe w.placed placed (w.valueCommit hj) wait after prod.head rfl before unit obj
      head lt (placed.mono next))
  rw [cta,row,cell]
  exact acc_cell hh he

end Events
end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Events.fromValue
