import Kernels.SparseAttention.MmaProfileArrive
import Kernels.SparseAttention.MmaProfileOrder
import Kernels.SparseAttention.AtTick
import Kernels.SparseAttention.BankPacket

/-! # Crossing from a product to a lane load

The commit and wait witnesses retain the phase marks of the exact
trace items. Memory synchronization is needed only on the corresponding
unit signal and the acquire at stage one of that wait. -/

namespace Lachesis.SparseAttention.Mma
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {m n i j o phase a b : Nat} {xs ys : List Tree.Item} {p q : Nat → Nat}
    {wr u rd v : H.E} {op : AsyncOp}

theorem tagged {action : Action} {next : Told → Pick → Tree} {mark : MbOp}
    (st : Tree.Stamped (H.AtTick s) xs p) (site : Soft.Site xs i m (.ask action next))
    (tick : action.tick = some mark) : H.AtTick s (p i) mark := by
  obtain ⟨x,hx,obs,_⟩ := site
  exact st i x hx mark (by rw [obs.act,tick])

def CommitSync (H : History k d) (s t : Thread k) (i j o n : Nat) : Prop :=
  ∀ a signal w x y, H.X.ev a = .own s (s,i) 0 (.issue .commit) →
    H.X.ev signal = .unit a (.signal (mb s.1 o) (.mb 1 0) x) →
    H.X.ev w = .own t (t,j) 1 (acquired t.1 o n y) →
    H.X.Sync signal w

structure Synced (H : History k d) : Prop where
  arrive : ∀ {s t : Thread k} {i j o phase seat}, s.1 = t.1 → Bank.Cell o →
    H.AtTick s i (.arrive o phase seat) → H.AtTick t j (.wait o (phase+1)) →
    Arrived H s t i j o (phase+1)
  commit : ∀ {s t : Thread k} {i j o phase}, s.1 = t.1 → Bank.Cell o →
    H.AtTick s i (.arrive o phase 0) → H.AtTick t j (.wait o (phase+1)) →
    CommitSync H s t i j o (phase+1)

theorem getCommit (exe : (k.prog d).Executes H.runs H.X)
    (placed : Tree.Positions (H.runs s) xs p)
    (site : Soft.Site xs i m (Tree.commit s.1 o phase .done)) :
    ∃ a signal x, H.X.ev a = .own s (s,p i) 0 (.issue .commit) ∧
      H.X.ev signal = .unit a (.signal (mb s.1 o) (.mb 1 0) x) := by
  obtain ⟨x,_,hr,obs,_⟩ := site.record placed
  rw [obs.effect] at hr
  obtain ⟨a,idx,own,_,ev,_⟩ := exe.unit_events hr
  exact ⟨a,idx 0,x.told.unit 0 0,own,ev 0 _ rfl⟩

theorem CommitSync.reach {j' m' : Nat}
    (sync : CommitSync H s t (p i) (q j) o (phase+1))
    (exe : (k.prog d).Executes H.runs H.X)
    (ps : Tree.Positions (H.runs s) xs p) (pt : Tree.Positions (H.runs t) ys q)
    (commit : Soft.Site xs i m (Tree.commit s.1 o phase .done))
    (wait : Soft.Site ys j n (Tree.wait t.1 o (phase+1) .done))
    (after : Soft.Site ys j' m' (Tree.fence .tcAfter .done))
    (head : H.X.ev u = .own s (s,a) 0 (.issue op))
    (done : op.committed = true) (before : a < p i)
    (unit : H.X.issueOf wr = some u) (obj : H.X.obj wr = false)
    (load : H.X.ev v = .own t (t,b) 0 (.issue .tcLd))
    (lt : j < j') (next : q j' < b) :
    H.X.ReportedTo wr v := by
  obtain ⟨a,signal,_,ea,es⟩ := getCommit exe ps commit
  obtain ⟨w,_,ew⟩ := getWait exe pt wait
  have connect := sync a signal w _ _ ea es ew
  have reported := Exec.Issued.reported (x := wr) (i := u) (a := op) (s := signal)
    ⟨unit,by rw [asyncOp,head]⟩ obj done (H.po head ea (.inl before))
    (by rw [asyncOp,ea]) (by rw [issueOf,es])
  have br := connect.base (by rintro ⟨_,_,_,_,e⟩; rw [es] at e; cases e)
    (not_restrictedFence_acc ew)
  exact ⟨signal,reported,br.trans (entered exe pt ew after load rfl lt next)⟩

theorem reported {N col : Nat} {fp : List Loc} {x : Val}
    (exe : (k.prog d).Executes H.runs H.X)
    (write : H.X.ev wr = .unit u ⟨fp,.write .weak N⟩)
    (read : H.X.ev rd = .unit v ⟨[.cell t.1 t.2 col],.read .weak (.feed .tmem) x⟩)
    (hit : Loc.cell t.1 t.2 col ∈ fp) (reach : H.X.ReportedTo wr v) :
    H.X.Cause wr rd := by
  have uw : H.X.issueOf wr = some u := by rw [issueOf,write]
  have ur : H.X.issueOf rd = some v := by rw [issueOf,read]
  have base := reach.base (by rw [obj,acc?,read]; rfl) ur
  refine base.on_cell (l := .cell t.1 t.2 col) ?_ ?_ (by rw [exe.space]; rfl) ?_ ?_ ?_
    (unit_ne_texture uw) (unit_ne_texture ur)
  · rw [In,Exec.fp,write]
    exact hit
  · rw [In,Exec.fp,read]; exact List.mem_singleton_self _
  · rintro rfl
    rw [read] at write
    cases write
  · rw [operand?,acc?,write]; intro; nofun
  · rw [operand?,acc?,read]; intro; nofun

end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.CommitSync.reach
