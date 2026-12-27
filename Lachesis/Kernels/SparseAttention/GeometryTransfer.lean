import Kernels.SparseAttention.GeometryHost
import Kernels.SparseAttention.SoftPositions
import Kernels.SparseAttention.BoxG
import Kernels.SparseAttention.BoxQ

/-! # TMA reads and their copied and zero-filled writes
A copy event refers to the read of the same unit. A nonempty fill
has a separate write. Both are ordered by the same issue. -/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {rd wr issue load unit : E} {v : Val}
    {off m tx N j x y : Nat} {xs : List Tree.Item} {pos : Nat → Nat}
    {src dst bar fill fp : List Loc} {tick : Option MbOp} {l : Loc}

theorem tile_events (exe : (k.prog d).Executes runs X)
    (site : Soft.Site xs off m (Tree.record tick
      (fun w => tileRec src dst bar fill tx (w.unit 0 1) (w.unit 0 2)) .done))
    (atRun : Tree.Positions (runs t) xs pos) :
    ∃ issue load copy zero v, X.ev issue = .own t (t,pos off) 0 (.issue .bulkMb) ∧
      X.ev load = .unit issue ⟨src,.read .weak (.feed .src) v⟩ ∧
      X.ev copy = .unit issue ⟨dst,.copy load⟩ ∧
      (fill ≠ [] → X.ev zero = .unit issue ⟨fill,.write .weak 0⟩) := by
  obtain ⟨x,_,hr,obs,_⟩ := site.record atRun
  have eq := obs.effect
  dsimp only at eq
  rw [eq] at hr
  unfold tileRec at hr
  obtain ⟨u,ix,head,_,ev,_⟩ := exe.unit_events hr
  refine ⟨u,ix 0,ix 1,ix 3,x.told.unit 0 1,head,
    ev 0 ⟨src,.read .weak (.feed .src) (x.told.unit 0 1)⟩ rfl,
    ev 1 ⟨dst,.copy 0⟩ rfl,fun nz => ?_⟩
  exact ev 3 ⟨fill,.write .weak 0⟩ (by rw [ite_eq_right (by simpa using nz : ¬fill.isEmpty = true)]; rfl)

/-- Only writes from the specified record to this byte need a
happens-before and competing writer argument. -/
def TransferOrder (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E)
    (t : Thread k) (n : Nat) (op : AsyncOp) (l : Loc) : Prop :=
  ∀ issue wr, X.ev issue = .own t (t,n) 0 (.issue op) → X.issueOf wr = some issue →
    X.Writes wr → X.In wr l → X.Cause wr rd ∧
    ∀ w, X.Writes w → X.In w l → ¬X.IsInit w → w ≠ wr → X.Cause w wr ∨ X.Cause rd w

theorem transfer {n : Nat} {op : AsyncOp} {a : Op E .unit}
    (ha : X.Admitted) (read : X.ev rd = .unit unit ⟨fp,.read .weak (.feed .src) v⟩)
    (hit : l ∈ fp) (head : X.ev issue = .own t (t,n) 0 (.issue op))
    (access : X.ev wr = .unit issue ⟨dst,a⟩) (hw : a.writes = true)
    (value : X.wv wr = .num N) (position : dst[j]? = some l)
    (part : (Val.num N).part 8 j = (Val.num x).part 8 y)
    (order : TransferOrder X rd t n op l) :
    Layout.ByteOf X rd l x y := by
  have writes : X.Writes wr := by rw [Exec.Writes,Exec.acc?,access]; exact hw
  have ni : ¬X.IsInit wr := by rintro ⟨_,_,eq⟩; rw [access] at eq; cases eq
  have pos : (X.fp wr)[j]? = some l := by rw [Exec.fp,access]; exact position
  obtain ⟨causal,last⟩ := order issue wr head (by rw [Exec.issueOf,access]) writes (List.mem_of_getElem? pos)
  exact Layout.ByteOf.of_order ha read hit writes ni value pos part causal last

theorem copied (exe : (k.prog d).Executes runs X) (wf : X.WF)
    (loadEv : X.ev load = .unit issue ⟨src,.read .weak (.feed .src) v⟩)
    (copyEv : X.ev wr = .unit issue ⟨dst,.copy load⟩)
    (heap : ∀ l ∈ src, ∃ a, l = hostAt k a) (orig : Original X src) :
    ∃ N, X.wv wr = .num N ∧ ∀ i a x, src[i]? = some (hostAt k a) → k.init d (hostAt k a) = .num x →
      x < 256 → (Val.num N).part 8 i = some x := by
  obtain ⟨N,hN,bytes⟩ := host_read exe wf loadEv heap orig
  refine ⟨N,?_,bytes⟩
  rw [Exec.wv,Exec.acc?,copyEv]
  change X.rv load = .num N
  rw [Exec.rv,Exec.acc?,loadEv]
  exact hN

end Lachesis.SparseAttention.Box
