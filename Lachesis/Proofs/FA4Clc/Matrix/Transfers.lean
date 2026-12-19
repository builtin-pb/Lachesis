import Proofs.FA4Clc.Matrix.Start
import Proofs.FA4Clc.Matrix.Finish
import Proofs.FA4Clc.Matrix.Order
import Proofs.FA4Clc.Matrix.Cover
import Proofs.FA4Clc.Steer.Storage
import Proofs.Kit.Barriers.Handles.Protect

/-!
# Tensor Memory safety across the grid

Every issued access at a cell comes from a CTA in the grid. That
CTA alone determines the phases, the two ends of the allocation,
and the earlier writer for each read.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4 (Profile Thread)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {a : GrantSlot} {v : Fin ℓ.nctas → Mailbox.Stream}

private theorem positions :
    (decodeKernelText text).toOption.map (fun d =>
      ((GrantSlot.find d.body 12 (1024+280) 512).map (fun a => (a.grant,a.free)),
        d.body.all fun l => Cells.byteWindows l.2)) = some (some (730,1356),true) := by
  native_decide

private theorem windows (hd : decodeKernelText text = .ok d) :
    d.body.all fun l => Cells.byteWindows l.2 := by
  have h := positions
  rw [hd] at h
  exact (Prod.mk.inj (Option.some.inj h)).2

theorem Trace.execution {C : Warp.Cert} {special : Flow.Line → Bool}
    (T : Trace w f tape) (flow : Routing.Handoffs f (Site w f) G)
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1)) (smem : 232448 ≤ ℓ.dyn)
    (supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (live : ∀ t, ((tape t).st (runs t).length).fault = false)
    (ok : C.covers special d) (other : ∀ g z, special (g,z) → z.mask = none)
    (common : Warp.Common C tape (fun t => (runs t).length)) :
    Execution w f tape G := by
  have threads : ℓ.nthreads = 512 := by simp [KLaunch.nthreads,block,PTX.vol]
  have whole : ℓ.nthreads % 32 = 0 := by rw [threads]
  have unpaired := (single_of hd).2
  exact ⟨threads,unpaired,(Out.storage_eq hd single smem).1,supports,windows hd,he,ha,live,T,flow,
    fun home reached same warp => T.publish live hr common ok other unpaired whole he ha
      home reached same warp⟩

theorem transfers (hd : decodeKernelText text = .ok d)
    (slot : GrantSlot.find d.body 12 (1024+280) 512 = some a)
    (supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u)
    (he : (ℓ.prog d).Executes runs G)
    (run : ∀ c, Execution (Work.ofStream (ℓ := ℓ) c (v c)) f tape G) :
    a.Transfers tape G := by
  have h := positions
  rw [hd] at h
  simp only [Except.toOption,Option.map_some,Option.some.injEq,Prod.mk.injEq,slot] at h
  obtain ⟨⟨grant,free⟩,ok⟩ := h
  have issuer := (GrantSlot.found slot).1
  have owned {e i : E} {c row col : Nat} (iss : G.issueOf e = some i)
      (hl : G.In e (.cell c row col)) :=
    run ⟨c,cell_cta (single_of hd).2 supports ok tape he iss hl⟩
  constructor
  · intro e i c row col iss hl
    rw [issuer,grant]
    exact (owned iss hl).start iss hl
  · intro e i c row col iss hl u j x y home lead pc ev
    rw [issuer] at lead
    rw [free] at pc
    exact (owned iss hl).finish iss hl home lead pc ev
  · intro e i x q c row col iss iss' hl hl'
    exact (owned iss hl).order iss iss' hl hl'
  · intro e i c row col iss hl
    exact (owned iss hl).cover iss hl

/-- At a cell touched by two matrix operations, every other access
is either a transfer, the allocation before them, or the release
after them. This is the allocator part of the last-writer argument. -/
def Enclosed (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c row col : Nat) :=
  ∀ {x i y j e}, G.issueOf x = some i → G.issueOf y = some j →
    G.In x (.cell c row col) → G.In y (.cell c row col) →
    ¬G.IsInit e → G.In e (.cell c row col) →
    G.Cause e x ∨ G.Cause y e ∨ ∃ q, G.issueOf e = some q

theorem cells {g : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
    (hd : decodeKernelText text = .ok d) (checked : Checked d g)
    (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1)) (supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted) (delivery : Delivers ℓ G)
    (run : ∀ c, Execution (Work.ofStream (ℓ := ℓ) c (v c)) f tape G)
    (c row col : Nat) : G.Protected (.cell c row col) ((ℓ.prog d).Complete runs) ∧ Enclosed G c row col := by
  have test := (Bool.and_eq_true_iff.mp (FA4.of_decode checkedSlot hd)).1
  simp only [storage,Option.any_eq_true,Bool.and_eq_true] at test
  obtain ⟨a,slot,⟨_,order⟩,good⟩ := test
  obtain ⟨id,fresh⟩ := freshBarrier order
  have addr : ∀ t, a.address = (description.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base+280 :=
    fun _ => (GrantSlot.found slot).2.1
  have A := GrantSlot.verified (tape := tape) good (checked.blocks ℓ block single) checked.ready hr addr
  have cols := (GrantSlot.found slot).2.2
  have M := transfers hd slot supports he run
  refine ⟨A.cells he ha cols supports (windows hd) M fresh delivery c row col,?_⟩
  intro x i y j e ix iy hx hy ni mem
  have active {x i : E} (h : G.issueOf x = some i) : ¬G.IsInit x := by
    rintro ⟨_,_,ev⟩; simp [Exec.issueOf,ev] at h
  rcases A.cell he ha cols fresh delivery supports (windows hd) ni mem with ⟨_,g⟩|⟨_,f⟩|issued
  · exact .inl (A.first he ha cols supports (windows hd) M fresh delivery g (active ix) hx (g.own ix))
  · exact .inr (.inl (A.last he ha cols supports (windows hd) M fresh delivery f mem (active iy)
      hy (f.own iy).symm))
  exact .inr (.inr issued)

#print axioms transfers
#print axioms cells

end Lachesis.FA4Clc.Proof.Matrix
