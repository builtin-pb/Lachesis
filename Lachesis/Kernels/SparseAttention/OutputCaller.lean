import Kernels.SparseAttention.OutputPublication
import Kernels.SparseAttention.SoftLink

/-! # The values the caller observes at the end of a completed row -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {c : Fin k.nctas} {r I b j h v g : Nat}
    {F : Soft.Family k runs c r I}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option pp.maxSteps 180

theorem Publication.sent (pub : Publication F X) (H : Setup k d) (hr : r < rows k)
    (exe : (k.prog d).Executes runs X)
    (ha : X.Admitted) (hb : b < 2) (hj : j < 4) :
    let s := (I+tiles k r-1)%3
    ∃ u rd cp val,
      X.ev rd = .unit u ⟨Head.out.bank c s (strip b j),.read .weak (.feed .src) val⟩ ∧
      X.ev cp = .unit u ⟨Head.out.host k r (strip b j),.copy rd⟩ ∧
      Observed X rd c s b j (F.vectors b j) ∧
      ∀ l ∈ Head.out.host k r (strip b j), ∀ x, X.Writes x → ¬X.IsInit x → X.In x l → x = cp := by
  obtain ⟨h,hh,warp,elect⟩ := Output.sender F hb
  have valid := F.valid 0 (by decide) _ hh
  have site := (valid.outSites.batches j hj).send (by omega) elect
  obtain ⟨x,_,atRun,obs,_⟩ := site.record valid.output
  have effect := obs.effect
  dsimp only at effect
  rw [effect] at atRun
  obtain ⟨issue,rd,cp,head,read,copy,_⟩ := exe.store_events atRun
  have order := pub.sender _ hh elect _ hj _ _ _ _ head read
  rw [warp] at order
  rw [warp,F.block 0 (by decide) h hh] at read
  rw [warp] at copy
  have only : Sole X cp := by
    refine pub.only cp (by rw [Exec.Writes,Exec.acc?,copy]; rfl)
      (by rintro ⟨_,_,he⟩; rw [copy] at he; cases he) ?_
    intro l hl
    rw [Exec.fp,copy] at hl
    obtain ⟨_,_,atByte⟩ := inside H hr hb hj hl
    exact global_byte (d := d) (by rw [exe.space]; rfl) atByte
  unfold Sole at only
  rw [Exec.fp,copy] at only
  refine ⟨issue,rd,cp,_,read,copy,observe ha hb hj read ?_,only⟩
  intro l hl v hv
  obtain ⟨wr,ev⟩ := vector F exe hb hj hl hv
  exact ⟨wr,_,_,ev,order l hl v hv wr _ _ ev⟩

theorem Publication.stores (pub : Publication F X) (H : Setup k d)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hr : r < rows k) (hg : g < 2) (acc : Nat → Nat → Nat → Nat) :
    Stores k r X g (Soft.assemble (F.part g) (F.last g) acc
      (fun h => result F.vectors (32*g+h))) := by
  have all := results (X := X) (vs := F.vectors) (c := c) (s := (I+tiles k r-1)%3)
    H (F.thread 0 0) ha.wf (by rw [exe.space]; rfl) hr (fun _ hb _ hj => pub.sent H hr exe ha hb hj)
  intro h hh
  have head : 32*g+h < 64 := by omega
  dsimp only [Soft.assemble,Soft.Family.last]
  rw [Nat.add_assoc (64*r)]
  exact ⟨pub.stat H exe ha.wf hr head,all _ head⟩

end Lachesis.SparseAttention.Output
#print axioms Lachesis.SparseAttention.Output.Publication.stores
