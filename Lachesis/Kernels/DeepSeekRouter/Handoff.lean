import Kernels.DeepSeekRouter.Observe
import Kernels.DeepSeekRouter.OwnRow

/-! # Between grids

All cluster accesses to heap bytes are after the grid wait. This
includes provisional global stores, before their addresses have been
shown correct. Thus no such store can feed a producer input read. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j k n : Nat} {a b : Access Location Empty .thread}
    {e f : H.E} {l : Location} {P : Producer.Tracks H}
    (D : Watch H)

include D

theorem global_write (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) k (.acc a)) (no : a.op.obj = false)
    (wr : H.X.Writes e) (hit : H.X.In e l) (space : H.X.space l = .global) :
    k = 0 ∧ ∃ ls sem v, a = ⟨ls,.write sem v⟩ := by
  obtain ⟨rfl,mem⟩ := D.memory ht ev no hit
  rw [space] at mem
  cases mem with
  | store => exact ⟨rfl,_,_,_,rfl⟩
  | packed => simp [Writes,acc?,ev,Op.writes] at wr

theorem cross {x} (ht : t.1.val = 0) (hu : u.1.val = 1)
    (he : H.X.ev e = .own t (t,i) k x)
    (hf : H.X.ev f = .own u (u,j) n (.acc b)) (no : b.op.obj = false)
    (hit : H.X.In f l) (space : H.X.space l = .global) :
    H.X.Cause e f := by
  have past := D.heap_past hu hf no hit space
  obtain ⟨_,mem⟩ := D.memory hu hf no hit
  rw [space] at mem
  refine H.grid_cause ht hu past (by simp [thOf,he]) hf ?_ ?_
  · refine ⟨?_,by simp [issueOf,hf]⟩
    cases mem <;> rw [tcgen05,hf]
  · cases mem <;> rw [proxy,hf]

theorem fresh (E : Producer.Election P) : H.Fresh := by
  intro w e t i k x o n v l ht input bound he rf
  by_contra nw
  obtain ⟨wr,_,hit,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,H.array_fp bound he] at hl
  have sp := Producer.global_of_mem H hl
  obtain ⟨u,j,m,b,hw,no,_⟩ := H.payload nw (.inr wr) hit (.inl (by rw [sp]; decide))
  by_cases hu : u.1.val = 0
  · obtain ⟨_,mem⟩ := E.data_at D.frame hu hw no hit
    rw [sp] at mem
    cases mem with
    | input => simp [Writes,acc?,hw,Op.writes] at wr
    | emit dst =>
      rw [In,H.array_fp (dst.bound H hu) hw] at hit
      obtain ⟨rfl,_⟩ := H.overlap bound (dst.bound H hu) hl hit
      rcases input with rfl|rfl <;> simpa using dst.output
  have h := (H.coords u).1
  exact H.ok.not_cause_rf rf (D.cross ht (by omega) he hw no hit sp)

theorem defined (E : Producer.Election P) (rf : H.X.rf f l e) (sp : H.X.space l = .local) :
    ¬ H.X.IsInit f := by
  obtain ⟨_,rd,_,hit⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨t,i,k,a,he,no,_⟩ := H.payload rd.not_init (.inl rd) hit (.inl (by rw [sp]; decide))
  by_cases ht : t.1.val = 0
  · exact E.local_defined D.frame ht he no rf sp
  have h := (H.coords t).1
  obtain ⟨_,mem⟩ := D.memory (by omega) he no hit
  rw [sp] at mem
  cases mem

end Lachesis.Router.Cluster.Watch
#print axioms Lachesis.Router.Cluster.Watch.fresh
