import Kernels.SparseAttention.SharedPWrite
import Kernels.SparseAttention.MemoryOutgoing

/-! # The commit following a value product protects P until the next tile -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i n j a w p I c z z' u w' q J l b : Nat} {x y : H.E}

/-- Cross an async read's proxy fence before a synchronous overwrite. -/
theorem sharedOverwrite {f : H.E} {fp : List Loc} {v : Nat}
    (shared : Shared H t.1 x) (hit : H.X.In x (sm c z)) (ne : x ≠ y)
    (hf : H.X.ev f = .own t (t,i) 0 (.fence (.proxy (.sp .shared))))
    (ey : H.X.ev y = .own t (t,n) 0 (.acc ⟨fp,.write .weak v⟩))
    (past : H.X.BaseCause x f) (lt : i < n) : H.X.Cause x y := by
  have local_ : ∀ l, H.X.In x l → H.X.space l = .shared ∧ H.X.home l = H.X.ctaOf f := by
    intro l hl
    obtain ⟨_,rfl⟩ := shared.2 _ hl
    obtain ⟨_,_,_,_,_,_,_,space,home,_⟩ := H.graph
    rw [space,home,H.graph.own_cta hf]
    exact ⟨rfl,rfl⟩
  have agree := ctaOf_shared shared.1 local_ (List.ne_nil_of_mem hit)
  have path := (CausalPo.ordinary (H.po hf ey (.inl lt))
    (by rw [tcgen05,hf]) (by rw [tcgen05,ey])).base
  exact .inl (.cross ne past (.inr (.inl (.shared hf shared.1 agree local_)))
    (.inl (by rw [proxy,ey])) path)

namespace Publication

private theorem earlierWait (clock : Bank.Clock H)
    (left : Load H s n w' q J l b u c z' y)
    (right : Write H t i w p I j a c z x) (lt : J+l < I+j) :
    ∃ m < i, H.AtTick t m (pvMark (J+l)) := by
  have same : s.1 = t.1 := Fin.ext (left.cta.trans right.word.cta.symm)
  have v := left.visit
  rw [same] at v
  by_cases prev : J+l+1 = I+j ∧ j ≠ 0
  · obtain ⟨m,mi,h,_⟩ := right.prior (pvMark (I+j-1)) (by simp [powerPos,prev.2])
    rw [show I+j-1 = J+l by omega] at h
    exact ⟨m,mi,h⟩
  obtain ⟨_,hz,_,mark,cell,last⟩ := right.stamp
  refine right.prior.behind clock mark cell hz last
    (by simp only [pvMark,MbOp.offset,Bank.Cell]; omega) (on_route v)
    (.received right.lane left.tile) ?_
  have hj := left.tile
  dsimp [Job.receive,whenWritten,time]
  rcases v.compare right.visit with h|h|h <;> split_ifs <;> omega

theorem Load.before (O : Order H) (left : Load H s n w' q J l b u c z' y)
    (right : Write H t i w p I j a c z x) (lt : J+l < I+j) : H.X.Cause y x := by
  have same : s.1 = t.1 := Fin.ext (left.cta.trans right.word.cta.symm)
  have cell : Bank.Cell (229464+8*((J+l)%3)) := by unfold Bank.Cell; omega
  obtain ⟨_,_,ex⟩ := right.word.event
  obtain ⟨m,mi,tick⟩ := earlierWait O.clock left right lt
  obtain ⟨w,v,ew⟩ := wait_of O.clock tick ex mi
  obtain ⟨g,_,signal,_,tag,ea,es,sync⟩ := O.commit same (by omega)
    (on_route left.visit) (.pvDone left.issuer left.tile) tick ew
  obtain ⟨e,_,_,head,read,local_⟩ := left.source.event
  have ng : n < g := by
    refine lt_of_le_of_ne (left.stamp.until O.clock left.prior tag cell
      (on_route left.visit) (.pvDone left.issuer left.tile) (Nat.lt_succ_self _)) ?_
    rintro rfl
    obtain ⟨_,_,hr,one⟩ := left.source.one
    cases CLC.one_own head ea hr ⟨_,one⟩
    cases head.symm.trans ea
  have done := Exec.Issued.reported (x := y) (i := e) (a := .mma (128*u) (64,256) true)
    (s := signal) ⟨by rw [issueOf,read],by rw [asyncOp,head]⟩
    (by rw [obj,acc?,read]; rfl) rfl (H.po head ea (.inl ng))
    (by rw [asyncOp,ea]) (by rw [issueOf,es])
  have cross := sync.base (by rintro ⟨_,_,_,_,h⟩; rw [es] at h; cases h)
    (not_restrictedFence_acc ew)
  obtain ⟨_,hr,four,_⟩ := right.word.record
  obtain ⟨_,_,mb,bi,ef⟩ := to_store right.lane hr four ex ew mi
  have path := (CausalPo.ordinary (H.po ew ef (.inl mb))
    (by rw [tcgen05,ew]; rfl) (by rw [tcgen05,ef])).base
  refine sharedOverwrite ⟨?_,?_⟩ left.hit (by rintro rfl; rw [read] at ex; cases ex)
    ef ex (done.reach.path (cross.trans path)) bi
  · refine proxy_async (c := .mma (128*u) (64,256) true) read rfl
      (by rw [asyncOp,head]) rfl ?_
    intro l hl
    obtain ⟨_,rfl⟩ := local_ _ hl
    obtain ⟨_,_,_,_,_,_,_,space,_⟩ := H.graph
    rw [space]
    nofun
  · intro l hl
    rw [In,Exec.fp,read] at hl
    rw [← same]
    exact local_ l hl

end Publication
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Publication.Load.before
