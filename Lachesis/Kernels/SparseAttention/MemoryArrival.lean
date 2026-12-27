import Kernels.SparseAttention.MemoryInput
import Kernels.SparseAttention.BankPaid
import Kernels.SparseAttention.MemoryRelay

/-! # The exact completion heard by the issuer

A query or gather transfer completes on its own word. The generic
rotary copy is instead reported by the later cp.async arrive-on. -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o seat : Nat} {rot : Bool} {e u a w : H.E} {v : Val}

theorem paid (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (site : H.AtTick t i (.arrive o p seat)) (cell : Bank.Cell o)
    (head : H.X.ev u = .own t (t,i) 0 (.issue .bulkMb)) :
    ∃ a op x, H.X.ev a = .unit u (.signal (mb t.1 o) op x) ∧ op.obj = true := by
  obtain ⟨q,index⟩ := O.clock.label site cell
  obtain ⟨a,_,_,pay⟩ := O.clock.paid (History.Here.all he t i) site cell index
  have one {x : H.E} {y : Ev Loc} (eq : H.X.ev x = .own t (t,i) 0 y) : u = x := by
    obtain ⟨_,hr,tag,_⟩ := O.clock.tag site
    apply CLC.one_own head eq hr
    cases tag <;> exact ⟨_,rfl⟩
  cases pay with
  | own eq _ =>
    obtain rfl := one eq
    cases head.symm.trans eq
  | signal eq h =>
    obtain rfl := one eq
    exact ⟨_,_,_,h,by simp⟩

theorem hear (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (site : H.AtTick t i (.arrive o p seat)) (cell : Bank.Cell o)
    (fill : Fill H c z e t i .bulkMb)
    (same : t.1 = s.1) (seen : H.AtTick s j (.wait o (p+1)))
    (ew : H.X.ev w = .own s (s,j) 1 (CLC.waited s.1 o (p+1) v)) : H.X.BaseCause e w := by
  obtain ⟨u,head,issued⟩ := fill.head
  obtain ⟨a,op,x,ea,objA⟩ := paid O he site cell head
  have done : H.X.CompletedBy e a := by
    refine ⟨fill.payload.data.1,.inl ⟨⟨u,issued,by rw [issueOf,ea]⟩,?_⟩⟩
    rw [Exec.obj,acc?,ea]
    exact objA
  have sync := O.sync same cell site seen (.signal head ea) (by rw [rel,ea,acc?,ea];rfl) ew
  exact done.reach.path (sync.base (by rintro ⟨_,_,_,_,h⟩;cases ea.symm.trans h)
    (not_restrictedFence_acc ew))

/-- All issuers of shared reads are the same elected lane. The
producer's completed operation reaches that lane's wait. -/
structure Ready (H : History k d) (c : Nat) (e : H.E) (m : Nat) : Prop where
  sender : ∀ t : Thread k, Issuer t → t.1.val = c →
    ∃ y ∈ work k H.runs t.1, ∃ o p, Bank.Cell o ∧ Pulse t y (Progress.wait m o p) ∧
      (H.X.proxy e = .generic → o = 229536) ∧
      ∀ j w v, H.AtTick t j (.wait o p) →
      H.X.ev w = .own t (t,j) 1 (CLC.waited t.1 o p v) → H.X.BaseCause e w

theorem space {ls : List Loc} (local_ : LocalBytes c ls) :
    ls.all (H.X.space · != .tmem) := by
  apply List.all_eq_true.mpr
  intro l h
  obtain ⟨_,rfl⟩ := local_ _ h
  rw [H.graph.space]
  rfl

theorem sharedFill (f : Fill H c z e t i .bulkMb) : Shared H c e := by
  refine ⟨?_,f.localBytes⟩
  obtain ⟨_,h,ex⟩ := f.head
  obtain ⟨b,hb⟩ := unitOf_some ex
  have hm := f.written.proxy_ne
  have obj := f.payload.data.1
  have sp := space (H := H) f.localBytes
  rw [Exec.fp,hb] at sp
  rw [Exec.obj,acc?,hb] at obj
  change b.op.obj = false at obj
  rcases h0 : b.op.operand? with _|(_|_|_|a) <;>
    simp [proxy,hb,h0,asyncOp,h,obj,sp,AsyncOp.asyncProxy,AsyncOp.bulk] at hm ⊢

theorem genericFill (f : Fill H c z e t i .cpAsync) : H.X.proxy e = .generic := by
  obtain ⟨_,h,ex⟩ := f.head
  obtain ⟨b,hb⟩ := unitOf_some ex
  have hm := f.written.proxy_ne
  rcases h0 : b.op.operand? with _|(_|_|_|a) <;>
    simp [proxy,hb,h0,asyncOp,h,AsyncOp.asyncProxy,AsyncOp.bulk,AsyncOp.tcgen05,AsyncOp.committed] at hm ⊢

theorem Query.ready (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (a : Query H c z e t n r p I rot i) :
    Ready H c e (time I + if rot then 91 else 94) := by
  constructor
  intro s hw same
  obtain rfl := Bank.one_issuer a.issuer hw (Fin.ext (a.cta.trans same.symm))
  have cell : Bank.Cell (Box.qbar rot) := by unfold Bank.Cell;cases rot <;> decide
  refine ⟨_,on_route a.visit,_,_,cell,?_,?_,fun _ _ _ => hear O he a.stamp cell a.body rfl⟩
  · cases rot
    · exact .qReady hw
    · exact .ropeReady hw
  · intro h
    cases (sharedFill a.body).1.symm.trans h

theorem Gather.ready (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (a : Gather H c z e t n r p I j g i) :
    Ready H c e (time (I+j)+140+2*(i/4)) := by
  constructor
  intro s hw same
  have eq : t.1 = s.1 := Fin.ext (a.cta.trans same.symm)
  have vis := a.visit
  rw [eq] at vis
  have hi := a.strip
  have cell : Bank.Cell (Box.target ((I+j)%3) i) := by unfold Bank.Cell Box.target;omega
  refine ⟨_,on_route vis,_,_,cell,.mainReady hw a.tile (by omega),?_,
    fun _ _ _ => hear O he a.stamp cell a.body eq⟩
  intro h
  cases (sharedFill a.body).1.symm.trans h

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Query.ready
