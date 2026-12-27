import Kernels.SparseAttention.SharedO
import Kernels.SparseAttention.MemorySpanLast

/-! # Turns identified by the last PV wait on a completed row -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

structure Final (H : History k d) (t : Thread k) (i B : Nat) : Prop where
  soft : wp t < 4
  afterWait : ∃ m < i, H.AtTick t m (pvMark B) ∧
    ∀ j op, m < j → j < i → H.AtTick t j op → False

theorem Final.identify (h : Final H t i B) (clock : Bank.Clock H)
    (site : Station H c t i B' p) : B = B' := by
  obtain ⟨_,pr,mark⟩ := site.fromPV
  obtain ⟨_,lt,wait,none⟩ := h.afterWait
  have := pr.previous clock mark (lastCell B') wait (lastCell B) lt none
  simp [pvMark] at this
  omega

private theorem low (O : Order H)
    (hz : z < 204800) (event : H.X.IsMemOp e) (ni : ¬ H.X.IsInit e)
    (hit : H.X.In e (sm c z))
    (role : ∀ {s j R}, Occurs H e s j R → wp s < 4) :
    ∃ B wr, Outgoing H c z e B wr := by
  obtain ⟨t,i,r,_,_,a⟩ := actualShared O.clock
    (fun safe => by have := safe _ _ rfl; omega) event hit ni
  have hw := role a.occurs
  rcases a.site with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|cons
  · omega
  · omega
  · omega
  · exact outgoing O a hit hz cons

theorem Final.write {fp : List Loc} (h : Final H t i B)
    (O : Order H) (hz : z < 204800)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩))
    (hit : H.X.In e (sm c z)) : Outgoing H c z e B true := by
  have wr : H.X.Writes e := by rw [Writes,ev,acc?,ev];rfl
  have small : ∀ {s j R}, Occurs H e s j R → wp s < 4 := by
    intro s j R occ
    cases occ with
    | own eq _ => cases eq.symm.trans ev; exact h.soft
    | unit eq _ _ _ => cases eq.symm.trans ev
  obtain ⟨_,_,out⟩ := low O hz (.inr wr) (by simp [IsInit,ev]) hit small
  obtain rfl := out.writes.mp wr
  cases out.detail with
  | write site =>
    obtain ⟨_,_,ew⟩ := site.event
    cases ew.symm.trans ev
    exact (h.identify O.clock site.toStation).symm ▸ out

theorem Final.read {fp : List Loc} (h : Final H t i B)
    (O : Order H) (hz : z < 204800)
    (head : H.X.ev f = .own t (t,i) 0 (.issue .bulkGroup))
    (ev : H.X.ev e = .unit f ⟨fp,.read .weak (.feed .src) u⟩)
    (hit : H.X.In e (sm c z)) : Outgoing H c z e B false := by
  have rd : H.X.Reads e := by rw [Reads,acc?,ev];rfl
  have small : ∀ {s j R}, Occurs H e s j R → wp s < 4 := by
    intro s j R occ
    cases occ with
    | own eq _ => cases eq.symm.trans ev
    | unit eq other _ _ =>
      cases eq.symm.trans ev
      cases other.symm.trans head
      exact h.soft
  obtain ⟨_,_,out⟩ := low O hz (.inl rd) rd.not_init hit small
  cases out.detail with
  | write site =>
    obtain ⟨_,_,ew⟩ := site.event
    cases ew.symm.trans ev
  | read site =>
    obtain ⟨_,_,_,issue,er,_⟩ := site.event
    cases er.symm.trans ev
    cases issue.symm.trans head
    exact (h.identify O.clock site.toStation).symm ▸ out

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.Final.read
