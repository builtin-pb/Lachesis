import Kernels.SparseAttention.SharedODrain
import Kernels.SparseAttention.OutputFence

/-! # Publication and reuse of a staged output strip -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

theorem bell (clock : Bank.Clock H) (soft : wp t < 4)
    (ev : H.X.ev x = .own t (t,i) 2 (Named.arrival t.1 .all u)) :
    Closed (H.runs t) i ∧
    (Sent (H.runs t) i .drained ∨ ∃ w p I, AtRow H t w p I ∧
      I+tiles k w+5*p < Named.turn (H.runs t) t.1 .all i ∧
      Named.turn (H.runs t) t.1 .all i ≤ I+tiles k w+5*p+4) := by
  obtain ⟨R,v,hr,mk⟩ := Grant.found ev
  obtain ⟨s,_,_,holds,_,report⟩ := here clock soft (H.past_of ev) hr
    (by rintro rfl; cases mk.1)
  obtain ⟨clear,how⟩ := report.bell ⟨_,_,mk.1,List.mem_singleton_self _⟩
  refine ⟨holds.close clear,?_⟩
  rcases how with done|rest
  · exact .inl (done ▸ holds.sent)
  · rw [holds.full]
    exact .inr rest

theorem Station.compare (left : Station H c s i B p) (right : Station H c t j B' q)
    (le : B ≤ B') : p ≤ q ∧ (B < B' → p < q) := by
  have eq : s.1 = t.1 := Fin.ext (left.cta.trans right.cta.symm)
  obtain ⟨r,I,a,h⟩ := left.visit
  obtain ⟨w,J,b,g⟩ := right.visit
  rw [eq] at a
  rcases a.compare b with ⟨rfl,rfl,rfl⟩|lt|gt
  · omega
  · omega
  · have : 0 < tiles k r := by unfold tiles; omega
    omega

theorem Station.member (site : Station H c t i B p) : Named.Member t .all := by
  have := site.soft
  unfold wp at this
  change t.2.val < 128
  omega

theorem Write.publish {l : Nat} (clock : Bank.Clock H)
    (left : Write H c z e B s i p a v) (right : Read H c z f B' t j q l)
    (le : B ≤ B') : H.X.Cause e f := by
  have eq : s.1 = t.1 := Fin.ext (left.cta.trans right.cta.symm)
  obtain ⟨_,_,pos⟩ := right.byte
  obtain ⟨_,rfl,_⟩ := left.byte.same (by omega) (by omega) pos
  have less : Named.turn (H.runs s) s.1 .all i < Named.turn (H.runs t) t.1 .all j := by
    have := left.compare right.toStation le
    rw [left.turn,right.turn]
    omega
  obtain ⟨_,_,_,head,read,local_⟩ := right.event
  obtain ⟨g,x,_,u,y,_,_,le',uj,_,arr,wait,sync⟩ :=
    bridge eq left.member (H.past_of head) less
  obtain ⟨_,hr,_,_,one,_⟩ := left.record
  have ig := beforeBell arr le' hr ⟨_,one⟩
  obtain ⟨_,_,ft,tg,proxy⟩ := left.afterProxy arr ig (bell clock left.soft arr).1
  obtain ⟨_,_,write⟩ := left.event
  have first := (CausalPo.ordinary (H.po proxy arr (.inl tg))
    (by rw [tcgen05,proxy]) (by rw [tcgen05,arr];rfl)).base
  have middle := sync.base (not_restrictedFence_acc arr) (not_restrictedFence_acc wait)
  have last := (CausalPo.ordinary (H.po wait head (.inl uj))
    (by rw [tcgen05,wait];rfl) (by rw [tcgen05,head];rfl)).base
  exact History.source_cause eq write proxy head read local_ ft ((first.trans middle).trans last)

theorem Read.before {l : Nat} (clock : Bank.Clock H)
    (left : Read H c z e B s i p a) (right : Write H c z f B' t j q l v)
    (hit : H.X.In e (sm c z)) (lt : B < B') : H.X.Cause e f := by
  have eq : s.1 = t.1 := Fin.ext (left.cta.trans right.cta.symm)
  obtain ⟨h,y,pos⟩ := left.byte
  obtain ⟨g,_,gj,proxy,turn,_⟩ := right.openAt
  have less : Named.turn (H.runs s) s.1 .all i < Named.turn (H.runs t) t.1 .all g := by
    have := (left.compare right.toStation lt.le).2 lt
    have := pos.2.1
    rw [left.turn,turn]
    omega
  obtain ⟨n,x,_,u,y',_,_,le',ug,same,arr,wait,sync⟩ :=
    bridge eq left.member (H.past_of proxy) less
  obtain ⟨_,hr,one⟩ := left.record
  have lt' := beforeBell arr le' hr ⟨_,one⟩
  have drained : Sent (H.runs s) n .drained := by
    rcases (bell clock left.soft arr).2 with h|⟨w,p,I,vis,bounds⟩
    · exact h
    obtain ⟨r,J,current,eq'⟩ := right.visit
    unfold AtRow at vis
    rw [eq] at vis
    rcases vis.compare current with ⟨rfl,rfl,rfl⟩|a|a <;> omega
  have done := left.complete lt' arr (by rw [tcgen05,arr];rfl) drained
  have middle := sync.base (not_restrictedFence_acc arr) (not_restrictedFence_acc wait)
  have last := (CausalPo.ordinary (H.po wait proxy (.inl ug))
    (by rw [tcgen05,wait];rfl) (by rw [tcgen05,proxy])).base
  obtain ⟨_,_,write⟩ := right.event
  obtain ⟨_,_,_,_,read,_⟩ := left.event
  exact sharedOverwrite (by rw [right.cta]; exact left.shared) hit
    (by rintro rfl; cases read.symm.trans write)
    proxy write (done.path (middle.trans last)) gj

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.Read.before
