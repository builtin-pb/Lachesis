import Kernels.SparseAttention.MemorySlot

/-! # Uniqueness at a common issue -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j h z c : Nat} {e f u v : H.E} {r : Rec} {l : Loc}
    {x y : Option AsyncOperand} {op op' : AsyncOp} {b g : Bool}
    {s : Cursor} {w p I : Nat}

theorem Single.writes (one : Single r l) (hr : (H.runs t)[i]? = some r)
    (he : H.X.issueOf e = some u) (hf : H.X.issueOf f = some u)
    (head : H.X.ev u = .own t (t,i) 0 (.issue op)) (hit : H.X.In e l) (hit' : H.X.In f l)
    (wr : H.X.Writes e) (wr' : H.X.Writes f) : e = f := by
  obtain ⟨a,ea⟩ := Exec.unitOf_some he
  obtain ⟨b,eb⟩ := Exec.unitOf_some hf
  obtain ⟨name,hi,_,hn,_⟩ := H.graph
  obtain ⟨_,_,u,j,r₀,d,ex,h1,h2,h3,h4⟩ := Prog.unit_name hn ea
  obtain ⟨_,_,u',j',r',d',ey,h1',h2',h3',h4'⟩ := Prog.unit_name hn eb
  obtain ⟨_,_,h0,h0',_⟩ := Prog.own_name hn head
  cases h0
  rw [h0'] at h3 h3'
  cases h3; cases h3'
  rw [hr] at h1 h1'
  cases h1; cases h1'
  have p : CLC.renamed (H := H) a d := ⟨_,_,_,_,h4⟩
  have q : CLC.renamed (H := H) b d' := ⟨_,_,_,_,h4'⟩
  obtain ⟨n,slot⟩ := one
  obtain ⟨rfl,rfl⟩ := slot _ _ _ h2
    (by rw [← p.fp.1]; simpa [Exec.In,Exec.fp,ea] using hit)
    (by rw [← p.fp.2.1]; simpa [Exec.Writes,Exec.acc?,ea] using wr)
  obtain ⟨_,rfl⟩ := slot _ _ _ h2'
    (by rw [← q.fp.1]; simpa [Exec.In,Exec.fp,eb] using hit')
    (by rw [← q.fp.2.1]; simpa [Exec.Writes,Exec.acc?,eb] using wr')
  exact hi (ex.trans ey.symm)

theorem Tensor.shared (left : Tensor H e t i w p I h z s op x b)
    (right : UnitOf H f t i op' y g) : H.X.SameUnit e f := by
  obtain ⟨_,hr,one⟩ := left.one
  obtain ⟨u,hu,ei⟩ := left.body.head
  obtain ⟨v,hv,fi⟩ := right.head
  obtain rfl := CLC.one_own hu hv hr ⟨_,one⟩
  exact ⟨_,ei,fi⟩

theorem Tensor.equal (clock : Bank.Clock H) (left : Tensor H e t i w p I h z s op x b)
    (right : UnitOf H f t i op' y g) (hit : H.X.In e (.cell c h z))
    (hit' : H.X.In f (.cell c h z)) (wr : H.X.Writes e) (wr' : H.X.Writes f) : e = f := by
  obtain ⟨u,hu,ei⟩ := left.body.head
  obtain ⟨_,ei',fi⟩ := left.shared right
  obtain rfl := Option.some.inj (ei.symm.trans ei')
  have nonempty : H.X.issueOf e ≠ none := by rw [ei]; nofun
  obtain ⟨t',i',r,_,_,at_⟩ := actualUnit clock hit nonempty
  obtain ⟨_,b,mem⟩ := at_.occurs.member at_.recd hit nonempty
  have piece := mem.piece
  have recd := at_.recd
  have site := at_.site
  have key : t = t' ∧ i = i' := by
    cases at_.occurs with
    | own h _ => exact (nonempty (by rw [Exec.issueOf,h])).elim
    | unit he ha _ _ =>
      rw [Exec.issueOf,he] at ei
      cases ei
      cases hu.symm.trans ha
      exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := key
  obtain ⟨_,hr,one⟩ := left.one
  cases hr.symm.trans recd
  have head : ∃ tail, r.own = [.issue op] :: tail := by
    cases hx : r.own with
    | nil => simp [hx] at one
    | cons a tl => simp [hx] at one; exact ⟨tl,by rw [one]⟩
  obtain ⟨_,head⟩ := head
  obtain rfl := (mem.fromIssue head).writes.mp wr
  exact (site.single piece).writes recd ei fi hu hit hit' wr wr'

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Tensor.equal
