import Kernels.FA4Backward.Main.ComputeValueWork
import Kernels.FA4Backward.Main.ComputeValueOrder

/-! # Read-from between two successive multiplies

After inverting the paired instruction, the model supplies Pipe in
three directions. D precedes the next C. All earlier D writes precede
the chosen D, and C precedes all later D writes. Two writes at the
first position must coincide. At the second position the read cannot
see its own unit's eventual result. -/

namespace Lachesis.Backward.Main.Product
open Front Setup Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {p q : Product t} {u u' : Told} {v v' : Pick} {j m n : Nat}
  {o e f w : H.E} {l : Place} {a : AsyncOp}

/-- The other writes at a given cell are either ordered by the
surrounding protocol or come from this same accumulator's stream,
outside the open interval between these two records. -/
def Window (H : History S) (t : S.Thread) (a : AsyncOp) (m n : Nat) : Prop :=
  ∀ w e, Work H t m a w → Work H t n a e → H.X.Writes w → H.X.Reads e →
  ∀ l, H.X.In w l → H.X.In e l →
  ∀ f, H.X.Writes f → H.X.In f l → ¬H.X.IsInit f →
    H.X.Cause f w ∨ H.X.Cause e f ∨
    ∃ i, Work H t i a f ∧ (i ≤ m ∨ n ≤ i) ∧ Touch H f l ∧ H.X.operand? f = none

theorem Work.before (x : Work H t m p.x.issue w) (y : Work H t n p.x.issue e)
    (lt : m < n)
    (matchOp : (H.X.operand? w = none ∧ H.X.operand? e = some .acc) ∨
      ((H.X.operand? w = none ∨ H.X.operand? w = some .acc) ∧ H.X.operand? e = none)) :
    H.X.BaseCause w e := by
  obtain ⟨i,own,wi⟩ := x
  obtain ⟨k,read,ek⟩ := y
  apply BasePath.reach
  refine Pipe.base ⟨i,k,p.x.issue,p.x.issue,⟨wi,by rw [asyncOp,own]⟩,
    ⟨ek,by rw [asyncOp,read]⟩,H.po own read (.inl lt),?_,nofun⟩
  rcases matchOp with ⟨left,right⟩|⟨left|left,right⟩ <;>
    simp [left,right,Mma.issue,pipes]

theorem feed (h : Active D t)
    (first : (H.runs t)[m]? = some (p.record u v))
    (second : (H.runs t)[n]? = some (q.record u' v'))
    (x : Work H t m p.x.issue w) (y : Work H t n q.x.issue e)
    (issue : p.x.issue = q.x.issue)
    (outputs : ∀ j, outFp t j p.x = outFp t j q.x)
    (clean : q.Clean) (lt : m < n) (order : Window H t p.x.issue m n)
    (wr : H.X.Writes w) (rd : H.X.Reads e)
    (hw : H.X.In w l) (he : H.X.In e l) : H.X.rf w l e := by
  obtain ⟨write,opW,j,cell⟩ := Work.write h first x wr hw
  rw [outputs] at cell
  obtain ⟨read,opR,plain,same⟩ := Work.read h second y rd he clean cell
  rw [← issue] at y same
  refine write.source read wr rd plain (Work.before (p:=p) x y lt (.inl ⟨opW,opR⟩)) ?_
  intro f fr hit ni ne
  rcases order w e x y wr rd l hw he f fr hit ni with bef|aft|⟨i,z,side,touch,none⟩
  · exact .inl bef
  · exact .inr (.inl aft)
  rcases side with le|le
  · rcases Nat.lt_or_eq_of_le le with lt|rfl
    · exact .inl (touch.cause write ne (Work.before (p:=p) z x lt (.inr ⟨.inl none,opW⟩)))
    exact (ne (Work.unique first x z wr fr hw hit)).elim
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · exact .inr (.inl (read.cause touch (by rintro rfl; exact plain fr)
      (Work.before (p:=p) y z lt (.inr ⟨.inr opR,none⟩))))
  exact .inr (.inr (same f fr hit z))

theorem Issued.feeds {x y : Product.Issued D H j}
    (first : x.Recorded) (second : y.Recorded) (clean : y.p.Clean)
    (thread : x.t = y.t) (rows : x.p.x.m = y.p.x.m) (col : x.p.x.d = y.p.x.d)
    (lt : x.n < y.n) (order : Window H x.t x.p.x.issue x.n y.n) : x.Feeds y := by
  obtain ⟨t,p,m,u,v,i,ht,hp,ex⟩ := x
  obtain ⟨s,q,n,a,b,k,hs,hq,ey⟩ := y
  change t = s at thread
  subst s
  intro w e wi ek wr rd l hw he
  refine feed (p:=p) (q:=q) (m:=m) (n:=n) (u:=u) (v:=v) (u':=a) (v':=b) ht first second ⟨_,ex.issue,wi⟩ ⟨_,ey.issue,ek⟩ ?_
    (sameOutput ht hs rfl hp.layout hq.layout rows col) clean lt order wr rd hw he
  change p.x.m = q.x.m at rows
  change p.x.d = q.x.d at col
  simp only [Mma.issue,hp.layout.kind,hq.layout.kind,hp.layout.cols,hq.layout.cols,rows,col]

end Lachesis.Backward.Main.Product
#print axioms Lachesis.Backward.Main.Product.Issued.feeds
