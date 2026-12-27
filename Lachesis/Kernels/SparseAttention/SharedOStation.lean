import Kernels.SparseAttention.SharedOType
import Kernels.SparseAttention.SharedOProgram
import Kernels.SparseAttention.MemoryTime

/-! # The opening fence and output batch are determined by the PV wait -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

theorem lastCell (B : Nat) : Bank.Cell (pvMark B).offset := by
  change Bank.Cell (229464+8*(B%3))
  unfold Bank.Cell
  omega

private theorem sameMark (clock : Bank.Clock H) (s : Prior H t i S)
    (sm : S.mark = some (pvMark B)) (t' : Prior H t i T) (tm : T.mark = some (pvMark B')) :
    B = B' ∧ S.stores = T.stores := by
  obtain ⟨j,ji,hj,_,sj,pj⟩ := s _ sm
  obtain ⟨n,ni,hn,_,sn,pn⟩ := t' _ tm
  have l := pj (lastCell B)
  have r := pn (lastCell B')
  have eq : j = n := by
    rcases lt_trichotomy j n with lt|eq|lt
    · have := clock.before hj (lastCell B) lt; omega
    · exact eq
    · have := clock.before hn (lastCell B') lt; omega
  subst n
  have marks := clock.same hj hn (lastCell B) (lastCell B')
  simp [pvMark] at marks
  exact ⟨by omega,sj.trans sn.symm⟩

theorem proxyAt {evt : Ev Loc} {stage : Nat}
    (ev : H.X.ev e = .own t (t,i) stage evt)
    (lt : j < i) (proxy : Seen (H.runs t) j Proxy) :
    ∃ f, H.X.ev f = .own t (t,j) 0 (.fence (.proxy (.sp .shared))) := by
  obtain ⟨_,hr,yes⟩ := proxy
  unfold Proxy at yes
  exact H.earlier ev (.inl lt) (n := 0) (j := 0)
    (z := .fence (.proxy (.sp .shared))) (by rw [own_at hr,yes]; rfl)

theorem station {evt : Ev Loc} {p' : Nat} {clear : Bool}
    (clock : Bank.Clock H)
    (hw : wp t < 4) (cta : t.1.val = c)
    (vis : AtRow H t w p' I) (end_ : B'+1 = I+tiles k w)
    (ev : H.X.ev e = .own t (t,i) 0 evt)
    (s : Prior H t i S) (sm : S.mark = some (pvMark B'))
    (t' : Prior H t i T)
    (frame : Holds H t i T (batch B p a v clear))
    (vis' : ∃ w I, AtRow H t w p I ∧ B+1 = I+tiles k w) :
    Station H c t i B' p' ∧ a*8+v = S.stores ∧
      Named.turn (H.runs t) t.1 .all i = B'+1+5*p'+1+a := by
  obtain ⟨tm,count,j,lt,fence,phase,span⟩ := frame.window
  obtain ⟨rfl,sc⟩ := sameMark clock s sm t' tm
  obtain ⟨r,J,x,eq⟩ := vis'
  have same : p = p' := by
    have := Visit.compare vis x
    unfold tiles at *
    omega
  subst p
  obtain ⟨f,hf⟩ := proxyAt ev lt fence
  exact ⟨⟨cta,hw,⟨w,I,vis,end_⟩,⟨S,s,sm⟩,j,f,lt,hf,phase,span⟩,by omega,frame.full⟩

theorem single {evt : Ev Loc} (ev : H.X.ev e = .own t (t,i) 0 evt)
    (hr : (H.runs t)[i]? = some R) {u : Ev Loc} (one : R.own[0]? = some [u]) :
    R.own[0]? = some [evt] := by
  obtain ⟨_,n,eq,h⟩ := H.own ev
  cases eq
  rw [own_at hr,one] at h
  cases List.mem_singleton.mp (List.mem_of_getElem? (show [u][n]? = some evt from h))
  exact one

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.station
