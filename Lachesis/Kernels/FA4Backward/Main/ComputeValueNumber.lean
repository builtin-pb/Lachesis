import Kernels.FA4Backward.Main.ComputeValueItem

/-! # Assigning the ordinal uses the decoded direction and operand -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x d r c k n g z : Nat}
  {a e : H.E} {op : AsyncOp} {p : Product t} {slot : Option Nat}

theorem make_matrix {b : Told} {v : Pick}
    (h : Kind D t k p slot) (hr : (H.runs t)[pos t (site D t k)]? = some (p.record b v))
    (row : r < 128)
    (rw : H.X.Writes e ∧ H.X.operand? e = none ∨
      H.X.Reads e ∧ p.x.accumulate = true ∧ H.X.operand? e = some .acc)
    (lo : p.x.d ≤ d) (hi : d < p.x.d + (if p.x.m=128 then 64 else 128))
    (act : Data D H pos c r d e t (site D t k) p.x.issue) :
    Matrix D H pos t c r d e p.x.d k := by
  rw [h.width] at hi
  refine ⟨by rw [← h.op]; exact act,row,lo,hi,h.atDest,
    rw.imp_right (fun y => ⟨y.1,y.2.2⟩),p,slot,b,v,h,rfl,hr,?_⟩
  exact fun rd => (rw.resolve_left fun bad => act.payload.2.2 rd bad.1).2.1

theorem factor_number (h : Kind D t k p slot) (row : r < 128)
    (read : H.X.Reads e) (operand : H.X.operand? e = some .tmem)
    (s : ∃ z, slot = some z ∧ z ≤ d ∧ d < z+8)
    (act : Data D H pos c r d e t (site D t k) p.x.issue) :
    ∃ i x j, Factor D H pos t c r d e i x j := by
  obtain ⟨z,rfl,lo,hi⟩ := s
  cases h with
  | @key i j turn chunk =>
    exact ⟨i,1,j,act,turn,by decide,chunk,row,lo,hi,read,operand⟩
  | @value i j turn chunk =>
    exact ⟨i,0,j,act,turn,by decide,chunk,row,lo,hi,read,operand⟩

theorem Label.item (h : Label D H pos e u c r d n op)
    (root : Pairing D t c)
    (act : Data D H pos c r d e u n op) :
    ∃ k, Item D H pos t c r d e k := by
  have group := Compute.group_bound u
  cases h with
  | multiply role even el kind hr owner row component =>
    obtain ⟨j,hj,eq⟩ := owner
    have home : block u = c-c%2 := by omega
    obtain rfl : t = u := root.unique ⟨⟨act.active,even,role,el⟩,home⟩
    rcases component with ⟨rw,lo,hi⟩|⟨read,operand,factor⟩
    · exact ⟨_,.matrix (make_matrix kind hr row rw lo hi act)⟩
    obtain ⟨_,_,_,entry⟩ := factor_number kind row read operand factor act
    exact ⟨_,.factor entry⟩
  | @read i x g hw hi hx hg owner row lo up rd =>
    unfold Compute.readCol at lo up
    exact ⟨_,.fetch (u:=u) (i:=i) (x:=x) (g:=g)
      ⟨act,hw,hi,hx,hg,owner,by omega,by omega,by omega,rd⟩⟩
  | @store i x g pc m b ws hw hi hx hg owner row lo up wr hr =>
    exact ⟨_,.put (u:=u) (i:=i) (x:=x) (g:=g)
      ⟨act,hw,hi,hx,hg,owner,row,lo,up,wr,m,pc,b,ws,hr⟩⟩
  | @query i g hw hi hg owner row lo up rd =>
    exact ⟨_,.query (u:=u) (i:=i) (g:=g)
      ⟨act,hw,hi,hg,owner,by omega,by omega,by omega,rd⟩⟩
  | @final g w hw _ hg owner row lo up rd =>
    unfold Final.column at lo up
    exact ⟨_,.burst (u:=u) (w:=w) (g:=g) ⟨act,hw,owner,by omega,by omega,by omega,rd⟩⟩

theorem Census.item (a : Census D H pos) (root : Pairing D t c)
    (v : Visit H e (some 1,.cell c r d)) (p : Payload H e) :
    ∃ k, Item D H pos t c r d e k := by
  obtain ⟨_,_,_,x⟩ := a.numerical v p
  exact x.label.item root x

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Census.item
