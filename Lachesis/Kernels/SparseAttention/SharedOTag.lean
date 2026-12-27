import Kernels.SparseAttention.SharedOStation

/-! # Tagging an output writer or strip source with the executed batch -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

private theorem written {live : Bool} {fp : List Loc}
    (clock : Bank.Clock H) (hw : wp t < 4) (cta : t.1.val = c)
    (vis : AtRow H t w p I) (end_ : B+1 = I+tiles k w)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩))
    (pos : OutByte (B%3) z (t.2.val/64) a (t.2.val%64) v)
    (pr : Prior H t i (chunks t B live a v))
    (hr : (H.runs t)[i]? = some R) (one : ∃ y, R.own[0]? = some [y])
    (store : Cursor.isStore R = true)
    (len : fp.length = 16) (hit : sm c z ∈ fp) : Write H c z e B t i p a v := by
  obtain ⟨_,single'⟩ := one
  have site := single ev hr single'
  have chunk : Chunk R := ⟨_,_,site,len,c,z,by have := pos.bounds; omega,hit⟩
  obtain ⟨s,T,_,frame,prev,info⟩ := here clock hw (H.past_of ev) hr
    (by rintro rfl; cases site)
  obtain ⟨r,q,J,j,l,_,vv,_,hl,⟨cl,rfl⟩,_⟩ := info.chunk chunk
  obtain ⟨st,exp,turn⟩ := station clock hw cta vis end_ ev pr rfl prev frame
    ⟨r,J,vv,by unfold tiles; omega⟩
  change j*8+l = 8*a+v at exp
  have := pos.2.2.2.1
  exact ⟨st,pos,pr.store rfl (lastCell B) hr store,by omega,⟨_,_,ev⟩,_,hr,chunk⟩

private theorem read {live : Bool} {fp : List Loc}
    (clock : Bank.Clock H) (hw : wp t < 4) (cta : t.1.val = c)
    (vis : AtRow H t w p I) (end_ : B+1 = I+tiles k w)
    (head : H.X.ev f = .own t (t,i) 0 (.issue .bulkGroup))
    (ev : H.X.ev e = .unit f ⟨fp,.read .weak (.feed .src) u⟩)
    (pos : ∃ h v, OutByte (B%3) z (wp t) a h v)
    (pr : Prior H t i (chunks t B live a 8))
    (hr : (H.runs t)[i]? = some R) (one : ∃ y, R.own[0]? = some [y])
    (local_ : ∀ l ∈ fp, ∃ o, l = sm t.1 o) : Read H c z e B t i p a := by
  obtain ⟨_,single'⟩ := one
  have site := single head hr single'
  obtain ⟨s,T,_,frame,prev,info⟩ := here clock hw (H.past_of head) hr
    (by rintro rfl; cases site)
  obtain ⟨r,q,J,j,_,vv,_,_,_,rfl,_⟩ := info.bulk site
  obtain ⟨st,exp,turn⟩ := station clock hw cta vis end_ head pr rfl prev frame
    ⟨r,J,vv,by unfold tiles; omega⟩
  change (j+1)*8+0 = 8*a+8 at exp
  exact ⟨st,pos,by omega,⟨f,fp,u,head,ev,local_⟩,_,hr,site⟩

theorem tag (clock : Bank.Clock H) (a : Actual H e t i R S tick)
    (hit : H.X.In e (sm c z)) (lo : z < 204800) (cons : Consumed H.runs t S tick R) :
    ∃ B wr, Tagged H c z e B wr := by
  obtain ⟨hw,_,w,p,I,vis,lane⟩ := cons
  have prev := a.prior
  have end_ : I+tiles k w-1+1 = I+tiles k w := by unfold tiles; omega
  cases lane.byte (row_lt H.setup vis (H.setup.cta t)) a.occurs a.recd hit with
  | prob hj ha word =>
    have := word.min
    unfold Soft.prob Layout.p at this
    omega
  | chunk ha hv cta pos event recd =>
    obtain ⟨_,ev⟩ := event
    obtain ⟨_,_,hr,one,store⟩ := recd
    exact ⟨_,_,.write (written clock hw cta vis end_ ev (chunk_byte hw ha hv pos)
      prev hr ⟨_,one⟩ store (by simp [smBytesAt]) pos)⟩
  | send ha hw' _ cta pos event recd =>
    obtain ⟨f,v,head,ev⟩ := event
    obtain ⟨_,_,hr,one,_⟩ := recd
    refine ⟨_,_,.read (read clock hw cta vis end_ head ev (send_byte hw' ha pos)
      prev hr ⟨_,one⟩ ?_)⟩
    intro _ mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,rfl⟩

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.tag
