import Kernels.FA4Backward.Main.LoadReadRouting

/-! # Every MMA read of a loader byte holds its matching page -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open Issuer

open FA4Causal (spot)

structure DerivativeRead (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (i q n j : Nat) (x : H.E) : Prop where
  who : Selected D t
  turn : i < work D t
  half : q < 2
  term : n < 8
  peer : j < 2
  read : ∃ o op v,
    H.X.ev o = .own t (t,pos t (Issuer.site D t (dqAt D t i q n))) 0 (.issue op) ∧
    op.tcgen05 = true ∧ op.committed = true ∧ op.asyncProxy = true ∧
    H.X.ev x = .unit o ⟨sharedFp t j 64
      (fun l z y => 181248 + spot (128*q+16*n+z) l y),.read .weak (.feed .src) v⟩

private theorem matched {g : Product t} {ls : List Place} {op : AsyncOperand}
    (who : Selected D t)
    (own : H.X.ev f = .own t (t,pos t (Issuer.site D t k)) 0 (.issue g.x.issue))
    (read : H.X.ev x = .unit f ⟨ls,.read .weak (.feed op) v⟩)
    (access : Routed D t k ls op)
    (hit : (some 1,sm c p) ∈ ls) :
    (∃ a i j h, Holding D H pos t a i j k h c p x) ∨
      ∃ i q n j, DerivativeRead D H pos t i q n j x := by
  rcases access hit with ⟨a,i,j,h,m,w,rank,peer,turn,split,span,lease,rfl,rfl⟩|
    ⟨i,q,n,j,turn,hq,hn,hj,rfl,rfl,rfl⟩
  · left
    exact ⟨a,i,j,h,who,rank,peer,turn,split,span,lease,_,_,_,_,_,own,rfl,rfl,rfl,read⟩
  exact .inr ⟨i,q,n,j,who,turn,hq,hn,hj,_,_,_,own,rfl,rfl,rfl,read⟩

private theorem on_route {g : Product t}
    (who : Selected D t) (routes : Routes D t k g)
    (form : shape t (.mma g) m r) (hr : (H.runs t)[pos t (Issuer.site D t k)]? = some r)
    (here : AtIssue H t (pos t (Issuer.site D t k)) x)
    (hit : H.X.In x (some 1,sm c p)) :
    (∃ a i j h, Holding D H pos t a i j k h c p x) ∨
      ∃ i q n j, DerivativeRead D H pos t i q n j x := by
  obtain ⟨u,v,rfl⟩ := form.1
  obtain ⟨o,own,l,hl,ls,op,w,mem,read,loc⟩ := mma_input hr here hit
  exact matched (g:=g) who own read (routes hl mem) loc

private theorem route_score (who : Selected D t) (hi : i < work D t) (hn : n < 8) :
    Routes D t (scoreAt i n) (.score t 17408 1024 0 n) := by
  apply Routes.both
  · exact fun _ hh => Routed.left 17408 rfl rfl (Lease.k who hi hn) hi hn hh
  exact fun _ hh => Routed.right 1024 rfl rfl (Lease.q who hi hn) hi hn hh

private theorem route_gv (who : Selected D t) (hi : i < work D t) (hn : n < 8) :
    Routes D t (gvAt i n) (.score t 50176 115712 256 n) := by
  apply Routes.both
  · exact fun _ hh => Routed.left 50176 rfl rfl (Lease.v who hi hn) hi hn hh
  exact fun _ hh => Routed.right 115712 rfl rfl (Lease.gt who hi hn) hi hn hh

theorem routed {g : Product t} (who : Selected D t)
    (atK : (products D t)[k]? = some (.mma g))
    (form : shape t (.mma g) m r) (hr : (H.runs t)[pos t (Issuer.site D t k)]? = some r)
    (here : AtIssue H t (pos t (Issuer.site D t k)) x)
    (hit : H.X.In x (some 1,sm c p)) :
    (∃ a i j h, Holding D H pos t a i j k h c p x) ∨
      ∃ i q n j, DerivativeRead D H pos t i q n j x := by
  have dest : ∃ d, Destination D t d k := ⟨g.x.d,
    destination who.active who.elect atK (by rw [mark_mma]; simp)⟩
  obtain ⟨_,step⟩ := dest
  cases step with
  | score hm hi =>
    rw [Option.some.inj (atK.symm.trans (score_at who.elect hm hi))] at form
    exact on_route who (route_score who hm hi) form hr here hit
  | gv hm hi =>
    rw [Option.some.inj (atK.symm.trans (gv_at who.elect hm hi))] at form
    exact on_route who (route_gv who hm hi) form hr here hit
  | key hm hi =>
    rw [Option.some.inj (atK.symm.trans (dk_at who.elect hm hi))] at form
    exact on_route who (Routes.kv rfl rfl (Lease.qt who hm hi) hm hi) form hr here hit
  | value hm hi =>
    rw [Option.some.inj (atK.symm.trans (dv_at who.elect hm hi))] at form
    exact on_route who (Routes.kv rfl rfl (Lease.g who hm hi) hm hi) form hr here hit
  | query hm hq hi =>
    rw [Option.some.inj (atK.symm.trans (dq_at who.elect hm hq hi))] at form
    exact on_route who (Routes.dq (Lease.kt who hm hi hq) hm hi hq) form hr here hit

theorem held {g : Product t} (who : Selected D t)
    (atK : (products D t)[k]? = some (.mma g))
    (form : shape t (.mma g) m r) (hr : (H.runs t)[pos t (Issuer.site D t k)]? = some r)
    (here : AtIssue H t (pos t (Issuer.site D t k)) x)
    (zone : TileByte p ∨ 214016 ≤ p) (hit : H.X.In x (some 1,sm c p)) :
    ∃ a i j h, Holding D H pos t a i j k h c p x := by
  rcases routed who atK form hr here hit with leased|⟨i,q,n,j,read⟩
  · exact leased
  obtain ⟨o,op,v,_,_,_,_,ev⟩ := read.read
  rw [In,fp_unit ev] at hit
  obtain ⟨l,hl,z,hz,y,hy,eq⟩ := mem_sharedFp.mp (unmap hit)
  simp [sm_eq] at eq
  have bound := spot_row (r:=128*q+16*n+z) hl hy
  have hw := read.half
  have hn := read.term
  unfold TileByte at zone
  omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.held
