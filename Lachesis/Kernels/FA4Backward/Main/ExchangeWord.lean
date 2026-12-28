import Kernels.FA4Backward.Main.ExchangeEvents
import Kernels.FA4Backward.Main.LoadReadBay
import Kernels.FA4Backward.Main.TrafficRegion

/-! # Unique ownership of a dS byte within a tile

Recover the vector and thread from the swizzled address and the
four-byte event from its index within the store. -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

open FA4Causal (spot_inj)

theorem Put.index (u : Put D H pos t i g k e) (live : H.X.In e (some 1,sm c p))
    {name : H.E → Name S.Thread Place}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    block t = c ∧ address t g k ≤ p ∧ p < address t g k + 16 ∧
    name e = .own t (pos t (putAt D t i g k)) 0 ((p-address t g k)/4) := by
  obtain ⟨a,v,own⟩ := u.own
  obtain ⟨n,j,eq,hx,hj⟩ := Prog.own_name hn own
  have en : n = pos t (putAt D t i g k) := (Prod.mk.inj eq).2.symm
  subst n
  obtain ⟨ws,hr⟩ := u.record
  rw [ownAt,hr,Option.bind_some] at hj
  have bound : j < 4 := by
    rw [← spill_width ws t (address t g k)]
    exact List.getElem?_eq_some_iff.mp (show
      ((Reduce.spill t (address t g k) ws.val).own[0]?.getD [])[j]? =
        some (.acc ⟨sharedBytes (block t) a 4,.write .weak v⟩) from hj) |>.1
  obtain ⟨_,cell⟩ := spill_event ws t (address t g k) bound
  have loc := (Lachesis.Access.mk.inj (Ev.acc.inj (Option.some.inj (cell.symm.trans hj)))).1
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4),←loc] at live
  obtain ⟨b,hb,he⟩ := mem_sharedBytes.mp live
  simp [sm_eq] at he
  refine ⟨by omega,by omega,by omega,?_⟩
  rwa [show (p-address t g k)/4 = j by omega]

theorem Put.span (a : Put D H pos t i g k e) (live : H.X.In e (some 1,sm c p)) :
    block t = c ∧ origin t g ≤ p ∧ p < origin t g+16384 := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨ct,lo,hi,_⟩ := a.index live hn
  have b := Main.Traffic.piece (p:=origin t g) t a.vec
  unfold address at lo hi
  exact ⟨ct,by omega,by omega⟩

theorem Put.point (a : Put D H pos t i g k e) (live : H.X.In e (some 1,sm c p)) :
    ∃ r < 8, ∃ z < 2, p = origin t g +
      spot (tid t%128) (32*Final.group t+8*k+r) z := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨_,lo,hi,_⟩ := a.index live hn
  let b := p-address t g k
  refine ⟨b/2,by unfold b; omega,b%2,by omega,?_⟩
  have part := Compute.piece t (origin t g) a.vec (r:=b/2) (y:=b%2)
    (by unfold b; omega) (by omega)
  rw [← part]
  unfold b address at *
  omega

theorem Put.meet (a : Put D H pos t i g k e) (b : Put D H pos u j h n y)
    (hx : H.X.In e (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) :
    t = u ∧ g = h ∧ k = n := by
  obtain ⟨ct,l,r⟩ := a.span hx
  obtain ⟨cu,l',r'⟩ := b.span hy
  have gh : g = h := by
    have := a.half
    have := b.half
    unfold origin at *
    split_ifs at l r l' r' <;> omega
  subst h
  obtain ⟨s,hs,z,hz,le⟩ := a.point hx
  obtain ⟨s',hs',z',hz',ri⟩ := b.point hy
  rw [show origin u g = origin t g by unfold origin; rw [cu,ct]] at ri
  have rk := a.vec
  have rn := b.vec
  have fg := Compute.group_bound t
  have fg' := Compute.group_bound u
  have eq := Nat.add_left_cancel (le.symm.trans ri)
  obtain ⟨row,col,_⟩ := spot_inj (by omega) hz (by omega) hz' eq
  obtain ⟨lt,gt⟩ := a.role
  obtain ⟨lu,gu⟩ := b.role
  rw [Final.group_tid,Final.group_tid] at col
  unfold warp at lt gt lu gu
  exact ⟨Setup.thread_ext (a.active.launch.trans b.active.launch.symm) (ct.trans cu.symm)
    (by omega),rfl,by omega⟩

theorem Put.unique (a : Put D H pos t i g k e) (b : Put D H pos u i h n y)
    (hx : H.X.In e (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) : e = y := by
  obtain ⟨rfl,rfl,rfl⟩ := a.meet b hx hy
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  exact inj ((a.index hx hn).2.2.2.trans (b.index hy hn).2.2.2.symm)

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Put.unique
