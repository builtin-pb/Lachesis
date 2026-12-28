import Kernels.FA4SplitContext.MatrixProgressWait
import Kernels.FA4SplitContext.W15Lane

/-! # A stalled poll rules out any later peer exchange in the same warp -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
variable {pc : Nat} {odd : Bool} {fp : List Location}

def Crossed (H : History c S p f a) (u : S.Thread) (m : Nat) :=
  ∃ e i sem v, H.X.ev e=.own u (u,i) 1
    (.acc ⟨[(S.prog.env u).meet full m],.read sem (.wait (.reached 32)) v⟩)

def Bounded (t : S.Thread) (xs : List (Entry Location)) (j : Nat) :=
  ∀ ⦃d y r m o ins⦄, d < j → xs[d]?=some y → y.shape (meetings (xs.take d)) r →
    Ev.meet ((S.prog.env t).meet full m) o ins ∈ r.own.flatten → m < meetings (xs.take j)

theorem crossed {g z n} {P : Combine.Path H t xs z n} {w : H.E} {z' : Ev Location}
    (ht : t.1.val=1) (ev : H.X.ev w = .own t (t,i) k z') (pt : Combine.Point P i d)
    (lt : j < d) (get : xs[j]?=some (Prepare.exchange (S.prog.env t) pc g)) :
    Crossed H t (meetings (xs.take j)) := by
  obtain ⟨sm,r,hr,hs,reply⟩ := pt.prior lt get
  have vis := H.visible_before ev sm hr
  obtain ⟨s,V,_,hm,rfl⟩ := exchange_done hs reply
  obtain ⟨e,he⟩ := vis (k:=1) (j:=0) rfl
  refine ⟨e,P.along.pos j,.weak,V.own 1,?_⟩
  rw [←hm,←(Tile.units H ht).1]
  exact he

theorem Pending.uncrossed (pend : Pending σ t xs j)
    (ht : t.1.val=1) (hu : u.1.val=1) (hx : t.2.1.val=u.2.1.val)
    (hw : t.2.2.val/32=u.2.2.val/32)
    (get : xs[j]?=some (Tile.observe pc fp odd))
    (rank : Bounded t xs j) (le : meetings (xs.take j)≤ m) (met : Crossed σ.H u m) :
    False := by
  obtain ⟨e,_,_,_,ok⟩ := met
  obtain ⟨v,a,d',q,_,_,o,ins,hv,vx,vw,same,arr,offer⟩ :=
    W15.lane_joined σ.H hu ok (S.prog.env t).lane
  have eq := congrArg Fin.val same
  rw [Tile.lane,Tile.lane] at eq
  have stamp := Combine.same_thread (t:=v) (u:=t)
    (hv.trans (hu.trans ht.symm)) (vx.trans hx.symm) (by omega)
  subst v
  obtain ⟨_,_,P,i,b,wait,pt,_,_,ev,sample⟩ := pend.test get
  have prior : d'< i := by
    rcases lt_trichotomy d' i with lt|rfl|gt
    · exact lt
    · obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp sample
      obtain ⟨_,_,rfl⟩ := pt.shape get hr
      rcases q with _|_|q <;> simp [ownAt,hr] at offer
    obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
    have later := Prog.po_own ro ev (σ.hp.own_iff.mp arr) (.inl gt)
    exact (wait.1.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ a.property later)).elim
  obtain ⟨r,hr,st⟩ := Option.bind_eq_some_iff.mp offer
  obtain ⟨s,hs,mem⟩ := Option.bind_eq_some_iff.mp st
  have own := List.mem_flatten.mpr ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? mem⟩
  obtain ⟨k,y,pos,ky,shape⟩ := Combine.at_point P (prior.le.trans pt.upper) hr
    (by rintro rfl;simp at own)
  have loc : (S.prog.env u).meet full m=(S.prog.env t).meet full m := by
    rw [History.meet,History.meet,hx,hw,ht,hu]
  rw [loc] at own
  exact le.not_gt (rank ((pos.order pt).mp prior) ky shape own)

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
