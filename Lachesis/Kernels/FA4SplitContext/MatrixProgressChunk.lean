import Kernels.FA4SplitContext.MatrixProgressCross
import Kernels.FA4SplitContext.SoftCollectives

/-! # Contiguous stretches without CTA or parity waits -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
variable {e : Env Reg Location} {ys : S.Thread → List (Entry Location)}

structure Local (e : Env Reg Location) (x : Entry Location) : Prop where
  pulse : Pulse e x
  active : ∀ ⦃m r⦄, x.shape m r → ∀ b, Ev.acc b ∈ r.own.flatten → b.op.blocks → x.meets=1

theorem Local.one (pulse : Pulse e y) (one : y.meets=1) : Local e y :=
  ⟨pulse,fun _ _ _ _ _ _ => one⟩

theorem Local.quiet (zero : y.meets=0)
    (silent : ∀ ⦃m r⦄, y.shape m r → ∀ b, Ev.acc b ∈ r.own.flatten → b.op.blocks → False) :
    Local e y := ⟨.quiet zero silent,fun _ _ shape _ ha h => (silent shape _ ha h).elim⟩

theorem Local.behind (T : Team σ group xs') (ht : group t)
    (ready : (Gate.phases σ.H).Filled t.2.1.val 0) (pending : Pending σ t (xs' t) j)
    (get : (xs' t)[j]?=some y) (here : Local (S.prog.env t) y) :
    W15.Joined σ.H t (meetings ((xs' t).take j)) ∧
    Missing σ.H t (meetings ((xs' t).take j)) ∧ y.meets=1 := by
  obtain ⟨_,_,_,_,P,i,b,wait,pt,other,at_,r,hs,hr,k,l,o,ev,hit,held⟩ := pending
  have eq := Option.some.inj (at_.symm.trans get)
  subst other
  obtain ⟨st,hs',hb⟩ := Option.bind_eq_some_iff.mp hit
  have block := T.rnd.blocked t (T.launch ht) b wait
  have one := here.active hs _ (List.mem_flatten.mpr
    ⟨_,List.mem_of_getElem? hs',List.mem_of_getElem? hb⟩) held
  cases here.pulse.delay hs hs' _ (List.mem_of_getElem? hb) held with
  | peer sent _ =>
    exact ⟨Soft.posted wait sent hr ev,Soft.peer_missing (T.launch ht) block ev,one⟩
  | group site =>
    subst y
    exact (Gate.opening_lacks σ.frame (T.launch ht) wait.1 block rfl hs hr ev hit ready).elim
  | test site =>
    rw [site] at one
    cases one

theorem Reached.chunk (R : Reached σ group xs' lo) (T : Team σ group xs')
    (ready : ∀ ⦃t⦄, group t → (Gate.phases σ.H).Filled t.2.1.val 0)
    (sp : ∀ ⦃t⦄, group t → ys t <+: (xs' t).drop (lo t))
    (len : ∀ ⦃t⦄, group t → hi t=lo t+(ys t).length)
    (aligned : ∀ ⦃t u : S.Thread⦄, group t → group u → t.2.1.val=u.2.1.val →
      t.2.2.val/32=u.2.2.val/32 → meetings (ys t) = meetings (ys u))
    (steps : ∀ ⦃t⦄, group t → ∀ y ∈ ys t, Local (S.prog.env t) y) :
    Reached σ group xs' hi := by
  have place {t j y} (ht : group t) (low : lo t≤ j) (high : j< hi t)
      (get : (xs' t)[j]?=some y) : Local (S.prog.env t) y := by
    obtain ⟨tail,eq⟩ := sp ht
    have at_ : ((xs' t).drop (lo t))[j-lo t]?=some y := by
      rw [List.getElem?_drop,Nat.add_sub_of_le low];exact get
    rw [len ht] at high
    rw [←eq,List.getElem?_append_left (by omega)] at at_
    exact steps ht _ (List.mem_of_getElem? at_)
  have where_ {t} (ht : group t) := tally (hi:=hi) (ys:=ys) R ht (sp ht) (len ht)
  refine R.cross T (fun _ ht => (where_ ht).1) ?_
    (fun _ _ _ ht a b g => (place ht a b g).pulse) ?_
  · intro t u ht hu hx hw
    rw [(where_ ht).2,(where_ hu).2,R.aligned ht hu hx hw,aligned ht hu hx hw]
  intro t j ht low high pend
  have get := List.getElem?_eq_getElem pend.lt
  obtain ⟨met,miss,one⟩ := (place ht low high get).behind T ht (ready ht) pend get
  refine ⟨met,miss,?_⟩
  have lt := W15.before_meet get high
  rw [one] at lt
  exact lt

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
