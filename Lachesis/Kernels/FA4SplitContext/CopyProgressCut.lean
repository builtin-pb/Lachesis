import Kernels.FA4SplitContext.CopyProgressPeer
import Kernels.FA4SplitContext.CopyProgressWalk

/-! # The meeting boundary of a stalled test
No event past this meeting can be visible on the elected lane. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
open Matrix.Progress (Pending)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {j i k m n d l : Nat} {pc : Nat} {odd : Bool} {fp : List Location}

def Ceiling {H : History c S p f a} (R : Runner H B t) (m : Nat) :=
  ∀ ⦃i j k y q⦄, Combine.Point R.path i j → H.X.ev q=.own t (t,i) k y →
    meetings ((active c p f t B.b).take j) ≤ m

def Paused (σ : Stall c S p f a) (R : Runner σ.H B t) (m : Nat) :=
  Ceiling R m ∧ ∃ v i b fp odd, InWarp R v ∧ Probe v.2.1.val (base B) (Soft.size B) m fp odd ∧
    σ.Waiting v b ∧ Soft.Testing σ v b i fp odd

private theorem limit (h : InWarp R v)
    (pending : Pending σ v (active c p f v B.b) j)
    (get : (active c p f v B.b)[j]?=some (observe pc fp odd)) :
    Ceiling R (meetings ((active c p f v B.b).take j)) := by
  intro l a k y q here charge
  by_contra! late
  obtain ⟨_,_,P,i,b,wait,pt,_,_,ev,_⟩ := pending.test get
  obtain ⟨e,u,g,_,_,_,_,arr,mark⟩ := joined (main R).script (main R).launch
    here charge h.launch h.cta (h.warp.trans (main R).warp.symm) late
  have prior : u≤ i := by
    by_contra! after_
    obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
    exact wait.1.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property
      (Prog.po_own ro ev (σ.hp.own_iff.mp arr) (.inl after_)))
  obtain ⟨r,hr,at_⟩ := Option.bind_eq_some_iff.mp (id mark)
  obtain ⟨st,hs,ht⟩ := Option.bind_eq_some_iff.mp at_
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? ht⟩
  obtain ⟨d,s,point,hit,shape⟩ := Combine.at_point P (prior.trans pt.upper) hr
    (by rintro rfl;simp at hs)
  have le : d≤j := le_of_not_gt (fun gt => prior.not_gt ((pt.order point).mpr gt))
  have role := h.script.locate hit
  rw [Nat.zero_add] at role
  have rank := (role.predict shape mem).1
  have one : s.meets=1 := by
    cases role with
    | plain _ no | pinned _ no => exact (no _ shape _ _ _ mem).elim
    | speaks count _ _ => exact count
  rcases le.eq_or_lt with rfl|lt
  · cases Option.some.inj (hit.symm.trans get)
    cases one
  have bound := W15.before_meet hit lt
  omega

theorem local_or_test (rnd : σ.Round 1) (h : InWarp R v)
    (pending : Pending σ v (active c p f v B.b) j) :
    let m := meetings ((active c p f v B.b).take j)
    Paused σ R m ∨ (W15.Joined σ.H v m ∧ Soft.Missing σ.H v m ∧
      m < meetings (active c p f v B.b)) := by
  have get := List.getElem?_eq_getElem pending.lt
  rcases h.step pending.1 get with ⟨local_,pc⟩ | ⟨_,_,_,eq,test⟩
  swap
  · rw [eq] at get
    obtain ⟨_,_,_,i,b,wait,_,probe⟩ := pending.test get
    exact .inl ⟨limit h pending get,v,i,b,_,_,h,test,wait,probe⟩
  obtain ⟨_,_,_,_,_,i,b,wait,_,s,hit,r,hs,hr,k,d,o,ev,mem,block⟩ := pending
  have eq := Option.some.inj (get.symm.trans hit)
  rw [eq] at get pc local_
  obtain ⟨st,st_,seen⟩ := Option.bind_eq_some_iff.mp mem
  have one := local_.active hs _ (List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? st_,List.mem_of_getElem? seen⟩) block
  cases local_.pulse.delay hs st_ _ (List.mem_of_getElem? seen) block with
  | peer sent _ =>
    refine .inr ⟨Soft.posted wait sent hr ev,
      Soft.peer_missing h.launch (rnd.blocked v h.launch b wait) ev,?_⟩
    have bound := W15.before_meet get (List.getElem?_eq_some_iff.mp get).1
    rw [List.take_length,one] at bound
    exact bound
  | group site =>
    have neq := pc.resolve_left (by omega)
    exact (neq (by rw [site];rfl)).elim
  | test site => rw [site] at one;cases one

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.local_or_test
