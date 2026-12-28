import Kernels.FA4SplitContext.SoftBoundary
import Kernels.FA4SplitContext.SoftPeers
import Kernels.FA4SplitContext.SoftGateWait
import Kernels.FA4SplitContext.SoftSpan

/-! # Only a warp peer, the allocation, or a parity test can hold the lane

The instruction before a parity wait is its relaxed test. This stage is
visible even when the acquire itself is unresolved. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Exec Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {σ : Stall c S p f a}
  {xs : List (Entry Location)} {i j k m n d : Nat} {b : σ.E}

def Testing (σ : Stall c S p f a) (t : S.Thread) (b : σ.E)
    (i : Nat) (fp : List Location) (odd : Bool) :=
  ∃ v y, σ.X.ev b = .own t (t,i) 1
    (.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity odd)) v⟩) ∧
    ownAt σ.H.runs t i 0 0 = some
    (.acc ⟨fp,.read (.strong .relaxed .cta) (.test (.parity odd)) y⟩)

def Stalled (σ : Stall c S p f a) (t : S.Thread) (xs : List (Entry Location))
    (j : Nat) :=
  (xs[j]?=some (Prepare.named (S.prog.env t) 2167 2 416 true) ∧
    ¬(Matrix.Gate.phases σ.H).Filled t.2.1.val 0) ∨
  ∃ n z, ∃ P : Combine.Path σ.H t xs z n, ∃ i pc fp odd b,
    xs[j]?=some (Tile.observe pc fp odd) ∧ Combine.Point P i j ∧ σ.Waiting t b ∧
    Testing σ t b i fp odd

theorem posted {r : Record} {u : Nat} {sem v}
    (wait : σ.Waiting t b)
    (send : Sent (S.prog.env t) m r u)
    (hr : (σ.H.runs t)[i]?=some r)
    (ev : σ.X.ev b = .own t (t,i) (u+1) (.acc ⟨[(S.prog.env t).meet full m],
      .read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩)) :
    W15.Joined σ.H t m := by
  obtain ⟨s,y,hit⟩ := send
  obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (m:=i) (n:=u) (j:=1)
    (y:=.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none y⟩)
    (.inr ⟨rfl,Nat.lt_succ_self _⟩) (by
      change ownAt σ.H.runs t i _ _ = _
      rw [ownAt,hr]
      exact hit)
  exact ⟨e,_,_,_,_,he⟩

theorem halt (cover : Span σ.H t xs m n)
    (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b) :
    ∃ j, (startup c f t (t.2.2.val/32)).length ≤ j ∧ j < xs.length ∧
      Prefix σ.H t xs j ∧
      (Stalled σ t xs j ∨
        (W15.Joined σ.H t (meetings (xs.take j)) ∧
         Missing σ.H t (meetings (xs.take j)) ∧ meetings (xs.take j) < n ∧
         ∃ x, xs[j]?=some x ∧ x.meets=1)) := by
  obtain ⟨l,run⟩ := cover.path
  obtain ⟨_,P,i,j,x,r,k,d,o,pt,hx,after_,pre,hs,hr,ev,hit,blocking⟩ :=
    pending_record run rnd ht wait
  have mem : x ∈ xs.drop (startup c f t (t.2.2.val/32)).length :=
    List.mem_iff_getElem?.mpr ⟨j-(startup c f t (t.2.2.val/32)).length,
      by rw [List.getElem?_drop,Nat.add_sub_of_le after_]; exact hx⟩
  obtain ⟨st,hs',hb⟩ := Option.bind_eq_some_iff.mp hit
  have delay := (cover.pulse x mem).delay hs hs' _ (List.mem_of_getElem? hb) blocking
  have block := rnd.blocked t ht b wait
  have small := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨j,after_,small,pre,?_⟩
  cases delay with
  | peer sent inc =>
    refine .inr ⟨posted wait sent hr ev,peer_missing ht block ev,?_,x,hx,inc⟩
    have bound := W15.before_meet hx small
    rw [List.take_length,cover.full,inc] at bound
    exact bound
  | group site =>
    subst x
    exact .inl (.inl ⟨hx,Matrix.Gate.opening_lacks σ.frame ht wait.1 block rfl hs hr ev hit⟩)
  | test site =>
    subst x
    exact .inl (.inr ⟨_,_,P,i,_,_,_,b,hx,pt,wait,W15.parity_wait hs hr ev hit rfl⟩)

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.halt
