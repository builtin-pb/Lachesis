import Kernels.AllReduce.Norm.Events
import Kernels.AllReduce.Norm.LoadSum

/-! # One whole norm thread

The two operations on the counter are separated by all the arithmetic, and by a grid wait. Keep the group waits and the twelve warp meetings at their own steps. -/

namespace Lachesis.AllReduce.Norm
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def gridAt (tid saveAt : Nat) : Nat := afterWarp tid (saveAt+61) + 66

structure Plan (Q : H.Prefix t) (j r n x u : Nat) where
  first : VectorRead
  notify : Bool
  a : Val
  b : Val
  count : Told
  inc : Val
  saveAt : Nat
  tests : Actions
  V : Nat → Nat
  f : VectorRead
  g : VectorRead
  P : Nat → Nat
  W : Nat → Nat
  sh : Nat → Told
  sh' : Nat → Told
  sync : Told
  partials : VectorRead
  w : VectorRead
  R : Nat → Nat
  reply : Told
  poll : Q.toTrack.Path (afterArrival u (entry t.1.val)+12) saveAt tests
  result : Poll.Result (S.prog.env t) 1 (fun _ => ptr C r x u first) tests (fun _ => V) 1 4
  limit : saveAt ≤ afterArrival u (entry t.1.val)+40
  rows : Rows f g P
  input : W 95 = P 95
  pass : Inputs u 280 W sh
  pass' : Inputs u 305 W sh'
  shared : W 301 = if u%32 < 28 then partials.get 0 else 0
  data : NormData R
  early : ∀ k<163, R k = P k
  middle : ∀ k, 278 ≤ k → k < 318 → R k = W k
  weight : ∀ l<4, R (325+l) = w.get l
  front : Q.toTrack.Walk 0 (gridAt u saveAt) Site.normGrid 12
    (atGrid n x u (C.place (8+r)) (first.get 0) (first.get 1) (first.get 2) (first.get 3))
    (admission t.1.val ++ loadActs (S:=S) t.1 C j r x u (entry t.1.val) first notify a b ++
      arrivals (S:=S) t (entry t.1.val) count inc ++ tests ++ save t.1.val x u saveAt V ++
      rowActs (S:=S) t.1 C j r x u (saveAt+5) f g P ++
      warp (S:=S) t (saveAt+61) W sh sh' sync partials ++
      outActs (S:=S) t.1 C j r x u (afterWarp u (saveAt+61)) w R)
  back : Q.toTrack.Walk (gridAt u saveAt) (afterGrid (gridAt u saveAt) x u)
    (S.prog.env t).code.length 12 []
    (tail (S:=S) t.1 (gridAt u saveAt) n x u (first.get 0) (first.get 1) (first.get 2) (first.get 3) reply)

end Lachesis.AllReduce.Norm
