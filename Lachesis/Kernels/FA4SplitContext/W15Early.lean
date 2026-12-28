import Kernels.FA4SplitContext.W15Waiting

/-! # A lane waiting for the initial empty word cannot have returned it -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Exec
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {σ : Stall c S p f a} {b : σ.E} {i j k l m n pc stop : Nat} {live : Bool}
  {xs : List (Entry Location)} {z : State} {x : Entry Location}
  {P : Combine.Path σ.H t xs z n} {y : Ev Location}

theorem initial_empty (A : Track σ.H t live stop xs) (good : Exact P)
    (D : Domains σ.H) (G : Setup σ.H) (R : Returns σ.H)
    (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (wait : σ.Waiting t b) (ev : σ.X.ev b = .own t (t,i) k y)
    (point : Combine.Point P i j) (hx : xs[j]? = some x)
    (before : live = true → key x.pc ≤ key 727) :
    (arrivals σ.H t.2.1.val true).card < 512 := by
  obtain ⟨upper,all⟩ := empty_count σ.frame D G R t.2.1.val
  refine upper.lt_of_ne ?_
  intro eq
  obtain ⟨u,hu,ux,uid,e,h,v,he⟩ := all.mp eq _ (Tile.limits σ.H ht).2
  obtain rfl := AllReduce.thread_ext (hu.trans ht.symm) ux uid
  have active := sender_live σ.frame D ht warp (empty:=true) (v:=v) he
  have running := A.active.mpr active
  obtain ⟨_,_,rfl⟩ := A.run running

  have mark : Marks P i x := ⟨j,hx,point⟩
  have ret := (release_mark (empty:=true) (v:=v) P he (good.bound he)).1
  have later : i < h := (positions mark ret A.order).mpr ((before running).trans_lt (by change 728 < 740; decide))
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  exact wait.1.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property
      (Prog.po_own ro ev (σ.hp.own_iff.mp he) (.inl later)))

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.initial_empty
