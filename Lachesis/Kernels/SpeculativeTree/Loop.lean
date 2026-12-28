import Kernels.SpeculativeTree.LoopInner
import Kernels.SpeculativeTree.WalkBudget

/-! From the first child load to the stores at the stopped row.
On an accepted edge, remove all the current siblings from the possible
future edges. This bounds both the next path index and total steps. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow Loop

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Initial (S:=S) (calls (t.1.val/3)) t))}
  {b p j i a k : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

include H

private theorem outer {d : Nat} {rank : Nat → Nat}
    (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    (hr : ∀ p < (calls (t.1.val/3)).nodes, ∀ i ∈ ((calls (t.1.val/3)).tree b).children p,
      0 < i ∧ i < (calls (t.1.val/3)).nodes ∧ rank p < rank i ∧
        ((calls (t.1.val/3)).tree b).token i < (calls (t.1.val/3)).vocab)
    (hp : p < (calls (t.1.val/3)).nodes)
    (hd : j+1+(d+1) = (calls (t.1.val/3)).depth)
    (hj : j + remaining ((calls (t.1.val/3)).tree b) rank (calls (t.1.val/3)).nodes p <
      (calls (t.1.val/3)).nodes)
    (P : T.Walk k k 51 0 (beforeLoop (calls (t.1.val/3)) b p j) []) :
    let x := calls (t.1.val/3)
    let w := walk (x.tree b) x.single x.acc (supplied x b) (d+1) p
    ∃ l rs, l ≤ k + 64*(remaining (x.tree b) rank x.nodes p + 1) ∧
      T.Walk k l 110 0 (afterLoop x b w.stop (j+w.accepted.length)) rs ∧
      Effects (S:=S) x t rs (loopWrites x b p j w) := by
  let x := calls (t.1.val/3)
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  induction d using Nat.strong_induction_on generalizing j p k with
  | ind d ih =>
    let cs := (x.tree b).children p
    let m := remaining (x.tree b) rank x.nodes p
    have hlen : cs.length ≤ m := remaining_here hp
    change j + m < x.nodes at hj
    change j+1+(d+1) = x.depth at hd
    have hn : cs ≠ [] → j+1 < x.nodes := fun h => by
      have := List.length_pos_iff.mpr h
      omega
    obtain ⟨ss,F,V⟩ := H.loop_child (t:=t) ht hb hp P
    have W : T.Walk k (k+8) (ready x b p j 0 cs).1 0 (ready x b p j 0 cs).2 ss := by
      cases hc : cs with
      | nil =>
        rw [show (x.tree b).children p = [] from hc] at V
        exact V
      | cons i tail =>
        rw [show (x.tree b).children p = i::tail from hc] at V
        exact V
    obtain ⟨l,rs,hL,U,E⟩ := H.loop_inner (t:=t) (j:=j) (a:=0) (A:=0) ht hb hp
      (show j+1 < x.depth by omega) hn rfl (fun _ hi => hi) (hx.children b hb p hp) W.resume
    have R := W.join U
    have G := F.append E
    change l ≤ k+8+4+48*cs.length at hL
    dsimp only
    rw [walk]
    cases he : tryChildren (x.tree b) x.single x.acc (supplied x b) p 0 cs with
    | mk zs child =>
      rw [he] at R G
      cases child with
      | none =>
        exact ⟨l,ss ++ rs,by change l ≤ k+64*(m+1); omega,R,no_child G⟩
      | some i =>
        have hi : i ∈ cs := (tryChildren_accept (congrArg Prod.snd he)).1
        have hpos : 0 < cs.length := List.length_pos_of_mem hi
        obtain ⟨_,hin,hpi,_⟩ := hr p hp i hi
        have hmi : cs.length + remaining (x.tree b) rank x.nodes i ≤ m :=
          remaining_step hp hpi
        change T.Walk k l (if j+2 < x.depth then 51 else 110) 0
          (beforeLoop x b i (j+1)) (ss ++ rs) at R
        cases d with
        | zero =>
          rw [ite_eq_right (by omega : ¬j+2 < x.depth)] at R
          exact ⟨l,ss ++ rs,by change l ≤ k+64*(m+1); omega,
            R.keep (afterLoop x b i (j+1)) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,by
              simpa only [walk,List.append_nil] using last_child G⟩
        | succ d =>
          rw [ite_eq_left (by omega : j+2 < x.depth)] at R
          have hn' : j+1 + remaining (x.tree b) rank x.nodes i < x.nodes := by omega
          obtain ⟨u,us,hU,B,M⟩ := ih d (Nat.lt_succ_self d) hin
            (show j+1+1+(d+1) = x.depth by omega) hn' R.resume hx
          change u ≤ l + 64*(remaining (x.tree b) rank x.nodes i + 1) at hU
          refine ⟨u,(ss ++ rs) ++ us, by change u ≤ k+64*(m+1); omega,?_,accepted (G.append M)⟩
          simp only [List.length_cons,Nat.add_right_comm j 1] at B ⊢
          exact R.join B

theorem loops (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    (hd : 1 < (calls (t.1.val/3)).depth)
    (P : T.Walk k k 51 0 (beforeLoop (calls (t.1.val/3)) b 0 0) []) :
    let x := calls (t.1.val/3)
    let w := walk (x.tree b) x.single x.acc (supplied x b) (x.depth-1) 0
    ∃ l rs, l ≤ k + 2^22 ∧ T.Walk k l 110 0 (afterLoop x b w.stop w.accepted.length) rs ∧
      Effects (S:=S) x t rs (loopWrites x b 0 0 w) := by
  let x := calls (t.1.val/3)
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have ht' := hx.trees b hb
  obtain ⟨rank,hr⟩ := ht'.acyclic
  have hmax := remaining_le (rank:=rank) (p:=0) ht'
  have hn := hx.sizes.2.2
  change 1 < x.depth at hd
  obtain ⟨l,rs,hL,U,E⟩ := H.outer (t:=t) (d:=x.depth-2) ht hb hr hn.1
    (show 0+1+(x.depth-2+1) = x.depth by omega) (by change 0 + remaining (x.tree b) rank x.nodes 0 < x.nodes; omega) P
  rw [show x.depth-2+1 = x.depth-1 by omega, Nat.zero_add] at U
  rw [show x.depth-2+1 = x.depth-1 by omega] at E
  change l ≤ k + 64*(remaining (x.tree b) rank x.nodes 0 + 1) at hL
  exact ⟨l,rs,by omega,U,E⟩

#print axioms loops
end Lachesis.SpeculativeTree.History
