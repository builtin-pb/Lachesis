import Kernels.SpeculativeTree.LoopScore
import Kernels.SpeculativeTree.LoopLink
import Kernels.SpeculativeTree.LoopChoice
import Kernels.SpeculativeTree.LoopAccept
import Kernels.SpeculativeTree.LoopRound

/-! Induction on the sibling links, retaining the decoded value of
the actual accumulator across rejection. Each attempted child needs
at most nine setup, eight comparison and twenty-five update steps. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow Loop

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Initial (S:=S) (calls (t.1.val/3)) t))}
  {b p j i a k : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

include H

theorem loop_inner {cs : List Nat} {src A : Nat}
    (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    (hp : p < (calls (t.1.val/3)).nodes)
    (hd : j+1 < (calls (t.1.val/3)).depth)
    (hn : cs ≠ [] → j+1 < (calls (t.1.val/3)).nodes)
    (ha : Float.f32.ex false a = Float.f32.ex false A)
    (hs : ∀ i ∈ cs, i ∈ ((calls (t.1.val/3)).tree b).children p)
    (hl : (calls (t.1.val/3)).Links S.launches[t.1].ℓ b src cs)
    (P : T.Walk k k (ready (calls (t.1.val/3)) b p j a cs).1 0
      (ready (calls (t.1.val/3)) b p j a cs).2 []) :
    let x := calls (t.1.val/3)
    let r := tryChildren (x.tree b) x.single x.acc (supplied x b) p A cs
    ∃ l rs, l ≤ k+4+48*cs.length ∧
      T.Walk k l (nextRow x b p j r.2).1 0 (nextRow x b p j r.2).2 rs ∧
      Effects (S:=S) x t rs (rowWrites x b p j r) := by
  let x := calls (t.1.val/3)
  have h := H.walk_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  induction cs generalizing k a A src with
  | nil =>
    have U := stopped_branch (x:=x) (b:=b) (p:=p) (j:=j) h P
    exact ⟨k+4,[],by simp,U,Effects.nil⟩
  | cons i cs ih =>
    let z := (x.tree b).token i
    let q := (x.tree b).prob p z
    let s := fp .add A q
    let test := below 0 q && ((Lachesis.SpeculativeTree.supplied x b).test p (fp .div s x.acc) || !below q x.single)
    have hi := hs i List.mem_cons_self
    have hs' := fun m hm => hs m (List.mem_cons_of_mem _ hm)
    rw [Batch.Links] at hl
    obtain ⟨rs,R,E⟩ := H.loop_score (t:=t) (j:=j) (a:=a) ht hb hp hi P
    obtain ⟨l,w,hL,hw,Q⟩ := Loop.choice h hx.thresholds.1 ha R.resume
    have C : T.Walk k l (if test then 76 else 97) 0 (loaded x b p j i w) rs := by
      have QQ := R.join Q
      rw [List.append_nil] at QQ
      exact QQ
    dsimp only
    rw [tryChildren]
    dsimp only
    have hnj := hn (by simp)
    by_cases e : test = true
    · rw [ite_eq_left e] at C
      dsimp only [test,s,q,z,x] at e
      rw [ite_eq_left e]
      obtain ⟨ss,U,F⟩ := H.loop_accept (t:=t) ht hb hp hi hd hnj C.resume
      exact ⟨l+25,rs ++ ss,by simp only [List.length_cons]; omega,C.join U,E.append F⟩
    · rw [ite_eq_right e] at C
      dsimp only [test,s,q,z,x] at e
      rw [ite_eq_right e]
      obtain ⟨ss,F,U⟩ := H.loop_reject (t:=t) ht hb hp hi hs' hl.2 C.resume
      have Z : T.Walk l (l+9) (ready x b p j w cs).1 0 (ready x b p j w cs).2 ss := by
        cases cs <;> exact U
      obtain ⟨l',rs',hL',Q',E'⟩ := ih (fun _ => hnj) hw hs' hl.2 Z.resume
      exact ⟨l',(rs ++ ss) ++ rs',by simp only [List.length_cons]; omega,
        (C.join Z).join Q',(E.append F).append E'⟩

end Lachesis.SpeculativeTree.History
