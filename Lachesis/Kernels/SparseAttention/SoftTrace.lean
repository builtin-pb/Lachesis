import Kernels.SparseAttention.SoftTraceFetch
import Kernels.SparseAttention.SoftTraceUpdate

/-! # Extracting one lane's tile from a completed trace -/

namespace Lachesis.SparseAttention.Tree.Trace
open Front Soft
variable {k : KLaunch} {t : Thread k} {m n r i j : Nat} {xs : List Tree.Item}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.maxSteps 220

private theorem recenter (moves : Bool) (both old : Nat) (next : Nat → Nat → Bool → Tree)
    (tr : Trace m (if moves then
      remember (fun g => G high [both,old] (g 0) ∧
        ∃ delta, G .sub [old,g 0] delta ∧ Float.Holds .ex2 false [delta] (g 1))
        fun g => next (g 0) (g 1) true
    else next old one false) xs n .done) :
    ∃ pre ys c a, xs = pre ++ ys ∧ pre.length = moves.toNat ∧
      (if moves then G high [both,old] c ∧
        ∃ delta, G .sub [old,c] delta ∧ Float.Holds .ex2 false [delta] a
       else c = old ∧ a = one) ∧
      Trace m (next c a moves) ys n .done := by
  cases moves
  · exact ⟨[],xs,old,one,rfl,rfl,⟨rfl,rfl⟩,tr⟩
  · simp only [↓reduceIte] at tr
    obtain ⟨x,ys,rfl,hx,tr⟩ := tr.uncons
    exact ⟨[x],ys,x.pick.num 0,x.pick.num 1,rfl,rfl,hx.effect.2,tr⟩

theorem softTile {top total center : Nat} {next : Nat → Nat → Nat → Tree}
    (tr : Trace m (Tree.softTile t r i j top total center next) xs n .done) :
    ∃ pre ys, ∃ a : Tile, xs = pre ++ ys ∧ pre.length = 37 + a.moves.toNat ∧
      a.Sites t i m pre ∧ a.Facts k top total center ∧
      Trace (m+7) (handoff t i j a.lane.factor a.moves a.q
        (next a.lane.top a.lane.total a.lane.center)) ys n .done := by
  unfold Tree.softTile at tr
  obtain ⟨pre,xs,f,g,recv,score,word,rfl,len,fetch,ava,before,doneScores,mask,doneMask,paired,adds,tr⟩ := exchange tr
  obtain ⟨x29,xs,rfl,-,tr⟩ := tr.uncons
  obtain ⟨x30,xs,rfl,peak,tr⟩ := tr.uncons
  obtain ⟨x31,xs,rfl,saved,tr⟩ := tr.uncons
  obtain ⟨x32,xs,rfl,sync,tr⟩ := tr.uncons
  obtain ⟨x33,xs,rfl,loaded,tr⟩ := tr.uncons
  obtain ⟨x34,xs,rfl,ch,tr⟩ := tr.uncons
  obtain ⟨x35,xs,rfl,voted,tr⟩ := tr.uncons
  let z := x34.pick.num
  let moves := voteOf .any x35.told.ins != 0
  obtain ⟨steps,xs,c,a,rfl,stepsLen,move,tr⟩ :=
    recenter moves (z 0) center (m := m+7) (fun c a yes =>
      softPower k score c total a fun y q => handoff t i j a yes q (next (z 1) y c)) tr
  obtain ⟨x,ys,rfl,exp,tr⟩ := tr.uncons
  obtain ⟨p,neg,hneg,hpower,hsum,hq⟩ := exp.effect.2
  let post := x29::x30::x31::x32::x33::x34::x35::(steps ++ [x])
  let q := fun j => x.pick.num (j+1)
  let lane : Lane := ⟨component score,x30.pick.num 0,z 0,z 2,z 1,c,a,p,rounded q,x.pick.num 0⟩
  let tile : Tile := ⟨lane,moves,word,f,g,recv,values 4 x33.told x33.pick 0,q⟩
  refine ⟨pre++post,ys,tile,?_,?_,?_,?_,tr⟩
  · simp only [post,List.append_assoc,List.cons_append,List.nil_append]
  · change _ = 37 + moves.toNat
    simp only [post,List.length_append,List.length_cons,List.length_nil,len,stepsLen]
    omega
  · unfold MaskRead at mask
    refine ⟨⟨fetch.beginTile.append _,fetch.lo.append _,fetch.hi.append _⟩,
      ⟨ava.scores.append _,ava.mask.append _,ava.after.append _⟩,
      before.append _,doneScores.append _,mask.append _,doneMask.append _,
      ⟨paired.ready.append _,fun l hl => (paired.send l hl).append _,paired.barrier.append _,
       fun l hl => (paired.read l hl).append _⟩,
      ⟨x31,?_,saved,trivial⟩,⟨x32,?_,sync,trivial⟩,⟨x33,?_,loaded,rfl⟩,⟨x35,?_,voted,rfl⟩⟩
    all_goals (rw [List.getElem?_append_right (by omega),len]; rfl)
  · refine ⟨?_,peak.effect.2,ch.effect.2.1,ch.effect.2.2.1,ch.effect.2.2.2,move,
      ⟨neg,hneg,hpower⟩,hsum,rfl,hq⟩
    intro l hl bound
    refine adds.lane hl ?_
    split
    · exact bound
    · decide

end Lachesis.SparseAttention.Tree.Trace

#print axioms Lachesis.SparseAttention.Tree.Trace.softTile
