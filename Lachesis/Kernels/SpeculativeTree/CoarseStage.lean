import Kernels.SpeculativeTree.CoarseStageCopy
import Kernels.SpeculativeTree.CoarseStageSearch
import Kernels.SpeculativeTree.PathFacts

/-! # First two barriers of the final kernel

Thread zero publishes the sentinel and the best id when no chunk
crosses. Otherwise the published id excludes the crossing chunk.
All other threads proceed directly between the two barriers. -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {j y : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem index_lt {x : Batch} (hm : x.chunks ≤ 512) (b : Nat) :
    (crossing x b).getD (2^32-1) < 2^32 := by
  cases he : crossing x b with
  | none => decide
  | some i => exact lt_of_lt_of_le (crossing_lt he) (hm.trans (by decide))

include H ht

theorem publish (hy : y < 2^32)
    (P : T.Walk j j 287 1 (candidate (calls (t.1.val/3)) t y
      (limit (calls (t.1.val/3)) t.2.1.val)
      ((crossing (calls (t.1.val/3)) t.2.1.val).getD (2^32-1))) []) :
    let x := calls (t.1.val/3)
    T.Walk j (j+4) 291 1 (regs x t) (posted x t y j) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let c := limit x b
  have h := H.final_text (t:=t) ht
  have P := P.put (xs:=[x.vocab,best x b c]) (v:=9232) h rfl rfl rfl rfl
    (FinalShared.dynamic H (t:=t) ht (k:=4) (u:=2) (o:=2048) (by decide) (by decide) rfl rfl)
  have P := FinalShared.store (t:=t) (a:=1024) (v:=y) P h rfl rfl rfl
    (FinalShared.scalar H (t:=t) ht (s:=0) (by decide)) hy rfl
  have P := FinalShared.store (t:=t) (a:=1028) (v:=pref x b c) P h rfl rfl rfl
    (FinalShared.scalar H (t:=t) ht (s:=1) (by decide))
    (lt_of_le_of_lt (pref_le _ _ _) (by decide)) rfl
  have P := FinalShared.store (t:=t) (a:=1032) (v:=(crossing x b).getD (2^32-1)) P h rfl rfl rfl
    (FinalShared.scalar H (t:=t) ht (s:=2) (by decide))
    (index_lt (H.inputs t.1).width.2.2 b) rfl
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem run (start : T.state 0 = (S.prog.env t).start)
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) :
    let x := calls (t.1.val/3)
    ∃ d : Trace, d.Fits x t ∧ T.Walk 0 (d.second+1) 292 2 (regs x t) (d.events x t) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let a := first x t
  let u := t.2.2.val
  have h := H.final_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have ha : a ≤ 76 := by unfold a first; split <;> decide
  have cap : PathFacts 0 x.nodes x.vocab (x.depth-1) (Chunk.path x b) :=
    pathFacts (hx.trees _ hb) hx.sizes.2.2.1
  have P := arrive H (t:=t) ht ok start (cap.cap.trans_lt (by have := hx.depth.2.1; omega))
  obtain ⟨bar,P⟩ := P.barSync h rfl rfl ok.meet
  have P := P.alu (ns:=[u,0]) (w:=ind (u ≠ 0)) h rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show u < 2^32 by omega),Nat.mod_eq_of_lt (show 0 < 2^32 by decide)])
  have P := P.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  have P := P.keep (common x t) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change ∃ d : Trace, d.Fits x t ∧ T.Walk 0 (d.second+1) 292 2 (regs x t) (d.events x t)
  by_cases lead : u = 0
  · rw [ind_zero (show ¬u ≠ 0 from not_not.mpr lead),ite_eq_left rfl] at P
    obtain ⟨j,tt,hj,G,hg⟩ := gather H ht ok lead P.resume
    obtain ⟨y,hy,ey,C⟩ := coin H ht ok lead G.resume
    obtain ⟨k,ss,hk,M,hs⟩ := search H ht ok lead ey C.resume
    have R := publish H ht hy M.resume
    obtain ⟨last,R⟩ := R.barSync h rfl rfl ok.meet
    let d : Trace := ⟨bar,last,y,tt,ss,j,k+4⟩
    refine ⟨d,?_,?_⟩
    · have gj : a+3 ≤ j := G.path.le
      have mk : j+14 ≤ k := M.path.le
      change j ≤ a+3+1280 at hj
      refine ⟨show a < k+4 by omega,show k+4+1 < History.entryStep t+2^20 by omega,
        fun _ => hy,fun _ => ey,fun _ => hg,fun _ => hs,?_,?_,?_⟩
      · exact fun _ => (show a < j ∧ j+5 < k+4-4 by omega)
      · intro _ i r hi
        have lo : a+3 ≤ i := (G.path.record hi).1
        exact ⟨show a < i by omega,(G.path.record hi).2.1⟩
      · intro _ i r hi
        have lo := (M.path.record hi).1
        have upper := (M.path.record hi).2.1
        exact ⟨show j+5 < i by omega,show i < k+4-4 by omega⟩
    · have done := (((P.join G).join C).join M).join R
      have hz : t.2.2.val = 0 := lead
      simpa only [d,Trace.events,hz,↓reduceIte,Nat.add_sub_cancel,List.append_assoc] using done
  · rw [ind_one lead,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    obtain ⟨last,R⟩ := P.barSync h rfl rfl ok.meet
    let d : Trace := ⟨bar,last,0,[],[],0,a+3⟩
    have hz : t.2.2.val ≠ 0 := lead
    refine ⟨d,?_,?_⟩
    · refine ⟨show a < a+3 by omega,show a+3+1 < History.entryStep t+2^20 by omega,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals exact fun h => (hz h).elim
    · have done := R.keep (regs x t) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      simpa only [d,Trace.events,hz,↓reduceIte,List.append_nil] using done

end Lachesis.SpeculativeTree.CoarseStage
#print axioms Lachesis.SpeculativeTree.CoarseStage.run
