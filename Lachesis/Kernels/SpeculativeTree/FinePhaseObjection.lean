import Kernels.SpeculativeTree.FinePhaseRegular
import Kernels.SpeculativeTree.ChunkFinalGate

/-! # A meeting at the first disagreement needs a conflicting lane -/

namespace Lachesis.SpeculativeTree.Fine.Plans
open Front Warp
variable {S : Launches} {t : S.Thread} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} (P : Plans H)
  {a : Offers} {m : Nat} {f : Nat → Nat} {r : Record} {o : Offer} {l : Location}

theorem table_eq (ht : t.1.val%3 = 2) (h : P.matched t ((S.prog.env t).meet full m) a)
    (hf : sends (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32) m = some f) :
    a = table (sites calls t.2.1.val t.1.val (t.2.2.val/32) m) f := by
  funext q
  obtain ⟨u,hu,hk,hb,hw,hq,i,hi,hj,v,d,off,eq⟩ := P.matching ht h q
  let Q := P.atThread u hu
  have lt : i < (Q.d.plan (calls (u.1.val/3)) u).count := by
    rcases hi.lt_or_eq with h|e
    · exact h.trans_le Q.lane.before
    exact e ▸ Q.lane.short_lt Q.walk (by rwa [← e])
  obtain ⟨loc,vo⟩ := Q.describes lt off
  have ord : (Q.lane.state i).meets = m := by
    simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at loc
    omega
  have lane : u.2.2.val%32 = q.val := by
    simpa [Env.lane,History.env_tid] using congrArg Fin.val hq
  dsimp only [sent] at vo
  rw [ord,congrArg Fin.val hk,hb,hw,hf,lane] at vo
  exact eq.trans (congrArg some vo)

theorem conflict (ht : t.1.val%3 = 2)
    (hr : (H.runs t)[(P.atThread t ht).lane.cut]? = some r)
    (hit : (r.own[0]?).bind (·[0]?) = some (.meet l o a)) :
    P.objection t ht := by
  let Q := P.atThread t ht
  have lt := Q.lane.short_lt Q.walk (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨loc,good,_,_,z,off⟩ := Meet.boundary
    (Q.lane.scheduled Q.walk (Q.regular ht) (fun _ => True)) trivial hr
    (l:=l) (o:=o) (ins:=a) ⟨0,0,hit⟩
  refine ⟨r,l,o,a,hr,hit,?_⟩
  intro success all
  apply Q.lane.short lt _ hr
  refine ⟨?_,?_,(Q.scheduled lt off).2.replies _ _ _ _ hit good.1 success ?_⟩
  · intro j p b k v hp _ he
    rw [he] at hit
    cases hit
  · intro l' o' ins eq
    rw [eq] at success
    cases success
  · rw [loc] at all
    exact fun _ hf => P.table_eq ht all hf

end Lachesis.SpeculativeTree.Fine.Plans
