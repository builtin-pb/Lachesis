import Kernels.SpeculativeTree.ChunkFetchOrder
import Kernels.SpeculativeTree.FinePhaseRead

/-! # Safety of the final CTA's shared allocations -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
    {P : Plans H} {e : H.E} {t : S.Thread} {ht : t.1.val%3 = 2}
    {i k : Nat} {d : Cell} {op : Op Empty .thread}

theorem Visit.overwrite (r : Visit P e t ht i k d op) (full : Complete P) (rd : H.X.Reads e) :
    ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.fp w = H.X.fp e ∧ w ≠ e ∧ H.X.Cause w e := by
  obtain ⟨s,lt,v,src⟩ := r.prior rd
  obtain ⟨w,u,j,hk,hb,ev,ph,nb⟩ :=
    Before.produced (full.before t (H.barIndex t i)) ht r.ev src lt r.not_tc
  have before := ph.trans_lt lt
  have diff : w ≠ e := by
    intro eq
    rw [eq,r.ev] at ev
    have same := (Event.own.inj ev).2.1
    exact before.ne (congrArg (fun p : S.Thread × Nat => H.barIndex p.1 p.2) same.symm)
  refine ⟨w,?_,not_init_own ev,?_,diff,?_⟩
  · rw [Exec.Writes,acc?,ev];rfl
  · rw [Cell.mapped ev,Cell.mapped r.ev]
  · exact H.bar_cause ev r.ev hk hb before nb (tb:=r.not_tc) (pb:=r.generic)
      (ad:=by simp [Exec.address,ev,r.ev,Ev.fp])

theorem Complete.visit (full : Complete P) {κ c b : Nat} {nm : String} (hκ : κ%3 = 2)
    (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e)
    (hit : H.X.In e (some κ,.byte nm (some (c,none)) b)) :
    ∃ (t : S.Thread) (ht : t.1.val%3 = 2), ∃ i k d op, Visit P e t ht i k d op := by
  obtain ⟨t,i,k,x,eq,he,hl⟩ := H.local_access ni mem hit
  have ht : t.1.val%3 = 2 := eq.symm ▸ hκ
  let Q := P.atThread t ht
  have loc : Chunk.LocalByte x := ⟨_,_,_,_,hl⟩
  obtain ⟨m,j,eq,h⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj eq).2
  obtain ⟨r,hr,hh⟩ := Option.bind_eq_some_iff.mp h
  have cut : i < Q.lane.cut := by rw [show Q.lane.cut = _ from full _ ht]; exact (List.getElem?_eq_some_iff.mp hr).1
  by_cases wr : H.X.Writes e
  · obtain ⟨nb,d,op,rfl,out⟩ := P.put ht cut he wr loc
    exact ⟨t,ht,i,k,d,op,he,nb,.inl out⟩
  have rd := mem.resolve_right wr
  have reads (o : Op Empty .thread) : (o.mapR (Empty.elim : Empty → H.E)).reads = o.reads := by
    cases o <;> rfl
  have op : x.op.reads := by simpa [Exec.Reads,acc?,he,reads] using rd
  have nw : ¬x.op.writes := by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using wr
  have nb := Visit.not_bar he loc
  rw [Q.lane.agree _ cut,Option.some.injEq] at hr
  subst r
  rcases (Q.walk.path.at_step (Nat.zero_le i) (cut.trans_le Q.lane.before)).2 with eq|rin
  · simp [eq] at hh
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨v,val,what⟩ := Q.read ht cut.le rin
    (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩) loc op nw
  have make (d : Cell) (same : x.fp = d.fp t)
      (need : Need (calls (t.1.val/3)) t Q.d.y (H.barIndex t i) d) :
      Visit P e t ht i k d x.op := by
    refine ⟨?_,nb,.inr ⟨⟨_,val⟩,need⟩⟩
    rw [he,←same]
  rcases what with f|⟨idx,lo,after⟩
  · obtain ⟨d,same,need⟩ := f.need ((H.thread_lt t).2.2 ht).2
    exact ⟨_,_,_,_,_,_,make d same need⟩
  exact ⟨_,_,_,_,_,_,make (.word 2048) idx (.index lo after)⟩

theorem Plans.shared_safe (P : Plans H) (full : Complete P)
    (κ : Nat) (hκ : κ%3 = 2) (c : Nat) (nm : String) (b : Nat) :
    ¬H.X.RaceAt (some κ,.byte nm (some (c,none)) b) ∧
      H.X.FedAt (some κ,.byte nm (some (c,none)) b) := by
  constructor
  · rintro ⟨a,z,wa,mem,na,nz,ha,hz,_,weak,az,za,diff⟩
    obtain ⟨t,ht,i,k,d,_,r⟩ := full.visit hκ na (.inr wa) ha
    obtain ⟨u,hu,j,m,f,_,q⟩ := full.visit hκ nz mem hz
    rw [In,Cell.mapped r.ev] at ha
    rw [In,Cell.mapped q.ev] at hz
    obtain ⟨hk,hc⟩ := Cell.block ha hz
    obtain rfl := Cell.unique r.valid q.valid ha hz
    rcases lt_trichotomy (H.barIndex t i) (H.barIndex u j) with h|h|h
    · exact az (r.earlier q hk hc h)
    · exact (r.simultaneous q hk hc h wa).elim weak diff
    · exact za (q.earlier r hk.symm hc.symm h)
  intro e a rd ne _ he wa ha
  by_cases ini : H.X.IsInit a
  · obtain ⟨_,_,_,_,_,_,r⟩ := full.visit hκ ne (.inl rd) he
    obtain ⟨w,hw,nw,fp,diff,cause⟩ := r.overwrite full rd
    have loc : H.X.In w (some κ,.byte nm (some (c,none)) b) := by rw [In,fp]; exact he
    exact .inr (.inr ⟨w,hw,loc,H.ok.wf.co_init a w ini hw ⟨_,ha,loc⟩
      (fun eq => nw (eq ▸ ini)),diff,cause⟩)
  obtain ⟨_,_,_,_,_,_,r⟩ := full.visit hκ ini (.inr wa) ha
  exact .inl (r.numeric full wa)

end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.Plans.shared_safe
