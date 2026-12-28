import Kernels.SpeculativeTree.PhaseWrite
import Kernels.SpeculativeTree.FinePhaseWarpOrder
import Kernels.SpeculativeTree.FinePhaseOverlap
import Kernels.SpeculativeTree.ChunkFetch
import Kernels.SpeculativeTree.FineSlotLater
import Kernels.SpeculativeTree.PhaseProxy

/-! # Why a fetch cannot see a clobber, even beyond a lane's cut -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {P : Plans H} {t : S.Thread}
  {i j k v : Nat} {e w : H.E} {fp : List Location}
  {a : Val} {b d : Access Location Empty .thread} {r : Record}

private theorem own_write (he : H.X.ev w = .own t (t,j) k (.acc b))
    (wr : H.X.Writes w) (hit : Chunk.LocalByte b) :
    ∃ s, (H.runs t)[j]? = some s ∧ Sends s b := by
  obtain ⟨m,l,eq,own⟩ := H.own he
  obtain rfl : j = m := (Prod.mk.inj eq).2
  rw [ownAt] at own
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,ht,ha⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨s,hs,List.mem_flatten.mpr ⟨st,List.mem_of_getElem? ht,List.mem_of_getElem? ha⟩,
    by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using wr,hit⟩

theorem Before.later (ok : Before P t (H.barIndex t i)) (ht : t.1.val%3 = 2)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret a⟩))
    (expect : Fetch (calls (t.1.val/3)) t (P.atThread t ht).d.y (H.barIndex t i) fp v)
    (nb : ¬H.barAt t i) (nw : ∀ w, H.X.Writes w → ∀ k b, H.X.ev w ≠ .own t (t,i) k (.acc b))
    (cut : (P.atThread t ht).lane.cut = i)
    (plan : (i,r) ∈ ((P.atThread t ht).d.plan (calls (t.1.val/3)) t).events)
    (head : Ev.acc d ∈ r.own.flatten) (need : Needed d) :
    ∀ w l, H.X.Writes w → ¬H.X.IsInit w → l ∈ fp → H.X.In w l →
      (∃ u : S.Thread, ∃ j k a, u.1 = t.1 ∧ H.X.ev w = .own u (u,j) k (.acc a) ∧
        H.barIndex u j < H.barIndex t i) ∨ H.X.Cause e w := by
  intro w l wr ni hl hin
  have pos := expect.positive
  obtain ⟨_,cell,hfp,_⟩ := expect.plan ((H.thread_lt t).2.2 ht).2
  have addr : H.X.address e = some 0 := by rw [Exec.address,ev,hfp]; cases cell <;> rfl
  obtain ⟨nm,o,rfl⟩ := Cell.part (hfp ▸ hl : l ∈ cell.fp t)
  obtain ⟨u,j,k,b,hv,hw,hit⟩ := H.local_access ni (.inr wr) hin
  have hk : u.1 = t.1 := Fin.ext hv
  have hu : u.1.val%3 = 2 := hv ▸ ht
  rcases lt_or_ge (H.barIndex u j) (H.barIndex t i) with early|late
  · exact .inl ⟨u,j,k,b,hk,hw,early⟩
  right
  have loc : Chunk.LocalByte b := ⟨_,_,_,_,hit⟩
  obtain ⟨s,hs,send⟩ := own_write hw wr loc
  obtain ⟨z,hz,⟨pc,m,f,hb⟩,ord⟩ := H.barIndex_before u
    (show H.barIndex u j-1 < H.barIndex u j by omega)
  obtain ⟨st,hst,ha⟩ := List.mem_flatten.mp send.mem
  obtain ⟨_,cta,poss⟩ := H.phase_write hu hw hb hz (by omega) hs
    ⟨st,hst,b,ha,send.writes,hit⟩
  obtain ⟨addr',proxy',tc⟩ := H.shared_write hu hw wr loc
  rcases late.lt_or_eq with lt|eq
  · exact H.bar_cause ev hw hk.symm cta lt nb (by simp [tcgen05,ev]) tc
      (by simp [proxy,ev]) proxy' (addr.trans addr'.symm)
  obtain ⟨z',earlier⟩ := H.prior_offer hw hb hz
  have good := ok hu hk earlier (show H.barIndex u z < H.barIndex t i by omega)
    (.inl ⟨pc,m,f,hb⟩)
  rw [(P.atThread u hu).barrierPC hu good hb,hv,←cta,ord,←eq] at poss
  obtain ⟨tid,ph,c,hc⟩ := expect.overlap ((H.thread_lt t).2.2 ht).2 hl poss
  have same : u = t := AllReduce.thread_ext hv cta.symm tid
  subst u
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact H.ok.base_cause (CausalPo.ordinary (H.po ev hw (.inl lt)) (by simp [tcgen05,ev]) tc).base
      (by simp [proxy,ev]) proxy' (addr.trans addr'.symm)
  · exact (nw w wr k b hw).elim
  let Q := P.atThread t ht
  have le : j < Q.lane.cut := lt.trans_eq cut.symm
  rcases (Q.walk.path.at_step (Nat.zero_le j) (le.trans_le Q.lane.before)).2 with empty|mem
  · rw [Q.lane.agree _ le,empty] at hs
    cases hs
    cases send.mem
  rw [Option.some.inj ((Q.lane.agree _ le).symm.trans hs)] at mem
  exact (lt.not_ge (Q.loadBeforeWrite ht (P.head ht) hc cut.symm.le ph plan head need
    le.le (eq.symm.trans ph) mem send).le).elim

end Lachesis.SpeculativeTree.Fine
