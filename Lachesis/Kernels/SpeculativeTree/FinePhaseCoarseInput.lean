import Kernels.SpeculativeTree.FinePhaseCopyInput

/-! # Indexing each input of the two coarse phases -/

namespace Lachesis.SpeculativeTree
open Front
namespace CoarseStage
open Fine (Needed Input)
variable {S : Launches} {t : S.Thread} {x : Batch} {d : Trace}
  {i j c y : Nat} {a : Access Location Empty .thread} {r : Record}

theorem scanLocation (fit : d.Fits x t) (ht : t.2.2.val = 0) (hr : (i,r) ∈ d.scan) :
    ∃ s < 3, ∃ c < x.chunks, r = fetched x t s c := by
  have hm : r ∈ d.scan.map Prod.snd := List.mem_map_of_mem hr
  rw [fit.visited ht,List.mem_append] at hm
  rcases hm with left|right
  · obtain ⟨j,hj,alt⟩ := List.mem_flatMap.mp left
    have lt := (List.mem_range.mp hj).trans_le (limit_le x t.2.1.val)
    rcases List.mem_cons.mp alt with e|e
    · exact ⟨1,by decide,j,lt,e⟩
    · exact ⟨2,by decide,j,lt,List.mem_singleton.mp e⟩
  obtain ⟨c,sel,rfl⟩ := List.mem_map.mp right
  exact ⟨1,by decide,c,crossing_lt (Option.mem_toList.mp sel),rfl⟩

theorem postNotRead (hr : (i,r) ∈ posted x t y j)
    (ha : Ev.acc a ∈ r.own.flatten) (h : Needed a) : False := by
  simp only [posted,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
  rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact h.vec ha
  all_goals exact h.write ha

end CoarseStage

namespace Fine.Follow
open CoarseStage
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {i : Nat} (Q : Follow H t)

theorem copyPhase (hi : i ≤ Q.lane.cut)
    (lo : CoarseStage.first (calls (t.1.val/3)) t < i) (up : i < Q.d.coarse.second) :
    H.barIndex t i = 1 := by
  have low := Q.afterSlot hi lo (Slot.fromCoarse (copySlot Q.fit.coarse))
  have high := Q.bySlot hi up.le (Slot.fromCoarse (publishSlot _))
  simp [countBars] at low high
  omega

theorem coarseInput (ht : t.1.val%3 = 2) :
    let x := calls (t.1.val/3)
    Indexed x t Q.d.y Q.lane.cut (H.barIndex t) (coarsePlan Q.d.coarse x t) := by
  intro x i r hr hi a ha need
  let d := Q.d.coarse
  let m := H.barIndex t i
  have fit := Q.fit.coarse
  have ok := coarseOK H ht
  change (i,r) ∈ d.events x t at hr
  change Input x t Q.d.y m (CoarseStage.allow (S:=S) x t) r a (i < d.second+1)
  have first := fit.order
  change CoarseStage.first x t < d.second at first
  simp only [CoarseStage.Trace.events,List.mem_append,List.mem_singleton,Prod.mk.injEq] at hr
  rcases hr with ((h|⟨_,rfl⟩)|leader)|⟨_,rfl⟩
  · obtain ⟨hlt,info⟩ := setupInput (y:=Q.d.y) (m:=m) H ht h ha need
    exact ⟨(hlt.trans first).trans (Nat.lt_succ_self _),info⟩
  · exact (need.barrier ha).elim
  · split at leader
    next lead =>
      have ⟨l,h⟩ := fit.coin lead
      change d.coinAt+5 < d.second-4 at h
      simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at leader
      rcases leader with (((tot|arg)|⟨rfl,rfl⟩)|scan)|post
      · obtain ⟨lo,hi'⟩ := fit.before lead i r tot
        have hs : i < d.second := hi'.trans (by dsimp only [d] at h ⊢; omega)
        have hm : r ∈ d.total.map Prod.snd := List.mem_map_of_mem tot
        rw [fit.gathered lead] at hm
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
        rw [show m = 1 from Q.copyPhase hi lo hs]
        have hc := List.mem_range.mp hc
        exact Input.single ha (by omega) ((ok.copied lead 0 (by decide) c hc _).mpr rfl)
          (.shared (.copy lead (by decide) hc))
      · exact Input.args arg ha H ht (by decide) (by intros; omega) ok.params
      · exact Input.single ha (by omega) ((ok.coin lead _).mpr rfl) .coin
      · obtain ⟨lo,hi'⟩ := fit.after lead i r scan
        have hs : i < d.second := hi'.trans (by dsimp only [d] at h ⊢; omega)
        obtain ⟨s,hss,c,hc,rfl⟩ := scanLocation fit lead scan
        rw [show m = 1 from Q.copyPhase hi (l.trans ((Nat.lt_add_of_pos_right (by decide)).trans lo)) hs]
        exact Input.single ha (by omega) ((ok.copied lead s hss c hc _).mpr rfl)
          (.shared (.copy lead hss hc))
      · exact (postNotRead post ha need).elim
    cases leader
  exact (need.barrier ha).elim

end Fine.Follow
end Lachesis.SpeculativeTree
