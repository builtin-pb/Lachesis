import Kernels.SpeculativeTree.FineSlotHistory
import Kernels.SpeculativeTree.FineSlotLater
import Kernels.SpeculativeTree.PhaseWrite

/-! # Replies from the atomic minimum, including at a tentative cut

Once barrier 594 has been passed, no instruction before exit can
write another proposal. In the skipped case the corresponding site
is 661. The confinement uses only the known label, even for writes
from threads whose later replies have yet to be validated. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open FinalShared (bytes dynName)
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t u : S.Thread}
  {H : History S programs n calls} {P : Plans H} {p i j phase : Nat}
  {e : H.E} {k : Nat} {a : Access Location Empty .thread}

private theorem slot_low {pc u o : Nat} (ho : o < 4)
    (h : History.Possible pc u dynName (2048+o)) : pc < 594 := by
  unfold History.Possible at h
  omega

private theorem Before.wrote_index (b : Before P t phase) (hu : u.1.val%3 = 2) (hk : u.1 = t.1)
    (he : H.X.ev e = .own u (u,j) k (.acc a)) (wr : H.X.Writes e)
    {o : Nat} (ho : o < 4)
    (hit : (some t.1.val,.byte dynName (some (t.2.1.val,none)) (2048+o)) ∈ a.fp)
    (hp : p < phase)
    (limit : 594 ≤ barrierSite (calls (t.1.val/3)) t.2.1.val p) :
    j < (P.atThread u hu).lane.cut := by
  have hw : a.op.writes := by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using wr
  apply b hu hk he _ (.inr ⟨_,rfl,hw,_,_,_,_,hit⟩)
  by_contra! late
  obtain ⟨l,pc,m,v,r,lt,ord,lo⟩ := b.previous hu hk he hp (hp.trans_le late)
  obtain ⟨j',q,eq,name⟩ := H.own he
  obtain rfl : j = j' := (Prod.mk.inj eq).2
  obtain ⟨rec_,hr,h⟩ := Option.bind_eq_some_iff.mp name
  obtain ⟨s,hs,ha⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hb,tag⟩ := H.phase_write hu he r lt ord hr
    ⟨s,List.mem_of_getElem? hs,a,List.mem_of_getElem? ha,hw,hit⟩
  rw [hb,← congrArg Fin.val hk] at limit
  exact (slot_low ho tag).not_ge (limit.trans lo)

theorem Before.index_ready (b : Before P t phase)
    (hi : 2 < phase)
    (hc : ∀ c, crossing (calls (t.1.val/3)) t.2.1.val = some c → 8 < phase) :
    OnIndex P t := by
  constructor
  · intro u hu hk hb e i k y he bar h
    apply b hu hk he _ (.inl bar)
    rcases h with h|⟨h,c,hc'⟩
    · omega
    exact h.trans_lt (hc c hc')
  intro u hu hk e j k a he hw l hl hm
  obtain ⟨o,ho,rfl⟩ := AllReduce.sharedBytes.mem.mp hl
  cases h : crossing (calls (t.1.val/3)) t.2.1.val with
  | none =>
    exact b.wrote_index hu hk he hw ho hm hi (by simp [barrierSite,h])
  | some c =>
    exact b.wrote_index hu hk he hw ho hm (hc c h) (by simp [barrierSite,h])

theorem Before.index_reply {y : Val} (b : Before P t (H.barIndex t i)) (ht : t.1.val%3 = 2)
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨bytes t dynName 2048,.read .weak .ret y⟩))
    (hi : 2 < H.barIndex t i)
    (hc : ∀ c, crossing (calls (t.1.val/3)) t.2.1.val = some c → 8 < H.barIndex t i) :
    y = .num (index (calls (t.1.val/3)) t.2.1.val) :=
  ((b.index_ready hi hc).phases ht).value ht he (by omega) hc (H.inputs t.1).chunks.2.2.2

end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.Before.index_reply
