import Kernels.SpeculativeTree.FinePhasePrior
import Kernels.SpeculativeTree.FineSlotAccess

/-! # Reading one CTA's minimum from the part of its plan already issued -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open FinalShared (dynName bytes)
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}

/-- Agreement only where the minimum argument uses the execution. -/
structure OnIndex (p : Plans H) (t : S.Thread) : Prop where
  earlier : ∀ u : S.Thread, ∀ (hu : u.1.val%3 = 2), u.1 = t.1 → u.2.1.val = t.2.1.val →
    ∀ e i k y, H.X.ev e = .own u (u,i) k y → H.barAt u i →
      (H.barIndex u i = 1 ∨ H.barIndex u i = 8 ∧
        ∃ c, crossing (calls (t.1.val/3)) t.2.1.val = some c) →
      i < (p.atThread u hu).lane.cut
  writes : ∀ u : S.Thread, ∀ (hu : u.1.val%3 = 2), u.1 = t.1 →
    ∀ e i k a, H.X.ev e = .own u (u,i) k (.acc a) → H.X.Writes e →
      ∀ l, l ∈ bytes t dynName 2048 → l ∈ a.fp → i < (p.atThread u hu).lane.cut

def Plans.within (p : Plans H) (ht : t.1.val%3 = 2) (u : S.Thread) :=
  if h : u.1.val%3 = 2 then (p.atThread u h).d else (p.atThread t ht).d

variable {p : Plans H}

theorem OnIndex.phases (ok : OnIndex p t) (ht : t.1.val%3 = 2) :
    H.MinPhases t (calls (t.1.val/3)) (p.within ht) := by
  constructor
  · intro u hk hb e i k y he bar lt
    have hu : u.1.val%3 = 2 := by rw [hk,ht]
    rw [Plans.within,dite_eq_left hu,← hk]
    exact (p.atThread u hu).prior hu (ok.earlier u hu hk hb e i k y he bar lt) bar
  intro w l wr ni hl hit
  obtain ⟨o,ho,rfl⟩ := AllReduce.sharedBytes.mem.mp hl
  obtain ⟨u,i,k,a,eq,he,hm⟩ := H.local_access ni (.inr wr) hit
  have hk := Fin.ext eq
  have hu : u.1.val%3 = 2 := by rw [eq,ht]
  have cut := ok.writes u hu hk w i k a he wr _ (AllReduce.sharedBytes.mem.mpr ⟨o,ho,rfl⟩) hm
  let Q := p.atThread u hu
  obtain ⟨r,j,mem,at_,write⟩ := Q.index_write he cut wr ho hm
  have hx := H.inputs u.1
  rcases write.cases Q.fit ((H.thread_lt u).2.2 hu).2 mem with
    ⟨zero,rfl,rfl⟩|⟨c,l,z,v,hc,hi,lt,lo,up,rfl⟩
  · obtain ⟨hb,rfl,rfl⟩ := reset_component (by have := hx.chunks.2.2.2;omega) at_ ho hm
    refine ⟨u,hk,hb,.inl ⟨zero,?_⟩⟩
    rw [Plans.within,dite_eq_left hu,← hk]
    exact he
  obtain ⟨hb,rfl,rfl⟩ := min_component at_ hm
  have ph := Q.onProposal hu cut hc hi lt
  have chunk := (CoarseStage.crossing_lt hc).trans_le hx.chunks.2.1
  refine ⟨u,hk,hb,.inr ⟨i,z,v,c,?_,ph,?_,by omega,he⟩⟩
  · rw [← eq,← hb]
    exact hc
  · rw [← eq,← hb]
    exact lo

end Lachesis.SpeculativeTree.Fine
