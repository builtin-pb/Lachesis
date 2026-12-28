import Kernels.SpeculativeTree.ChunkSlotScan
import Kernels.SpeculativeTree.ChunkSlotCoarse

/-! # All shared stores in the final plan have their advertised phase -/
namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches} {x : Batch} {t : S.Thread} {i j c m y : Nat} {r : Record}
  {a : Access Location Empty .thread} {b : Candidate} {s : Told} {p : Plan} {f : Proposals}

namespace Sends

private theorem last (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (fallbackPlan (proposed p x t c f) x t c b s).events) (h : Sends r a)
    (base : (i,r) ∈ (proposed p x t c f).events → Stamped x t y (proposed p x t c f) i a) :
    Stamped x t y (fallbackPlan (proposed p x t c f) x t c b s) i a := by
  by_cases miss : index x t.2.1.val = x.vocab
  · rw [fallbackPlan,ite_eq_left miss] at hr
    simp only [Plan.mem_add] at hr
    rcases hr with (hr|⟨k,hr,rfl⟩)|⟨k,hr,rfl⟩
    · rw [fallbackPlan,ite_eq_left miss]
      exact (base hr).earlier.earlier
    · rcases List.mem_append.mp hr with hr|hr
      · rcases List.mem_append.mp hr with hr|hr
        · simp only [indexRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
          rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact h.read.elim
          exact h.ballot.elim
        obtain ⟨rfl,hw⟩ := publish hr h
        exact .plain (Window.candidate hc miss) (.latest hc miss (show t.2.2.val/32 < 32 by omega)) hw
      cases List.mem_singleton.mp hr
      exact h.barrier.elim
    rcases List.mem_append.mp hr with hr|hr
    · split at hr
      next ht =>
        rcases List.mem_append.mp hr with hr|hr
        · exact (gather hr h).elim
        cases List.mem_singleton.mp hr
        exact .plain (Window.maximum hc miss ht) (.maximum hc miss) h.one
      cases hr
    cases List.mem_singleton.mp hr
    exact h.barrier.elim
  rw [fallbackPlan,ite_eq_right miss] at hr ⊢
  rcases Plan.mem_add.mp hr with hr|⟨_,hr,_⟩
  · exact (base hr).earlier
  simp only [hitEvents,indexRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
  rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact h.read.elim
  exact h.barrier.elim

open private heap from Kernels.SpeculativeTree.ChunkStorage in
private theorem exit_not (hr : (i,r) ∈ exitEvents x t j m s) (h : Sends r a) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · simp only [indexRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact barrier h
      exact read h
    split at hr
    · cases List.mem_singleton.mp hr
      exact read h
    cases hr
  rcases List.mem_append.mp hr with hr|hr
  · split at hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact arguments hr h
      cases List.mem_singleton.mp hr
      obtain ⟨st,hs,a,ha,hit⟩ := h.touch
      cases List.mem_singleton.mp hs
      cases List.mem_singleton.mp ha
      exact heap hit
    cases hr
  cases List.mem_singleton.mp hr
  have := h.mem; simp at this

set_option maxHeartbeats 550000 in
theorem stamped {d : Trace} (fit : d.Fits x t) (hv : x.vocab ≤ 2097152) (hu : t.2.2.val < 1024)
    (hy : t.2.2.val = 0 → d.coarse.y = d.y)
    (hr : (i,r) ∈ (d.plan x t).events) (h : Sends r a) :
    Stamped x t d.y (d.plan x t) i a := by
  rcases Plan.mem_add.mp hr with part|⟨_,tail,_⟩
  · apply Stamped.earlier
    simp only [Trace.beforeExit] at part ⊢
    cases hc : crossing x t.2.1.val with
    | none =>
      rw [hc] at part
      rcases Plan.mem_add.mp part with hr|⟨_,ear,_⟩
      · exact (coarse fit.coarse hv hy hr h).earlier
      cases List.mem_singleton.mp ear
      exact h.read.elim
    | some c =>
      rw [hc] at part
      apply last hc hu part h
      intro q
      apply propose hc hu q h
      intro q
      apply compare hc hu q h
      intro q
      apply scan hc hu q h
      intro q
      exact reduce hc hu q h (fun r => coarse fit.coarse hv hy r h)
  exact (exit_not tail h).elim

end Sends

variable {n : Nat} {calls : Nat → Batch} {H : History S programs n calls} {k : Nat}

theorem Plans.uniform (P : Plans H) {u : S.Thread} (ht : t.1.val%3 = 2) (hu : u.1.val%3 = 2)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) :
    (P.atThread t ht).d.y = (P.atThread u hu).d.y := by
  rw [P.same _ ht,P.same _ hu]
  have eq : leader t = leader u :=
    AllReduce.thread_ext (congrArg Fin.val hk) hc (by rfl)
  have congr (v w : S.Thread) (h : v = w) (hv : v.1.val%3 = 2) (hw : w.1.val%3 = 2) :
      (P.atThread v hv).d.coarse.y = (P.atThread w hw).d.coarse.y := by cases h; rfl
  exact congr _ _ eq _ _

theorem Plans.head (P : Plans H) (ht : t.1.val%3 = 2) (he : t.2.2.val = 0) :
    (P.atThread t ht).d.coarse.y = (P.atThread t ht).d.y := by
  rw [P.same _ ht]
  have eq : t = leader t := AllReduce.thread_ext rfl rfl he
  exact congrArg (fun x : {t : S.Thread // t.1.val%3 = 2} =>
    (P.atThread x.val x.property).d.coarse.y)
      (show (⟨t,ht⟩ : {t : S.Thread // t.1.val%3 = 2}) = ⟨leader t,ht⟩ from Subtype.ext eq)

theorem Plans.put (P : Plans H) (ht : t.1.val%3 = 2) {w : H.E}
    (cut : i < (P.atThread t ht).lane.cut)
    (he : H.X.ev w = .own t (t,i) k (.acc a)) (wr : H.X.Writes w) (loc : Chunk.LocalByte a) :
    ¬H.barAt t i ∧ ∃ d op, a = ⟨Cell.fp t d,op⟩ ∧
      Out (calls (t.1.val/3)) t (P.atThread t ht).d.y (H.barIndex t i) d op := by
  let Q := P.atThread t ht
  obtain ⟨m,j,eq,h⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj eq).2
  rw [ownAt,Q.lane.agree _ cut] at h
  rcases (Q.walk.path.at_step (Nat.zero_le i) (cut.trans_le Q.lane.before)).2 with eq|mem
  · simp [eq] at h
  simp only [Option.bind_some] at h
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp h
  have send : Sends (Q.lane.recd i) a :=
    ⟨List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩,
     by simpa [Exec.Writes,Exec.acc?,he,Warp.writes_mapR] using wr,loc⟩
  obtain ⟨s,d,op,w,eq,hout⟩ := send.stamped Q.fit (H.inputs t.1).chunks.2.2.2
    ((H.thread_lt t).2.2 ht).2 (P.head ht) mem
  obtain ⟨rfl,nb⟩ := Q.window cut w
  exact ⟨nb,d,op,eq,hout⟩

end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.Plans.put
