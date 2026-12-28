import Kernels.DeepSeekRouter.Contributors
import Kernels.DeepSeekRouter.Counter
import Kernels.DeepSeekRouter.Capacity

/-! # An increment belongs to exactly one route slot

This correspondence is needed only after all eight blocks have
published. Before then, atomicity suffices for safety. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec Classical

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {r p : Nat} {a b : H.E} (D : Watch H)

noncomputable def adds (r p : Nat) : Finset H.E :=
  (H.graph.finite_own (Q:=D.Added r p) (by
    rintro e ⟨_,_,_,_,_,_,ev⟩
    exact ⟨_,_,_,_,ev⟩)).toFinset

@[simp] theorem mem_adds : a ∈ D.adds r p ↔ D.Added r p a := by simp [adds]

theorem counter (z : Cleared H r p a) :
    Counter H.X (Region.hist.word r p) (D.adds r p) a := by
  refine ⟨Region.length _ _ _,fun l hl => by rw [Region.space H hl]; rfl,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨t,_,_,_,hz⟩ := z
    exact ⟨by simp [Writes,acc?,hz,Op.writes],by simp [IsInit,hz],Region.fp hz,
      by rw [wv,acc?,hz]; rfl⟩
  · intro w l ww ni hl hit
    exact (D.writers ww ni hl hit).imp (D.reset_same · z) D.mem_adds.mpr
  · intro b hb
    obtain ⟨_,_,_,_,_,_,ev⟩ := D.mem_adds.mp hb
    exact ⟨by rw [Reads,acc?,ev]; rfl,by rw [Writes,acc?,ev]; rfl,
      Region.fp ev,by simp [IsInit,ev]⟩
  · intro b hb
    have h := D.mem_adds.mp hb
    refine ⟨?_,D.reset_first z h⟩
    rintro rfl
    obtain ⟨_,_,_,_,hz⟩ := z
    obtain ⟨_,_,_,_,_,_,ev⟩ := h
    cases (Prod.mk.inj (Event.own.inj (hz.symm.trans ev)).2.1).2
  · exact fun _ ha _ hb => D.atomic (D.mem_adds.mp ha) (D.mem_adds.mp hb)
  · intro b hb
    obtain ⟨_,_,_,_,_,_,ev⟩ := D.mem_adds.mp hb
    exact add_eval ev

def index (H : History g S A B) (a : H.E) := ((H.X.thOf a).map slot).getD 0

theorem addition (ht : t.1.val = 1) (live : slot t < 8*rows A.ℓ)
    (valid : (D.view t ht).d.high.bits < 256) (lt : 78 < (D.path t).cut) :
    (H.runs t)[78]? = some (increment (rank t) (D.view t ht).d.high.bits (D.view t ht).d.prior) := by
  let V := D.view t ht
  have hit : (78,increment (rank t) V.d.high.bits V.d.prior) ∈ V.d.actions t A.ℓ := by
    simp [Contribution.actions,Contribution.adds,live,V,valid]
  exact ((D.path t).agree _ lt).trans (congrArg some
    (V.path.path.record (V.toPublisher.head_mem hit)).2.2)

theorem add_at (pub : D.Published) (ht : t.1.val = 1) (live : slot t < 8*rows A.ℓ)
    (valid : (D.view t ht).d.high.bits < 256) :
    ∃ a, a ∈ D.adds (rank t) (D.view t ht).d.high.bits ∧ index H a = slot t := by
  let V := D.view t ht
  have lt : 78 < (D.view t ht).d.arrived t A.ℓ := by
    rw [Contribution.arrived,ite_eq_left live,Contribution.afterAtom,ite_eq_left valid]; decide
  have record := D.addition ht live valid (lt.trans (pub t ht).lt)
  obtain ⟨a,ev⟩ := (pub t ht).earlier lt (k:=0) (j:=0)
    (x:=.acc ⟨Region.hist.word (rank t) V.d.high.bits,addOne V.d.prior⟩)
    (by rw [ownAt,record]; rfl)
  exact ⟨a,D.mem_adds.mpr ⟨t,ht,live,valid,rfl,rfl,ev⟩,by simp [index,thOf,ev]⟩

theorem distinct (ha : a ∈ D.adds r p) (hb : b ∈ D.adds r p)
    (same : index H a = index H b) : a = b := by
  obtain ⟨t,ht,live,valid,_,_,ev⟩ := D.mem_adds.mp ha
  obtain ⟨u,hu,_,_,_,_,ew⟩ := D.mem_adds.mp hb
  have eq : slot t = slot u := by simpa [index,thOf,ev,ew] using same
  have := H.contract.tokens
  obtain rfl : u = t := (H.cluster_slot (show slot t < 2048 by omega)).unique ⟨hu,eq.symm⟩ ⟨ht,rfl⟩
  exact H.same_event ev ew ⟨_,D.addition ht live valid (D.before ht ev rfl),rfl⟩

end Lachesis.Router.Cluster.Watch
