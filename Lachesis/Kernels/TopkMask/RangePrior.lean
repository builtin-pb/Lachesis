import Kernels.TopkMask.RangeRead
import Kernels.TopkMask.Cells

/-! # What an earlier call leaves in a state byte

A source from an earlier call has to be its coherence-last writer
of this byte. A later writer in that call would precede the read
by the launch order. The same order excludes a source in a future
call and puts every current store after an earlier source. -/

namespace Lachesis.TopkMask.History
open Front Exec

variable {S : Launches} (H : History S) {t : S.Thread} {E w : H.E}
    {l : Option Nat × Loc}

/-- Two data accesses are ordered whenever their launch numbers differ. -/
theorem between_data {u : S.Thread} (ha : H.X.thOf w = some u) (ht : H.X.thOf E = some t)
    (hm : H.X.IsMemOp E) (hl : H.X.In E l) (hs : H.X.space l ≠ .res)
    (lt : u.1.val < t.1.val) : H.X.Cause w E := by
  have hi : ¬H.X.IsInit E := by
    rintro ⟨_,_,h⟩
    simp [thOf,h] at ht
  obtain ⟨v,_,_,⟨ls,op⟩,he,_,sc⟩ := H.scalar hi hm hl hs
  obtain rfl : v = t := by simpa [thOf,he] using ht
  change Scalar op at sc
  refine H.between ha he lt ?_ ?_ <;> cases sc <;> simp [tcgen05,proxy,he]

theorem ordered_store {j : Nat} (store : Store H.X j w l)
    (ht : H.X.thOf E = some t) (hm : H.X.IsMemOp E)
    (hl : H.X.In E l) (hs : H.X.space l ≠ .res) (lt : j < t.1.val) :
    w ≠ E ∧ H.X.Cause w E := by
  obtain ⟨_,_,u,hu,hj⟩ := store
  rw [H.launch] at hj
  refine ⟨?_,H.between_data hu ht hm hl hs (by omega)⟩
  rintro rfl
  obtain rfl := Option.some.inj (hu.symm.trans ht)
  omega

theorem state_source (ready : ∀ j < t.1.val, Ready H.X j)
    (ht : H.X.thOf E = some t) (loc : ∃ b < 2^20, l = (none,.heap 0 b))
    (hrf : H.X.rf w l E) (outside : ¬Store H.X t.1.val w l) :
    (H.X.IsInit w ∨ ∀ a, Store H.X t.1.val a l → H.X.co w a) ∧
    ∀ i, (H.X.fp w)[i]? = some l → (H.X.wv w).part 8 i = some 0 := by
  obtain ⟨hw,hr,hl,inE⟩ := H.ok.wf.rf_wf _ _ _ hrf
  obtain ⟨b,hb,rfl⟩ := loc
  by_cases hi : H.X.IsInit w
  · refine ⟨.inl hi,?_⟩
    obtain ⟨a,v,init⟩ := hi
    simp only [In,fp,init,List.mem_singleton] at hl
    subst a
    have hv := (H.graph.initial_value init).trans (H.contract.init_state hb)
    intro i _
    rw [wv,init,hv]
    simp [Val.part,bits]
  have hs : H.X.space (none,.heap 0 b) ≠ .res := by rw [H.heap_global]; decide
  obtain ⟨u,_,_,_,hu⟩ := H.mem hi (.inr hw)
  have th : H.X.thOf w = some u := by simp [thOf,hu]
  have store : Store H.X u.1.val w (none,.heap 0 b) := ⟨hw,hl,u,th,H.launch u⟩
  have lt : u.1.val < t.1.val := by
    rcases lt_trichotomy u.1.val t.1.val with lt|eq|gt
    · exact lt
    · exact (outside (eq ▸ store)).elim
    · exact (H.ok.not_cause_rf hrf (H.between_data ht th (.inr hw) hl hs gt)).elim
  refine ⟨.inr ?_,?_⟩
  · rintro a ⟨ha,la,v,hv,hj⟩
    rw [H.launch] at hj
    obtain ⟨ne,before⟩ := H.ordered_store store hv (.inr ha) la hs (by omega)
    exact H.ok.co_of_cause hw ha ⟨_,hl,la⟩ ne before
  rcases ready u.1.val lt b hb with untouched | ⟨z,hz,last,zero⟩
  · exact (untouched ⟨w,store⟩).elim
  rcases last w store with rfl|co
  · exact zero
  obtain ⟨ne,before⟩ := H.ordered_store hz ht (.inl hr) inE hs lt
  have diff : z ≠ w := by rintro rfl; exact H.ok.wf.co_irrefl _ co
  exact (H.ok.no_read_overwritten hrf hz.1 hz.2.1 diff ne before co).elim

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.between_data
#print axioms Lachesis.TopkMask.History.state_source
