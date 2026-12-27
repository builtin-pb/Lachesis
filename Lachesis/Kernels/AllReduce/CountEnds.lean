import Kernels.AllReduce.CountValues
import Kernels.AllReduce.Ring.Final

/-! # The nine control words at the end

An exit of the last norm's thread zero suffices. The first eight words have one rewrite in that call. For the counter, choose a last reset in coherence. -/

namespace Lachesis.AllReduce.History.Counter
open Front Exec Finset Classical

variable {S : Launches} {C : Calls} {H : History S C} {r j i v : Nat}

private theorem index_lt {t : S.Thread} (H : History S C) (eq : t.1.val = norm j r) :
    j < C.rows.length := by
  have := t.1.isLt
  have := H.contract.calls.2
  unfold norm at eq
  omega

private theorem last_reset (B : H.Counter r) (hj : C.rows.length = j+1) (hz : ∃ z, B.reset j z) :
    Ends H.X (8+r) 32 4 0 := by
  let resets := H.graph.finite_noninitial.toFinset.filter (B.reset j)
  have mem {x} : x ∈ resets ↔ B.reset j x :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
      ⟨H.graph.finite_noninitial.mem_toFinset.mpr (B.reset_mem h).2.2.1,h⟩⟩
  obtain ⟨x,hx⟩ := hz
  obtain ⟨z,hz,last⟩ := B.good.newest H.ok (ω := ()) (A := resets)
    (fun _ h => ⟨(B.reset_mem (mem.mp h)).1,(B.place (.inr (.inr (mem.mp h)))).fp⟩) ⟨x,mem.mpr hx⟩
  replace hz := mem.mp hz
  obtain ⟨wr,_,ni,hv⟩ := B.reset_mem hz
  have ztag : B.tag j z := .inr (.inr hz)
  have fp := (B.place ztag).fp
  refine globalBytes.ends_store H.ok wr fp hv ?_
  intro l hl w hw wl
  by_cases ne : w = z
  · exact .inl ne
  have ov : H.X.Overlap w z := ⟨l,wl,by rwa [In,fp]⟩
  have bound {k} (tag : B.tag k w) : k ≤ j := by
    obtain ⟨t,_,eq⟩ := (B.place tag).thread
    have := index_lt H eq
    omega
  right
  rcases B.writes hl hw wl with init | ⟨k,b,a⟩ | ⟨k,h⟩
  · exact H.ok.wf.co_init _ _ init wr ov ne
  · have tag : B.tag k w := .inl ⟨b,a⟩
    apply H.ok.co_of_cause hw wr ov ne
    rcases Nat.lt_or_eq_of_le (bound tag) with lt|rfl
    · exact .inl (B.ordered tag ztag lt)
    · exact B.add_reset a hz
  · have tag : B.tag k w := .inr (.inr h)
    rcases Nat.lt_or_eq_of_le (bound tag) with lt|rfl
    · exact H.ok.co_of_cause hw wr ov ne (.inl (B.ordered tag ztag lt))
    · exact last w (mem.mpr h) ne

namespace Turns
variable {B : H.Counter r} (T : B.Turns) {w : H.E}

private theorem last_word (hj : C.rows.length = j+1) (hw : T.write j i w)
    (v : Nat) (he : (words C.after)[i]? = some v) :
    Ends H.X (8+r) (4*i) 4 v := by
  obtain ⟨wr,ni,fp,_⟩ := T.store hw
  have lim : v < 2^32 := by
    have last := List.getElem?_eq_getElem (show j < C.rows.length by omega)
    have := (H.contract.rows _ (List.mem_of_getElem? last)).2
    have := H.contract.room.2.2
    have h := List.mem_of_getElem? he
    rw [← C.prior_end H.contract.calls.1, hj, C.prior_words last] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have val := T.stored hw
  rw [← hj,C.prior_end H.contract.calls.1,List.getD_eq_getElem?_getD,he,
    Option.getD_some,Nat.mod_eq_of_lt lim] at val
  refine globalBytes.ends_store H.ok wr fp val ?_
  intro l hl y hy yl
  have ov : H.X.Overlap y w := ⟨l,yl,by rwa [In,fp]⟩
  rcases T.writes (T.stores hw).1 hl hy yl with init|⟨k,h⟩
  · exact .inr (H.ok.wf.co_init _ _ init wr ov (fun eq => ni (eq ▸ init)))
  obtain ⟨_,t,_,_,_,eq,_⟩ := T.stores h
  have := index_lt H eq
  rcases Nat.lt_or_eq_of_le (show k ≤ j by omega) with lt|rfl
  · exact .inr (T.co h hw lt)
  · exact .inl (T.once h hw)

include T in
theorem ends (complete : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (i v : Nat) (he : (words C.after)[i]? = some v) : Ends H.X (8+r) (4*i) 4 v := by
  have pos := List.length_pos_iff.mpr H.contract.calls.1
  let j := C.rows.length - 1
  have hj : C.rows.length = j+1 := by dsimp [j]; omega
  have rank := B.rank
  obtain ⟨t,eq,c,l⟩ := H.captain rank (i := j) (by rw [H.contract.calls.2]; unfold norm; omega)
  obtain ⟨_,_,_,exit⟩ := complete t
  by_cases hi : i < 8
  · obtain ⟨w,hw⟩ := T.done eq c l exit i hi
    exact T.last_word hj hw v he
  have len := (List.getElem?_eq_some_iff.mp he).1
  change i < 9 at len
  obtain rfl : i = 8 := by omega
  obtain rfl : 0 = v := Option.some.inj he
  exact last_reset B hj (B.done eq c l exit)

end Turns
end Lachesis.AllReduce.History.Counter

#print axioms Lachesis.AllReduce.History.Counter.Turns.ends
