import Kernels.FA4Backward.Accounting
import Proofs.Kit.Facts
import Kernels.FA4Backward.Bulk

/-! # A reduction word in an admitted execution

Order only the contributors of one word. The clearing operation is separate
because it can cover a wider footprint. For an empty causal prefix the clear
is itself the final store. -/

namespace Lachesis.Backward
open Front Exec
open Lachesis.Float (f32)

theorem Accounted.results {texts : List String} (h : Accounted texts) : Results texts := by
  intro ds dec S ctr adm runs issued complete E X ex ha c a m q k v ls inv y valid
  obtain ⟨_, done⟩ := h ds dec S ctr adm runs issued E X ex ha c a m q k v ls inv
  obtain ⟨T, _, all⟩ := done complete
  obtain ⟨_, w, r, z, _, coll, _, conv, fin, stable, acc⟩ := all y valid
  refine ⟨z, fin, fun mod => ?_⟩
  obtain ⟨_, _, π, _, perm, rfl, _⟩ := coll
  obtain ⟨rng, _, good⟩ := acc mod
  exact ⟨((stable rng π perm).2.2 z conv).1, good π perm z conv⟩

namespace Collect
variable {I : Ids} {E : Type} {G : Exec I E} {ls : List I.Loc}

theorem reduce_lt (w : Nat → Nat) (π : List Nat) : reduce w π < 2 ^ 32 := by
  induction π using List.reverseRecOn with
  | nil => exact Nat.two_pow_pos _
  | append_singleton _ p _ => simp only [reduce, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact Bulk.add_lt (o := add) rfl _ _

theorem order (h : G.Admitted) {ev : Nat → E} {ps : List Nat}
    (nd : (ps.map ev).Nodup) (hw : ∀ p ∈ ps, G.Writes (ev p))
    (ov : ∀ p ∈ ps, ∀ q ∈ ps, G.Overlap (ev p) (ev q)) :
    ∃ π : List Nat, π.Perm ps ∧ (π.map ev).Nodup ∧ (π.map ev).Pairwise G.co := by
  classical
  let f (p : {v // v ∈ ps}) := ev p.val
  let rel (p q : {v // v ∈ ps}) := decide (f p = f q ∨ G.co (f p) (f q))
  have total (p q) : (rel p q || rel q p) = true := by
    simp only [rel, Bool.or_eq_true, decide_eq_true_eq]
    by_cases he : f p = f q
    · exact .inl (.inl he)
    exact (h.wf.co_total _ _ (hw p.val p.property) (hw q.val q.property)
      (ov p.val p.property q.val q.property) he).imp Or.inr Or.inr
  have trans (p q r) : rel p q → rel q r → rel p r := by
    simp only [rel, decide_eq_true_eq]
    rintro (e|a) b
    · rwa [e]
    rcases b with e|b
    · rw [← e]; exact .inr a
    exact .inr (h.wf.co_trans _ _ _ a b (ov p.val p.property r.val r.property))
  let xs := ps.attach.mergeSort rel
  have perm : (xs.map Subtype.val).Perm ps := by
    simpa using (List.mergeSort_perm ps.attach rel).map Subtype.val
  have nd' := (perm.map ev).nodup_iff.mpr nd
  refine ⟨_, perm, nd', ?_⟩
  have pair : ((xs.map Subtype.val).map ev).Pairwise (fun x y => x = y ∨ G.co x y) := by
    rw [List.map_map, List.pairwise_map]
    have sorted := List.pairwise_mergeSort trans total ps.attach
    simp only [rel,decide_eq_true_eq] at sorted
    exact sorted
  exact (pair.and nd').imp (fun t => t.1.resolve_left t.2)

/-- One source per byte is enough for a zero, regardless of alignment.
For a nonzero word the entire source has the given footprint. -/
theorem returns_word (bits8 : ∀ l ∈ ls, (G.space l).bits = 8) (nd : ls.Nodup)
    {z : Nat} (hz : z < 2 ^ (8 * ls.length)) {src : E → I.Loc → Prop}
    (total : ∀ l ∈ ls, ∃ e, src e l)
    (val : ∀ e l, src e l → G.In e l ∧ G.wv e = .num z ∧ (z = 0 ∨ G.fp e = ls)) (v : Val) :
    G.Returns src ls v ↔ v = .num z := by
  constructor
  · rintro (⟨obj,e,l,s,rfl⟩ | ⟨⟨n,rfl,lt⟩,sl⟩)
    · rw [(val e l s).2.1] at obj; cases obj
    rw [width_sum bits8] at lt
    congr 1
    refine num_eq_of_parts (k := 8) lt hz fun i hi => ?_
    obtain ⟨e, he⟩ := total _ (List.getElem_mem hi)
    obtain ⟨hin, hv, hm⟩ := val e _ he
    have h8 := bits8 _ (List.getElem_mem hi)
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hin
    have h := (sl e _ he).2 i j (bits z (8*j) 8) (List.getElem?_eq_getElem hi) hj
      (by rw [hv, h8, Val.part])
    rw [h8, Val.part, Option.some.injEq] at h
    rw [h]
    rcases hm with rfl|hp
    · simp [bits]
    rw [hp] at hj
    obtain ⟨hj',eq⟩ := List.getElem?_eq_some_iff.mp hj
    rw [(List.Nodup.getElem_inj_iff nd).mp eq]
  · rintro rfl
    refine .inr ⟨⟨z, rfl, by rwa [width_sum bits8]⟩, fun e l h => ?_⟩
    obtain ⟨_,hv,hm⟩ := val e l h
    rw [hv]
    refine ⟨rfl, fun i j x hi hj hx => ?_⟩
    rcases hm with rfl|hp
    · simpa [Val.part,bits] using hx
    rw [hp] at hj
    obtain ⟨_,ei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨_,ej⟩ := List.getElem?_eq_some_iff.mp hj
    rw [(List.Nodup.getElem_inj_iff nd).mp (ei.trans ej.symm)]
    exact hx

/-- The last writer can differ from one byte to the next when the word is
zero. No fictitious read is needed at stream completion. -/
theorem ends (h : G.Admitted) (bits8 : ∀ l ∈ ls, (G.space l).bits = 8) (nd : ls.Nodup)
    {z : Nat} (hz : z < 2 ^ (8 * ls.length))
    (last : ∀ l ∈ ls, ∃ e, G.Writes e ∧ G.In e l ∧ G.wv e = .num z ∧ (z = 0 ∨ G.fp e = ls) ∧
      ∀ a, G.Writes a → G.In a l → a = e ∨ G.co a e) :
    ∀ v, Ends G ls v ↔ v = z := by
  intro v
  unfold Ends
  rw [returns_word bits8 nd hz, Val.num.injEq]
  · intro l hl
    obtain ⟨e,he,hin,_,_,le⟩ := last l hl
    refine ⟨e, hl, he, hin, fun a ha hi hco => ?_⟩
    rcases le a ha hi with rfl|c
    · exact h.wf.co_irrefl _ hco
    exact h.co_cycle hco c
  · rintro e l ⟨hl,he,hin,top⟩
    obtain ⟨a,ha,hi,hv,hp,le⟩ := last l hl
    obtain rfl := (le e he hin).resolve_right (top a ha hi)
    exact ⟨hin,hv,hp⟩

/-- At each location there is a zero, either initial or written before this
launch. All other writes apart from the reductions precede it in coherence. -/
def Cleared (G : Exec I E) (ls : List I.Loc) (es : List E) :=
  ∀ l ∈ ls, ∃ z, G.Writes z ∧ G.In z l ∧ G.wv z = .num 0 ∧
    (∀ e ∈ es, G.co z e ∧ (G.IsInit z ∨ G.Cause z e)) ∧
    ∀ a, G.Writes a → G.In a l → a ∉ es → a = z ∨ G.co a z

variable {π : List Nat} {ev : Nat → E} {w : Nat → Nat}
    (h : G.Admitted) (bits8 : ∀ l ∈ ls, (G.space l).bits = 8) (nd : ls.Nodup) (len : ls.length = 4)
    (ord : (π.map ev).Pairwise G.co) (base : Cleared G ls (π.map ev))
    (mem : ∀ p ∈ π, G.Reads (ev p) ∧ G.Writes (ev p) ∧ G.fp (ev p) = ls)
    (atom : ∀ p ∈ π, ∀ q ∈ π, G.AtomicWith (ev p) (ev q))
    (write : ∀ p ∈ π, ∀ x < 2^32, G.rv (ev p) = .num x → G.wv (ev p) = .num (add.apply x [w p]))

include h ord in
theorem before_iff {i j : Nat} (hi : i < π.length) (hj : j < π.length) :
    G.co (ev π[i]) (ev π[j]) ↔ i < j := by
  have pair := List.pairwise_iff_getElem.mp (List.pairwise_map.mp ord)
  refine ⟨?_, pair i j hi hj⟩
  intro hc
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact lt
  · exact (h.wf.co_irrefl _ hc).elim
  · exact (h.co_cycle hc (pair j i hj hi gt)).elim

include h ord base mem in
theorem first_zero (hi : 0 < π.length) {a : E} {l : I.Loc} (rf : G.rf a l (ev π[0])) :
    G.wv a = .num 0 := by
  obtain ⟨_,hw,hfp⟩ := mem _ (List.getElem_mem hi)
  obtain ⟨ha,_,hal,hrl⟩ := h.wf.rf_wf _ _ _ rf
  have notin : a ∉ π.map ev := by
    rintro hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
    exact Nat.not_lt_zero _ ((before_iff h ord hj hi).mp (h.rmwAfterSource _ _ _ rf hw))
  obtain ⟨z,hz,hzl,hv,prior,last⟩ := base l (hfp ▸ (show l ∈ G.fp (ev π[0]) from hrl))
  rcases last a ha hal notin with rfl | co
  · exact hv
  obtain ⟨c,init|cause⟩ := prior _ (List.mem_map_of_mem (List.getElem_mem hi))
  · exact (h.co_cycle co (h.wf.co_init z a init ha ⟨l,hzl,hal⟩
      (by rintro rfl; exact h.wf.co_irrefl _ co))).elim
  exact (h.no_read_overwritten rf hz hzl (by rintro rfl; exact h.wf.co_irrefl _ co)
    (by rintro rfl; exact h.wf.co_irrefl _ c) cause co).elim

include h ord base mem atom in
theorem previous {i : Nat} (hi : i+1 < π.length) {l : I.Loc} (hl : G.In (ev π[i+1]) l) :
    G.rf (ev π[i]) l (ev π[i+1]) := by
  have h0 : i < π.length := by omega
  have hp := List.getElem_mem h0
  have hq := List.getElem_mem hi
  obtain ⟨hr,hw,hfp⟩ := mem _ hq
  obtain ⟨a,rf⟩ := h.wf.rf_total _ l hr hl
  have hc := h.rmwAfterSource _ _ _ rf hw
  have ns := h.atomic rf (atom _ hq _ hp) (.inl ((before_iff h ord h0 hi).mpr (by omega)))
  by_cases hin : a ∈ π.map ev
  · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hin
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp'
    have lt := (before_iff h ord hj hi).mp hc
    have ge := mt (before_iff h ord hj h0).mpr ns
    obtain rfl : j = i := by omega
    exact rf
  obtain ⟨ha,_,hal,_⟩ := h.wf.rf_wf _ _ _ rf
  obtain ⟨z,_,_,_,prior,last⟩ := base l (hfp ▸ (show l ∈ G.fp (ev π[i+1]) from hl))
  have cp := (prior _ (List.mem_map_of_mem hp)).1
  apply False.elim
  apply ns
  rcases last a ha hal hin with rfl|co
  · exact cp
  exact h.wf.co_trans _ _ _ co cp ⟨l, hal, by
    unfold Exec.In at *
    rwa [(mem _ hp).2.2, ← hfp]⟩

include h bits8 nd len ord base mem atom write in
theorem prefixes (i : Nat) (hi : i < π.length) :
    G.rv (ev π[i]) = .num (reduce w (π.take i)) := by
  induction i with
  | zero =>
    obtain ⟨hr,_,fp⟩ := mem _ (List.getElem_mem hi)
    have ret := h.wf.rv_wf _ hr
    rw [fp] at ret
    change G.rv (ev π[0]) = .num 0
    apply (returns_word bits8 nd (Nat.two_pow_pos _) (src := fun a l => G.rf a l (ev π[0]))
      (fun l hl => h.wf.rf_total _ l hr (by unfold Exec.In; rwa [fp]))
      (fun a l rf => ⟨(h.wf.rf_wf _ _ _ rf).2.2.1,first_zero h ord base mem hi rf,.inl rfl⟩) _).mp ret
  | succ i ih =>
    have hi' : i < π.length := by omega
    obtain ⟨hr,_,fp⟩ := mem _ (List.getElem_mem hi)
    have hp := List.getElem_mem hi'
    have val := write _ hp _ (reduce_lt w _) (ih hi')
    have ret := h.rv_eq hr (fun _ => previous h ord base mem atom hi)
      ((mem _ hp).2.2.trans fp.symm) (.inr ⟨_,8,val,by rwa [fp],by rw [fp,len]; exact Bulk.add_lt (o := add) rfl _ _⟩)
    rw [ret, val, List.take_succ_eq_append_getElem hi']
    simp only [reduce, List.foldl_append, List.foldl_cons, List.foldl_nil]

include h bits8 nd len ord base mem atom write in
theorem final_word :
    ∀ v, Ends G ls v ↔ v = reduce w π := by
  apply ends h bits8 nd (by rw [len]; exact reduce_lt w π)
  intro l hl
  obtain ⟨z,hz,hzl,hv,prior,last⟩ := base l hl
  by_cases empty : π.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp empty
    exact ⟨z,hz,hzl,hv,.inl rfl,fun a ha hla => last a ha hla (by simp)⟩
  let i := π.length - 1
  have hi : i < π.length := by unfold i; omega
  have hp := List.getElem_mem hi
  obtain ⟨_,hw,fp⟩ := mem _ hp
  have hin : G.In (ev π[i]) l := by unfold Exec.In; rwa [fp]
  have val := write _ hp _ (reduce_lt w _) (prefixes h bits8 nd len ord base mem atom write i hi)
  have eq : reduce w π = add.apply (reduce w (π.take i)) [w π[i]] := by
    have e : π.take (i+1) = π := by rw [show i+1 = π.length by unfold i; omega, List.take_length]
    rw [List.take_succ_eq_append_getElem hi] at e
    conv => lhs; rw [← e]
    simp only [reduce,List.foldl_append,List.foldl_cons,List.foldl_nil]
  refine ⟨_, hw, hin, by rwa [eq], .inr fp, fun a ha hal => ?_⟩
  by_cases he : a ∈ π.map ev
  · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp'
    rcases Nat.eq_or_lt_of_le (show j ≤ i by unfold i; omega) with rfl | lt
    · exact .inl rfl
    exact .inr ((before_iff h ord hj hi).mpr lt)
  have cp := (prior _ (List.mem_map_of_mem hp)).1
  apply Or.inr
  rcases last a ha hal he with rfl|co
  · exact cp
  exact h.wf.co_trans _ _ _ co cp ⟨l,hal,hin⟩

end Collect
end Lachesis.Backward
