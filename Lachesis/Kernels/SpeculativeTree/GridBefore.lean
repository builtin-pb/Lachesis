import Kernels.SpeculativeTree.Grid
import Kernels.SpeculativeTree.ChunkInitial

/-! # Final and chunk cannot touch a global view before their grid wait -/
namespace Lachesis.SpeculativeTree.History
open Front Exec Lachesis.Flow Chunk.Raw
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
  {t : S.Thread} {e : H.E} {a : Tensor} {o m : Nat}

private theorem through_wait (P : H.Prefix t (fun _ => True)) (ht : t.1.val%3 ≠ 0) :
    ∃ j b, P.toTrack.Path 0 (j+1)
      (entryEvents t b 8 ++ [(j,⟨[[.asyncWait .grid]],[]⟩)]) := by
  by_cases g : t.1.val%3 = 1
  · have h := H.chunk_text (t:=t) g
    have q := H.chunk_entry (T:=P.toTrack) P.start (fun _ _ => trivial) g
    rw [entryStep,ite_eq_right (by omega)] at q
    have q := q.alu h rfl rfl rfl rfl rfl rfl
    have q := q.one (out:=⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
    exact ⟨11,0,q.path⟩
  have g : t.1.val%3 = 2 := by omega
  have h := H.final_text (t:=t) g
  have q := H.final_entry (T:=P.toTrack) P.start (fun _ _ => trivial) g
  rw [entryStep,ite_eq_right (by omega)] at q
  have q := q.alu h rfl rfl rfl rfl rfl rfl
  have q := q.alu h rfl rfl rfl rfl rfl rfl
  have q := q.alu h rfl rfl rfl rfl rfl rfl
  have q := q.one (out:=⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  exact ⟨13,4,q.path⟩

theorem past_array {q k op} (ht : t.1.val%3 ≠ 0)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a o m,op⟩))
    (ho : o < (calls (t.1.val/3)).bytes a) (hm : 0 < m) :
    H.PastGrid t e := by
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  obtain ⟨j,b,path⟩ := through_wait P ht
  obtain ⟨i,d,rfl,hit⟩ := H.own he
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hit
  have cut : i < P.cut ∨ j < P.cut := by
    by_contra! bad
    have hi := (List.getElem?_eq_some_iff.mp hr).1
    have hv := List.getElem?_eq_getElem (bad.1.trans_lt hi)
    apply P.short _ hv
    refine ⟨supplied_before he bad.1 hv,?_,trivial⟩
    intro l u c eq
    obtain ⟨l',u',c',meet⟩ := at_cut P (hv.trans (congrArg some eq))
      (l:=l) (o:=u) (a:=c) ⟨0,0,rfl⟩
    obtain ⟨st,hs,mem⟩ := meet.mem
    rcases (path.at_step (Nat.zero_le _) (Nat.lt_succ_of_le bad.2)).2 with em|ev
    · simp [em] at hs
    simp only [entryEvents,List.mem_append,List.mem_singleton] at ev
    rcases ev with (stt|args)|wait
    · split at stt
      · cases stt
      rw [(Prod.mk.inj (List.mem_singleton.mp stt)).2] at hs
      simp [startWait] at hs
      simp [hs] at mem
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp args
      rw [←(Prod.mk.inj eq).2] at hs
      simp [argumentRead] at hs
      simp [hs] at mem
    · rw [(Prod.mk.inj wait).2] at hs
      simp at hs; simp [hs] at mem
  have lt : j < i := by
    by_contra! bad
    rw [←Option.some.inj ((P.agree i (by omega)).symm.trans hr)] at hx
    rcases (path.at_step (Nat.zero_le _) (Nat.lt_succ_of_le bad)).2 with em|ev
    · simp [em] at hx
    simp only [entryEvents,List.mem_append,List.mem_singleton] at ev
    rcases ev with (stt|args)|wait
    · split at stt
      · cases stt
      rw [(Prod.mk.inj (List.mem_singleton.mp stt)).2] at hx
      cases k <;> cases d <;> simp [startWait] at hx
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp args
      rw [←(Prod.mk.inj eq).2] at hx
      cases k <;> cases d <;> simp [argumentRead] at hx
      have h0 := congrArg (fun xs => xs[0]?) hx.1
      obtain ⟨l,_,_,_,_,hl⟩ := H.array_heap t.1 a
      simp [arrayBytes,paramBytes,hm] at h0
      obtain ⟨_,_,h0⟩ := h0
      exact Loc.noConfusion ((hl _ ho).symm.trans h0.symm)
    · rw [(Prod.mk.inj wait).2] at hx
      cases k <;> cases d <;> simp at hx
  have seen := (path.record (List.mem_append_right _ (List.mem_singleton_self _))).2.2
  refine H.past_own he lt (show ownAt H.runs t j 0 0 = some (.asyncWait .grid) from ?_)
  rw [ownAt,P.agree j (by omega),seen]
  rfl

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.past_array
