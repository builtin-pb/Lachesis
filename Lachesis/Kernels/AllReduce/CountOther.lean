import Kernels.AllReduce.CountPush
import Kernels.AllReduce.Push.PollAddress

/-! # The push's other accesses

The two guarded sends and the clear name only buffers. On the polling path we first need only the fact that every access is a read. Once the turn is correct, every poll names this rank's own buffer. -/

namespace Lachesis.AllReduce
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {P : H.Prefix t}
    {κ j r n x y u i m o : Nat} {all : Bool} {rc : Record}

namespace Clear

theorem atomic_apart (hr : r < 8) (b o : Nat) (v : Val) : apartWords κ all (atomic κ r b o v) := by
  unfold atomic
  split
  · have h := offWords.heapBytes (κ := κ) (a := r) (k := 4) (o := o) (by omega) (by omega)
    simp [erase,apartWords,h]
  · exact apartWords.fail

theorem Sweep.apart {L : Lane} {stop a z : Nat} {rs : Actions}
    (s : Sweep κ L a stop z rs) (hr : L.r < 8) (mem : (i,rc) ∈ rs) : apartWords κ all rc := by
  induction s with
  | done => simp at mem
  | step lt v _ ih =>
    rcases List.mem_append.mp mem with mem|mem
    · unfold access at mem
      split at mem
      · simp only [batch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
        rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact atomic_apart hr _ _ _
      · contradiction
    · exact ih mem

end Clear

namespace Push

private theorem group_apart (κ o v : Nat) : apartWords κ all (groupStore κ o v) := by
  unfold groupStore
  split
  · refine ⟨?_,by simp [broadcast]⟩
    intro stage hs a ha _
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨l,d⟩,hl,eq⟩ := List.mem_map.mp ha
    cases eq
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hl
    have := List.mem_range.mp hq
    exact offWords.heapVec (a := 14+q) (o := o) (k := 4) (n := 4) (by omega) (by omega) _
      (List.fst_mem_of_mem_zipIdx h)
  · exact apartWords.fail

private theorem send_apart {v : VectorRead} (mem : (i,rc) ∈ send κ C r x o m v) :
    apartWords κ all rc := by
  unfold send at mem
  split at mem
  · have eq := (Prod.mk.inj (List.mem_singleton.mp mem)).2
    rw [eq]
    split
    · exact apartWords.write (offWords.heapVec (by omega) (by omega))
    · exact apartWords.fail
  · contradiction

private theorem before_apart {K : Fin S.launches.length} {w : Turn} {v : VectorRead} {f : Bool}
    (skip : i ≠ turnAt K.val x y+4 ∧ i ≠ turnAt K.val x y+5)
    (mem : (i,rc) ∈ before (S := S) K C j r x y u w v m f) : apartWords K.val all rc := by
  simp only [before,List.mem_append] at mem
  rcases mem with (((((ad|g)|rel)|read)|shard)|send)|tr
  · unfold admission at ad
    split at ad
    · contradiction
    · rw [(Prod.mk.inj (List.mem_singleton.mp ad)).2]
      simp [apartWords]
  · simp only [grid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at g
    rcases g with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact apartWords.param
    · simp [apartWords]
  · unfold release at rel
    split at rel
    · rw [(Prod.mk.inj (List.mem_singleton.mp rel)).2]
      simp [apartWords]
    · contradiction
  · simp only [turnReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at read
    rcases read with ⟨_,rfl⟩|⟨_,rfl⟩|⟨eq,_⟩|⟨eq,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals first | exact apartWords.param | exact (skip.1 eq).elim | exact (skip.2 eq).elim
  · simp only [shardReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shard
    rcases shard with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact apartWords.param
    · exact apartWords.param
    · exact apartWords.read (offWords.heapVec (by decide) (by decide))
  · exact send_apart send
  · rw [(Prod.mk.inj (List.mem_singleton.mp tr)).2]
    simp [apartWords]

theorem Plan.apart (K : Plan P j r n x y u)
    (hl : Launch C t.1.val j r n S.launches[t.1]) (hr : r < 8)
    (hx : x < 2048) (hu : 128*y+u < 896)
    (hi : i < P.cut) (skip : i ≠ turnAt t.1.val x y+4 ∧ i ≠ turnAt t.1.val x y+5)
    (correct : all = true → K.mid ≤ i → K.w.first.get 0 = (C.turn+j)%3 ∧ K.w.first.get 2 = C.size) :
    apartWords t.1.val all (P.recd i) := by
  rcases (K.walk.path.at_step (Nat.zero_le _) (hi.trans_le (P.upper K.walk))).2 with no|mem
  · rw [no]; exact apartWords.empty
  simp only [List.mem_append] at mem
  rcases mem with (((before|clr)|sums)|clr')|exit
  · exact before_apart skip before
  · exact Clear.Sweep.apart K.cleared hr clr
  · by_cases owner : x%8 = r
    · obtain ⟨k,tests,V,R,eq,run,res,_⟩ := K.sum.owner owner
      rw [eq] at sums
      rcases List.mem_append.mp sums with test|pub
      · cases all with
        | false => exact apartWords.quiet (res.quiet _ _ test)
        | true =>
          obtain ⟨turn,size⟩ := correct rfl (run.record test).1
          have loc := located H hl hr hx hu turn size
          exact apartWords.action (res.actions loc _ _ test)
            (fun _ _ _ _ => offWords.heapBytes (by omega) (by omega))
      · unfold publishSum at pub
        split at pub
        · rw [(Prod.mk.inj (List.mem_singleton.mp pub)).2]
          exact group_apart _ _ _
        · contradiction
    · rw [K.sum.skip owner] at sums
      contradiction
  · exact Clear.Sweep.apart K.cleared' hr clr'
  · rw [(Prod.mk.inj (List.mem_singleton.mp exit)).2]
    simp [apartWords]

end Push
end Lachesis.AllReduce
