import Kernels.SpeculativeTree.ChunkFrame
import Kernels.SpeculativeTree.ChunkTail

/-! # Combining the untouched address registers with the three-store suffix -/

namespace Lachesis.SpeculativeTree.Chunk.Raw
open Front Lachesis.Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {s z : State} {rs : List Record} {r : Record}

private theorem live (h : Next (S.prog.env t) s r z) : ¬Exited (S.prog.env t) s := by
  intro dead
  rcases h with v|f
  · exact dead.no_valid _ _ v
  · exact f.noStep.1 dead

private theorem kept {x : Batch} (h : Knows s (location x t)) (eq : ∀ i ≤ 16, z.regs i = s.regs i) :
    Knows z (location x t) := by
  intro i v hv
  have hi : i ≤ 16 := by
    by_contra hn
    have ne : ∀ n ≤ 16, (i == n) = false := by intro n h; simp [show i ≠ n by omega]
    simp only [location,List.lookup_cons,ne 3 (by decide),ne 4 (by decide),ne 8 (by decide),
      ne 9 (by decide),ne 10 (by decide),ne 14 (by decide),ne 15 (by decide),ne 16 (by decide)] at hv
    contradiction
  rw [eq _ hi]
  exact h hv

include H ht

private theorem tail (pc : s.pc = 274) (kn : Knows s (location (calls (t.1.val/3)) t))
    (run : Issues (S.prog.env t) s rs z) : ∀ r ∈ rs, Bounded (calls (t.1.val/3)) t r := by
  have h := H.chunk_text (t:=t) ht
  obtain ⟨T,start,_,_,get⟩ := AllReduce.Track.extend (good:=fun _ => True) run
    (fun _ _ => trivial) none (by simp)
  have p : T.Walk 0 0 274 s.meets (location (calls (t.1.val/3)) t) [] :=
    ⟨.nil,by rw [start]; exact ⟨pc,rfl,kn,trivial⟩⟩
  obtain ⟨j,ev,q,ok⟩ := stores H ht p
  obtain ⟨flag,q⟩ := q.launchDependents h rfl rfl
  have q := q.exit h rfl rfl
  have cap : rs.length ≤ j+2 := by
    by_contra! bad
    have hn := live (get (List.getElem?_eq_getElem bad)).2
    exact hn (by rw [Exited,q.here.pc,List.getElem?_eq_none (by omega)])
  intro w hw
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have eq := (get hi).1
  rcases (q.path.at_step (Nat.zero_le i) (hi'.trans_le cap)).2 with empty|mem
  · rw [←eq,empty]
    simp [Bounded]
  rw [eq,List.mem_append,List.mem_append] at mem
  rcases mem with (mem|mem)|mem
  · exact ok _ _ mem
  · cases List.mem_singleton.mp mem; simp [Bounded]
  · cases List.mem_singleton.mp mem; simp [Bounded]

theorem suffix (pc : reach t s) (kn : Knows s (location (calls (t.1.val/3)) t))
    (run : Issues (S.prog.env t) s rs z) : ∀ r ∈ rs, Bounded (calls (t.1.val/3)) t r := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    rcases pc with ⟨lo,hi⟩|he
    · rcases hi.lt_or_eq with lt|eq
      · obtain ⟨u,step,rest⟩ := run
        obtain ⟨hr,hp,keep⟩ := next (H.chunk_text ht) lo lt step
        exact List.forall_mem_cons.mpr ⟨hr.bounded,ih hp (kept kn keep) rest⟩
      · exact tail H ht eq kn run
    · obtain ⟨_,hv,_⟩ := run
      exact (live hv (by rw [Exited,he,List.getElem?_eq_none (by omega)])).elim

end Lachesis.SpeculativeTree.Chunk.Raw
