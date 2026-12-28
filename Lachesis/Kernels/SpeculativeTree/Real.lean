import Kernels.SpeculativeTree.Sample
import Kernels.SpeculativeTree.RealMove

namespace Lachesis.SpeculativeTree
open Front


def realBatch := Driver.batch exampleBatch

def real : List KDecoded → Launches
  | [a,b,c] =>
    let S := sample a b c
    { S with launches := S.launches.zipWith Driver.launch [realBatch.walkArgs,realBatch.chunkArgs,realBatch.finalArgs] }
  | _ => ⟨[],fun _ _ => none⟩

private theorem relocated (a b c : KDecoded)
    (old : (sample a b c).Admits [a,b,c] ∧ Stream (sample a b c) [a,b,c] 1 (fun _ => exampleBatch))
    (ok : ∀ g ∈ (real [a,b,c]).launches, g.ℓ.checkAdmits g.d = true) :
    (real [a,b,c]).Admits [a,b,c] ∧ Stream (real [a,b,c]) [a,b,c] 1 (fun _ => realBatch) := by
  refine ⟨⟨by simp [real,sample],fun g hg => ?_,fun i g hi => ?_⟩,rfl,fun j hj => ?_⟩
  · have h := KLaunch.admits_of_check (ok g hg)
    obtain ⟨u,hu,w,rfl⟩ : ∃ u ∈ (sample a b c).launches, ∃ w, g = Driver.launch u w := by
      simp only [real,sample,List.zipWith_cons_cons,List.zipWith_nil_left] at hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact ⟨_,.head _,_,rfl⟩
      rcases List.mem_cons.mp hg with rfl|hg
      · exact ⟨_,.tail _ (.head _),_,rfl⟩
      cases List.mem_singleton.mp hg
      exact ⟨_,.tail _ (.tail _ (.head _)),_,rfl⟩
    obtain ⟨d,_,v,hi,_⟩ := old.1.2.1 u hu
    refine ⟨d,h,v,?_,?_,?_⟩
    · intro i A hA
      change (u.ℓ.allocs.map Driver.alloc)[i]? = some A at hA
      rw [List.getElem?_map,Option.map_eq_some_iff] at hA
      obtain ⟨B,hB,rfl⟩ := hA
      exact hi i B hB
    · simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl <;> simp [Driver.launch]
    · simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl <;> simp [Driver.launch]
  · match i with
    | 0 | 1 | 2 => cases hi; simp [real,sample,Driver.launch]
    | _ + 3 => simp [real,sample] at hi
  · obtain rfl : j = 0 := by omega
    refine ⟨rfl, _, _, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ⟨rfl,rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩, ?_⟩
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl <;> rfl
    · obtain ⟨_,u,_,_,hu,_,_,_,call⟩ := old.2.2 0 (by decide)
      cases hu
      exact Driver.input (old.1.2.1 _ (.head _)).2.1
        (KLaunch.admits_of_check (ok _ (.head _))) rfl call.inputs

theorem real_call :
    (real programs).Admits programs ∧ Stream (real programs) programs 1 (fun _ => realBatch) := by
  apply relocated walkText.program chunkText.program finalText.program sample_call
  decide +kernel

theorem real_high :
    ∀ g ∈ (real programs).launches, g.ℓ.allocs ≠ [] ∧
      ∀ A ∈ g.ℓ.allocs, 2^46 ≤ A.base ∧ A.base + A.size ≤ 2^47 := by
  decide +kernel

theorem real_is : ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧
    (real ds).Admits ds ∧ Contract (real ds) ds :=
  ⟨programs,decoded,real_call.1,1,_,real_call.2⟩

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.real_is
#print axioms Lachesis.SpeculativeTree.real_high
