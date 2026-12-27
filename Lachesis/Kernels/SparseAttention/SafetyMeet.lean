import Kernels.SparseAttention.SafetyBasic
import Kernels.SparseAttention.Transfer
import Kernels.SparseAttention.Remember
import Kernels.SparseAttention.SoftVote

/-! # Meetings and tensor transfers avoid global reads -/

namespace Lachesis.SparseAttention.Safety
open Front

variable {k : KLaunch} {t : Thread k} {m pc arg c i n : Nat} {q : Tree}
    {ord : Bool} {tail : List (List (Ev Loc))} {u : Told} {next : Told → Pick → Tree}
    {check : Told → Pick → Prop}

theorem Stages.meet {ok present : Bool} (h : Stages k tail) :
    Safe k (Tree.meetRecord t m pc arg ord ok tail present u) := by
  have met : Stages k (Tree.met t m pc arg ord u) := by
    simp [Stages,Tree.met]
  unfold Tree.meetRecord
  split
  · cases present
    · exact ⟨(met.append h).append (by simp [Stages]),by simp [StepOut.fail]⟩
    · exact ⟨met.append h,by simp⟩
  · exact ⟨by simp [Stages],by simp⟩

theorem Clean.rect : Clean (rectangle c i m n) := by
  intro l hl
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl
  nofun

namespace Checks

theorem meeting {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
    {present : Told → Pick → Bool} (safe : ∀ u v, Stages k (tail u v))
    (more : ∀ u v, Checks k (next u v)) :
    Checks k (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine .step ?_ more
  rintro m u v _ rfl
  exact (safe u v).meet

theorem bar {b : Bar} (more : Checks k q) : Checks k (Tree.bar t pc b q) :=
  meeting (by simp [Stages,barEvs]) fun _ _ => more

theorem barWarp  (more : Checks k q) : Checks k (Tree.barWarp t pc q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem elect  (more : Checks k q) : Checks k (Tree.elect t pc q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem shfl {y : Nat} (more : Checks k q) : Checks k (Tree.shfl t pc arg y q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem tcWait {flag : Bool} (more : Checks k q) : Checks k (Tree.tcWait t pc flag q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem vote {p : Bool} {f : Bool → Tree} (more : ∀ b, Checks k (f b)) :
    Checks k (Tree.vote t pc p f) :=
  meeting (by simp [Stages]) fun _ _ => more _

theorem transfer {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
    (safe : ∀ u, ∀ a ∈ accesses u, Clean a.fp ∧ a.fp ≠ []) (more : ∀ u v, Checks k (next u v)) :
    Checks k (.ask (Tree.transfer t pc arg op accesses check) next) := by
  refine .step ?_ more
  rintro m u v _ rfl
  refine ⟨?_,?_⟩
  · intro st hs
    rcases List.mem_cons.mp hs with rfl|hs
    · simp
    · exact (Stages.meet (k := k) (tail := []) (by simp [Stages])).own _ hs
  · intro st hs a ha
    obtain rfl := List.mem_singleton.mp hs
    exact Unit.clean (safe _ _ ha).1 (fun h => ((safe _ _ ha).2 h).elim)

theorem tcRead {ls : List Loc} (safe : Clean ls) (more : ∀ u v, Checks k (next u v)) :
    Checks k (.ask (Tree.tcRead t pc arg ls check) next) := by
  refine transfer ?_ more
  intro u a ha
  obtain ⟨⟨x,j⟩,hj,rfl⟩ := List.mem_map.mp ha
  refine ⟨?_,nofun⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact safe _ (List.fst_mem_of_mem_zipIdx hj)

theorem tcStore {ls : List Loc} {vs : List Nat} (safe : Clean ls) (more : Checks k q) :
    Checks k (Tree.tcStore t pc arg ls vs q) := by
  refine transfer ?_ (fun _ _ => more)
  intro u a ha
  obtain ⟨⟨x,v⟩,hx,rfl⟩ := List.mem_map.mp ha
  refine ⟨?_,nofun⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact safe _ (List.of_mem_zip hx).1

end Checks
end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.Checks.tcRead
