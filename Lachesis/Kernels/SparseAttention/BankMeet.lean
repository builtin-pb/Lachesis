import Kernels.SparseAttention.BankBasic
import Kernels.SparseAttention.Transfer
import Kernels.SparseAttention.Remember
import Kernels.SparseAttention.SoftVote

/-! # Meetings, including both forms of failed meeting -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {m pc arg c i n : Nat} {q : Tree}
    {ord : Bool} {tail : List (List (Ev Loc))} {u : Told} {next : Told → Pick → Tree}
    {check : Told → Pick → Prop}

theorem Stages.append {s : List (List (Ev Loc))} (h : Stages boot s) (g : Stages boot tail) :
    Stages boot (s ++ tail) := by
  intro st hs
  exact (List.mem_append.mp hs).elim (h st) (g st)

theorem Stages.meet {ok present : Bool} (h : Stages boot tail) :
    Quiet boot (Tree.meetRecord t m pc arg ord ok tail present u) := by
  have met : Stages boot (Tree.met t m pc arg ord u) := by
    simp [Stages,Tree.met,Safe,sm]
  unfold Tree.meetRecord
  split
  · cases present
    · exact ⟨(met.append h).append (by simp [Stages]),by simp [StepOut.fail]⟩
    · exact ⟨met.append h,by simp⟩
  · exact ⟨by simp [Stages],by simp⟩

theorem Clean.rect : Clean (rectangle c i m n) := by
  intro l hl
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl
  exact Safe.other (by intro _ _; unfold sm; nofun)

namespace Checks

theorem meeting {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
    {present : Told → Pick → Bool} (safe : ∀ u v, Stages boot (tail u v))
    (more : ∀ u v, Checks boot runs t (next u v)) :
    Checks boot runs t (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine bare rfl ?_ more
  rintro m u v _ rfl
  exact .idle (safe u v).meet

theorem bar {b : Bar} (more : Checks boot runs t q) : Checks boot runs t (Tree.bar t pc b q) :=
  meeting (by simp [Stages,barEvs,Safe,sm]) fun _ _ => more

theorem barWarp  (more : Checks boot runs t q) : Checks boot runs t (Tree.barWarp t pc q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem elect  (more : Checks boot runs t q) : Checks boot runs t (Tree.elect t pc q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem shfl {y : Nat} (more : Checks boot runs t q) : Checks boot runs t (Tree.shfl t pc arg y q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem tcWait {flag : Bool} (more : Checks boot runs t q) : Checks boot runs t (Tree.tcWait t pc flag q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem vote {p : Bool} {f : Bool → Tree} (more : ∀ b, Checks boot runs t (f b)) :
    Checks boot runs t (Tree.vote t pc p f) :=
  meeting (by simp [Stages]) fun _ _ => more _

theorem remember {P : (Nat → Nat) → Prop} {f : (Nat → Nat) → Tree}
    (more : ∀ v, Checks boot runs t (f v)) : Checks boot runs t (Tree.remember P f) := by
  refine bare rfl ?_ (fun _ _ => more _)
  rintro m u v _ ⟨rfl,_⟩
  exact .idle ⟨by simp [Stages],by simp⟩

theorem transfer {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
    (safe : ∀ u, ∀ a ∈ accesses u, Clean a.fp) (more : ∀ u v, Checks boot runs t (next u v)) :
    Checks boot runs t (.ask (Tree.transfer t pc arg op accesses check) next) := by
  refine bare rfl ?_ more
  rintro m u v _ rfl
  refine .idle ⟨?_,?_⟩
  · intro st hs
    rcases List.mem_cons.mp hs with rfl|hs
    · simp
    · exact (Stages.meet (tail := []) (by simp [Stages])).own _ hs
  · intro st hs a ha l hl
    obtain rfl := List.mem_singleton.mp hs
    exact (safe _ _ ha _ hl).weaken

theorem tcRead {ls : List Loc} (safe : Clean ls) (more : ∀ u v, Checks boot runs t (next u v)) :
    Checks boot runs t (.ask (Tree.tcRead t pc arg ls check) next) := by
  refine transfer ?_ more
  intro u a ha l hl
  obtain ⟨⟨x,j⟩,hj,rfl⟩ := List.mem_map.mp ha
  obtain rfl := List.mem_singleton.mp hl
  exact safe _ (List.fst_mem_of_mem_zipIdx hj)

theorem tcStore {ls : List Loc} {vs : List Nat} (safe : Clean ls) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.tcStore t pc arg ls vs q) := by
  refine transfer ?_ (fun _ _ => more)
  intro u a ha l hl
  obtain ⟨⟨x,v⟩,hx,rfl⟩ := List.mem_map.mp ha
  obtain rfl := List.mem_singleton.mp hl
  exact safe _ (List.of_mem_zip hx).1

end Checks
end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Checks.tcRead
