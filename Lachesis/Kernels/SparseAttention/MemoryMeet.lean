import Kernels.SparseAttention.MemoryBasic
import Kernels.SparseAttention.BankMeet

/-! # Actions which leave both ordinals alone -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {t : Thread k} {m pc arg c i n : Nat} {q : Tree}
    {ord : Bool} {tail : List (List (Ev Loc))} {u : Told} {next : Told → Pick → Tree}
    {check : Told → Pick → Prop} {P : Sites} {s : Cursor}

theorem Stages.meet {ok present : Bool} (h : Stages tail) :
    Quiet (Tree.meetRecord t m pc arg ord ok tail present u) := by
  have met : Stages (Tree.met t m pc arg ord u) := by
    simp [Stages,Tree.met,Clean,Safe,sm]
  unfold Tree.meetRecord
  split
  · cases present
    · exact ⟨(met.append h).append (by simp [Stages]),by simp [StepOut.fail],by simp [StepOut.fail,Tree.met]⟩
    · exact ⟨met.append h,by simp,by simp [Tree.met]⟩
  · exact ⟨by simp [Stages],by simp,by simp⟩

theorem Cursor.meet {ok present : Bool} : s.step none (Tree.meetRecord t m pc arg ord ok tail present u) = s := by
  unfold Tree.meetRecord
  split <;> cases present <;> rfl

namespace Checks

theorem meeting {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
    {present : Told → Pick → Bool} (safe : ∀ u v, Stages (tail u v))
    (more : ∀ u v, Checks P s (next u v)) :
    Checks P s (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine same rfl ?_ more
  rintro m u v _ rfl
  exact ⟨(safe u v).meet,Cursor.meet⟩

theorem bar {b : Bar} (more : Checks P s q) : Checks P s (Tree.bar t pc b q) :=
  meeting (by simp [Stages,barEvs,Clean,Safe,sm]) fun _ _ => more

theorem barWarp (more : Checks P s q) : Checks P s (Tree.barWarp t pc q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem elect (more : Checks P s q) : Checks P s (Tree.elect t pc q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem shfl {y : Nat} (more : Checks P s q) : Checks P s (Tree.shfl t pc arg y q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem tcWait {flag : Bool} (more : Checks P s q) : Checks P s (Tree.tcWait t pc flag q) :=
  meeting (by simp [Stages]) fun _ _ => more

theorem vote {p : Bool} {f : Bool → Tree} (more : ∀ b, Checks P s (f b)) :
    Checks P s (Tree.vote t pc p f) :=
  meeting (by simp [Stages]) fun _ _ => more _

theorem remember {R : (Nat → Nat) → Prop} {f : (Nat → Nat) → Tree}
    (more : ∀ v, Checks P s (f v)) : Checks P s (Tree.remember R f) := by
  refine same rfl ?_ (fun _ _ => more _)
  rintro _ _ _ _ ⟨rfl,_⟩
  exact ⟨⟨by simp [Stages],by simp,by simp⟩,rfl⟩

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.meeting
