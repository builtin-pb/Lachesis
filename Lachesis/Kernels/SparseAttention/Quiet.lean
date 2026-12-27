import Kernels.SparseAttention.Grant
import Kernels.SparseAttention.Entrance
import Kernels.SparseAttention.CancelStart

/-! # Isolation at the first barrier

Before CTA barrier zero, the only events involving the barrier bank
are the two elected lanes' fresh writes. No unit has yet issued. -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j n m p pc arg : Nat} {r : Rec} {u : Told} {ord ok present : Bool}

def Away (l : Loc) : Prop :=
  (∀ c b, l ≠ .bar c b) ∧ (∀ c p, l = sm c p → ¬ ((229400 ≤ p ∧ p < 229640) ∨ (230688 ≤ p ∧ p < 230704))) ∧ ¬l.ByteAt none

def HandleWrite (a : Access Loc Empty .thread) : Prop :=
  ∀ c o, sm c o ∈ a.fp → 229648 ≤ o → o < 229652 → a.op.writes →
    ∃ w, a = ⟨handle c,.write .weak w⟩ ∧ w % 2^32 = 0

def QuietStage (es : List (Ev Loc)) : Prop :=
  ∀ e ∈ es, match e with
    | .acc a => (∀ l ∈ a.fp, Away l) ∧ HandleWrite a
    | .issue _ => False
    | _ => True

def Quiet (r : Rec) : Prop := r.unit = [] ∧ ∀ st ∈ r.own, QuietStage st

theorem Quiet.empty : Quiet ⟨[],[]⟩ := ⟨rfl,by simp⟩

theorem Quiet.before (h : Quiet r) : r.NoCancel ∧ CLC.Untouched r := by
  refine ⟨fun st hs raw he => h.2 _ hs _ he, ?_, by rw [h.1]; simp⟩
  intro st hs a ha c p hl hp
  have e : ∀ l ∈ a.fp, Away l := (h.2 st hs (.acc a) ha).1
  have no := (e _ hl).2.1 c p rfl
  unfold Shield.Protected at hp
  rcases hp with hp|hp
  · omega
  · omega

theorem Quiet.no_bar (h : Quiet r) {st} (hs : st ∈ r.own) {a}
    (ha : Ev.acc a ∈ st) (c : Nat) : Loc.bar c 0 ∉ a.fp := by
  intro e
  have q : ∀ l ∈ a.fp, Away l := (h.2 st hs (.acc a) ha).1
  exact (q _ e).1 c 0 rfl

theorem Quiet.fail (h : Quiet r) : Quiet r.fail := by
  refine ⟨h.1, fun st hs => ?_⟩
  rcases List.mem_append.mp hs with hs|hs
  · exact h.2 _ hs
  · obtain rfl := List.mem_singleton.mp hs; simp [QuietStage]

theorem Quiet.meeting {tail : List (List (Ev Loc))} (ht : Quiet ⟨tail,[]⟩) :
    Quiet (Tree.meetRecord t m pc arg ord ok tail present u) := by
  have q : Quiet ⟨Tree.met t m pc arg ord u ++ tail,[]⟩ := by
    refine ⟨rfl,fun st hs => ?_⟩
    rcases List.mem_append.mp hs with hs|hs
    · rcases List.mem_cons.mp hs with rfl|hs
      · simp [QuietStage,HandleWrite,Away,sm]
      · obtain rfl := List.mem_singleton.mp hs
        simp [QuietStage,HandleWrite,Away,sm]
    · exact ht.2 _ hs
  unfold Tree.meetRecord
  split
  · cases present
    · exact q.fail
    · exact q
  · exact ⟨rfl,by simp [QuietStage]⟩

theorem Quiet.fence (f : Fence) : Quiet ⟨[[.fence f]],[]⟩ := ⟨rfl,by simp [QuietStage]⟩

theorem Quiet.only {a : Access Loc Empty .thread} (h : ∀ l ∈ a.fp, Away l) (w : HandleWrite a) :
    Quiet ⟨[[.acc a]],[]⟩ := by
  refine ⟨rfl,?_⟩
  simpa [QuietStage] using And.intro h w

end Lachesis.SparseAttention.History
