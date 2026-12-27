import Kernels.SparseAttention.SharedOBasic
import Kernels.SparseAttention.NamedClock

/-! # Meeting records and counter increments -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {pc arg m x y : Nat} {ord ok yes : Bool} {s z : Frame} {q : Tree} {u : Told}
    {next : Told → Pick → Tree} {check : Told → Pick → Prop} {b : Bar}

theorem meetSite {tail : List (List (Ev Loc))}
    (bell : Bell t (Tree.meetRecord t m pc arg ord ok tail yes u) →
      s.clear = true ∧ (s.sends = .drained ∨ OutputBell H t s)) :
    Report H t s none (Tree.meetRecord t m pc arg ord ok tail yes u) := by
  refine ⟨?_,?_,?_,bell,by simp⟩
  all_goals unfold Tree.meetRecord; split_ifs <;>
    simp [Accesses,Spot,Weak,Tree.met,Chunk,Bulk,StepOut.fail]

theorem meeting {ok : Offers → Bool} {present : Told → Pick → Bool}
    {tail : Told → Pick → List (List (Ev Loc))}
    (off : ∀ u v b st, (tail u v)[0]? = some st → ∀ n, arrival t.1 b n ∉ st)
    (more : ∀ u v, Checks H t s (next u v)) :
    Checks H t s (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine .ask ?_ more
  rintro m u v _ rfl
  refine ⟨meetSite ?_,fun good => ?_⟩
  · rintro ⟨st,n,h,mem⟩
    have no := off u v .all st
    generalize tail u v = xs at h no
    unfold Tree.meetRecord at h
    cases xs <;> split_ifs at h <;> simp [Tree.met,StepOut.fail] at h
    all_goals subst st; exfalso
    all_goals first | exact no rfl n mem | simp [arrival] at mem
  · rw [(Tree.meetRecord_ok good).2.2.2]
    refine idle ?_ (by simp [Chunk,Tree.met]) (by simp [Bulk,Tree.met])
      (nonstore _ (by simp [Door,Tree.met,CLC.waited]) rfl)
    intro b n w h
    exact off u v b _ h.1 n (by simp)

theorem transfer {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
    (ne : op ≠ .bulkGroup)
    (more : ∀ u v, Checks H t s (next u v)) :
    Checks H t s (.ask (Tree.transfer t pc arg op accesses check) next) := by
  refine .ask ?_ more
  rintro m u v _ rfl
  refine simple ?_ (by simp [Accesses,Spot]) (by simp [Tree.transfer])
    (nonstore _ ?_ rfl)
  · constructor <;> unfold Tree.meetRecord <;> split_ifs <;>
      simp [Chunk,Bulk,ne,Quiet,Mark,Tree.met,Bell,arrival,StepOut.fail]
  · unfold Tree.meetRecord
    split_ifs <;> simp [Door,Tree.met,StepOut.fail,CLC.waited]

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.meeting
