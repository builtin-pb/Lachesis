import Kernels.SparseAttention.PeerEnd
import Kernels.SparseAttention.Soft

/-! # Scratch discipline for a complete softmax lane -/

namespace Lachesis.SparseAttention.Soft
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree} {p : Permit}
  {r i j s a x y z h pc : Nat} {jobs : List Nat}

namespace Checks

private theorem reserve (tail : Checks t p q) : Checks t p (Tree.reserve t q) := by
  refine .step (q := p) ?_ (fun _ _ => meeting fun _ _ => read fun _ _ => meeting fun _ _ => tail)
  rintro m u v _ ⟨rfl,_⟩ good
  rw [(Tree.meetRecord_ok good).2.2.2]
  exact .idle (by simp [Wrote,Tree.met])

private theorem publish {words : List (Nat × MbCount)} (tail : Checks t p q) :
    Checks t p (Tree.publish t pc words q) := by
  refine meeting fun _ _ => ?_
  split
  · induction words with
    | nil => exact fence tail
    | cons x xs ih => exact fixed (by simp [Wrote]) ih
  · exact tail

private theorem prologue (tail : Checks t p q) : Checks t p (Tree.prologue t q) := by
  refine meeting fun _ _ => meeting fun _ _ => ?_
  have rest : Checks t p (Tree.bar t 125 .start q) := meeting fun _ _ => tail
  unfold Tree.prepare
  split
  · exact reserve rest
  split
  · exact publish rest
  split
  · exact publish rest
  · exact rest

private theorem count (tail : Checks t p q) : Checks t p (Tree.softCount t r i q) := by
  refine read fun _ _ => .step (q := p) ?_ (fun _ _ => fixed (by simp [Wrote]) (arrive tail))
  rintro _ _ _ _ rfl _
  exact .idle (by simp [Wrote,List.mem_map])

private theorem tilesChecked {last : Nat → Nat → Nat → Tree}
    (hw : wp t < 4) (hs : 0 < s) (tail : ∀ a b c, Checks t (available 0 230176) (last a b c)) :
    Checks t (available 0 h) (Tree.softTiles t r last i j s x y z) := by
  induction s generalizing i j x y z h with
  | zero => omega
  | succ s ih =>
    rw [Tree.softTiles]
    refine tile hw fun a b c => ?_
    cases s with
    | zero => exact tail a b c
    | succ _ => exact ih (Nat.succ_pos _)

private theorem rows (hw : wp t < 4) :
    Checks t (available 0 230180) (Tree.softRows t r i j jobs) := by
  induction jobs generalizing r i j with
  | nil =>
    have exit : Checks t (available 0 230180) Tree.exit := fixed (by simp [Wrote]) .done
    rw [Tree.softRows,Tree.softExit]
    refine fixed (by simp [Wrote]) ?_
    split
    · exact meeting fun _ _ => exit
    · exact exit
  | cons u us ih =>
    rw [Tree.softRows]
    exact count (tilesChecked hw (lt_of_lt_of_le (by decide : 0 < 2) (two_le_tiles k r))
      fun _ _ _ => finish fun _ _ => output hw (wait (read fun _ _ => arrive ih)))

theorem program (hw : wp t < 4) :
    Checks t (available 0 230180) (Tree.program t jobs) := by
  rw [Tree.program,Tree.dispatch,ite_eq_left hw]
  exact prologue (read fun _ _ => rows hw)

end Checks

theorem serial {rs : List Rec} {ts : List (Option Tree.Item)} {m : Nat} {last : Tree}
    (hw : wp t < 4)
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t jobs) rs ts m last) :
    Serial t rs := (Checks.program hw).serial path

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.serial
