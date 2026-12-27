import Kernels.SparseAttention.GuideSoft

/-! # The vote decides which 32 transfer calls follow -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC Soft

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m p i j a w c o : Nat} {q : Tree} {cs : List Call}
    {f : Nat → Nat} {moves : Bool}

def stripCalls (w u : Nat) : List Call :=
  let ptr := tmemAt (2097152*w+32*u) 0 0
  [.fixed (682+53*u) ptr,.fixed (683+53*u) 0,.fixed (732+53*u) ptr,.fixed (733+53*u) 0]

theorem Ready.strip {u : Nat} (more : H.Ready t (m+4) p cs q) :
    H.Ready t m p (stripCalls (wp t) u ++ cs) (Tree.strip t a u q) := by
  refine transfer fun _ _ => tcWait (remember fun _ => transfer fun _ _ => tcWait more)

theorem Ready.strips {us : List Nat}
    (more : H.Ready t (m + (us.flatMap (stripCalls (wp t))).length) p cs q) :
    H.Ready t m p (us.flatMap (stripCalls (wp t)) ++ cs)
      (us.foldr (fun u => Tree.strip t a u) q) := by
  induction us generalizing m with
  | nil => exact more
  | cons u us ih =>
    rw [List.flatMap_cons,List.append_assoc,List.foldr_cons]
    apply strip
    refine ih ?_
    rw [List.flatMap_cons,List.length_append,← Nat.add_assoc] at more
    exact more

def scaleCalls (w j : Nat) (moves : Bool) : List Call :=
  if j ≠ 0 ∧ moves then (List.range 8).flatMap (stripCalls w) else []

theorem Ready.scaled (more : H.Ready t (m+(scaleCalls (wp t) j moves).length) p cs q) :
    H.Ready t m p (scaleCalls (wp t) j moves ++ cs) (Tree.continuePV t j a moves q) := by
  unfold Tree.continuePV scaleCalls at *
  split
  · rename_i h
    rw [if_pos h] at more
    exact fence (strips (fence more))
  · rename_i h
    rw [if_neg h] at more
    exact more

theorem Ready.publishP (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.publishP t f q) := by
  apply fence
  iterate 4 refine store ?_
  exact more

theorem Ready.handoff (more : H.Ready t (m+(scaleCalls (wp t) j moves).length) p cs q) :
    H.Ready t m p (scaleCalls (wp t) j moves ++ cs) (Tree.handoff t i j a moves f q) := by
  unfold Tree.handoff Tree.previousPV
  split
  · exact publishP (scaled (fence (arrive more)))
  · exact wait (publishP (scaled (fence (arrive more))))

noncomputable def tileCalls (H : History k d) (c w m j : Nat) : List Call :=
  scoreCalls w ++ .fixed 517 Bar.all.id.val :: ⟨526,none⟩ ::
    scaleCalls w j (H.ballot c w (m+6))

theorem Ready.tile {r x y z : Nat} {next : Nat → Nat → Nat → Tree}
    (more : ∀ u v w, H.Ready t (m+(H.tileCalls t.1 (wp t) m j).length) p cs (next u v w)) :
    H.Ready t m p (H.tileCalls t.1 (wp t) m j ++ cs) (Tree.softTile t r i j x y z next) := by
  have len : (scoreCalls (wp t)).length = 5 := rfl
  rw [tileCalls,List.append_assoc,List.cons_append,List.cons_append]
  refine exchange (fun _ => peak (fun _ => center (fun u v factor => remember (fun g => ?_))))
  refine handoff ?_
  specialize more u (g 0) v
  rw [tileCalls,List.length_append,len,List.length_cons,List.length_cons] at more
  rw [show ∀ n, m + (5+(n+1+1)) = m+5+2+n by omega] at more
  exact more

end Lachesis.SparseAttention.History
