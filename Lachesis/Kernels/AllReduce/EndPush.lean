import Kernels.AllReduce.Slot.Classify

/-! # No stuck push instruction

The rank parameter is loaded immediately after the second control vector. Even a failure at the first payload instruction would leave that parameter load in the execution. This suffices to fix the turn, lengths and poll addresses. -/

namespace Lachesis.AllReduce
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

theorem History.Prefix.before_end (P : H.Prefix t) {m n : Nat} {rs : Actions}
    (w : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (live : ¬Exited (S.prog.env t) (P.state P.cut)) : P.cut < n := by
  apply lt_of_le_of_ne (P.upper w)
  intro eq
  apply live
  rw [eq,Exited,w.here.pc,List.getElem?_eq_none (by omega)]

private theorem Push.Plan.rank_at {P : H.Prefix t} {j r n x y u : Nat} (K : Plan P j r n x y u) :
    P.recd (turnAt t.1.val x y+6) = argumentRead (S:=S) t.1 580 4 (.num r) := by
  apply (K.walk.path.record ?_).2.2
  simp only [before,List.mem_append,turnReads,List.mem_cons]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
    (.inr (.inr (.inr (.inr (.inl trivial))))))))))))

namespace History.Buffers
variable {A : H.Control} (B : Buffers A)
include B

theorem push_step (hp : t.1.val%16 < 8) (present : H.Present t)
    (live : ¬Exited (S.prog.env t) ((A.path t).state (A.path t).cut))
    (err : (A.path t).recd (A.path t).cut = ⟨[[.fail]],[]⟩) : False := by
  let P := A.path t
  change P.recd P.cut = ⟨[[.fail]],[]⟩ at err
  let K := B.plan t hp
  have lt := P.before_end K.walk live
  have mem := (K.walk.path.at_step (Nat.zero_le _) lt).2
  rw [err] at mem
  rcases mem with bad|mem
  · contradiction
  by_cases m : (P.cut,⟨[[.fail]],[]⟩) ∈ K.payload
  · have lo : pushRead (S:=S) C t + 1 < P.cut := K.late m
    have rank : P.recd (pushRead (S:=S) C t + 2) =
        argumentRead (S:=S) t.1 580 4 (.num (t.1.val%8)) := K.rank_at
    have hi : pushRead (S:=S) C t + 2 < P.cut := by
      apply lt_of_le_of_ne lo
      intro eq
      rw [eq,err] at rank
      cases rank
    obtain ⟨_,ev⟩ := P.event hi rank (k := 0)
      (x := .acc ⟨paramBytes (S:=S) t.1 580 4,.read .weak .ret (.num (t.1.val%8))⟩) ⟨0,rfl⟩
    obtain ⟨e,he⟩ := present ev
    have given := B.given_at hp ⟨e,_,_,he⟩ (Nat.lt_succ_self _)
    cases (B.payload_given given m).2 (k:=0) (d:=0) (x:=.fail) rfl <;> contradiction
  exact ((K.outside mem m).2 [.fail] (by simp) .fail (by simp)).1 rfl

end History.Buffers
end Lachesis.AllReduce
