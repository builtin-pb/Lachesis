import Kernels.FA4Backward.Main.ForwardLastWait

/-! # Last waits before shutdown

A test of each single-use flag in the compute epilogue has
the required phase. The other role suffixes consist of the five
drain polls on the loader, or actions with no such polls. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


variable {x y : List Act}

theorem suffix (eq : Main.actions D t = x ++ y) (early : Passed σ D pos t x.length)
    (late : Clear σ D pos t x.length y) (poll : PollAt D t i) :
    ¬Stopped σ D t (pos t) i := by
  by_cases lt : i < x.length
  · exact early _ lt
  refine walk_clear late ?_ (le_of_not_gt lt) ?_ poll
  · intro j a hj
    rw [eq,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hj]
  obtain ⟨_,_,_,_,_,_,ha⟩ := poll
  rw [← List.length_append,← eq]
  exact (List.getElem?_eq_some_iff.mp ha).1

variable (ticks : ∀ r, Clock σ D pos r)

include ticks in
theorem final_steps (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Clear σ D pos t ((statBook D t).baseAt (work D t)) (Final.program D t) := by
  let tag (n : Nat) (a : Act) :=
    (Main.actions D t)[n]? = some a → Charge σ D pos t n a
  have ctx := ticks (8*work D t+2)
  have prot := plan.protocol ctx.emb (fun _ hu => Cluster.from_embeddings ctx.emb hu) σ.sound
  have one {p n : Nat} (port : p ∈ [112,120,296,328])
      (paid : (plan D σ.H pos).Full Word.mode (.mb (block t) p) 0) :
      tag n (Act.poll (sharedBytes (block t) p 8) .cluster false) := by
    intro hit
    exact .inr (fun s => single prot hit port paid s.pending)
  have bills {p n : Nat} (port : p = 112 ∨ p = 120) :
      Tagged Init.offsets t tag n (Final.ready t p) := by
    refine Tagged.append (Tagged.cons (.inr (one (p:=p) (by simp; omega) (ctx.terminal h port)))
      (Tagged.clear (Off.one .fence))) (Tagged.optional fun _ => ?_)
    exact Tagged.cons (.inr (one (p:=328) (by decide) ((ticks _).woke h)))
      (Tagged.clear (Off.one .fence))
  have labels : Tagged Init.offsets t tag ((statBook D t).baseAt (work D t))
      (Final.program D t) := by
    unfold Final.program Final.path Final.opening Final.release Final.k1 Final.v1
    refine Tagged.append (Tagged.append ?_ (Tagged.clear (Off.append
      (Off.append Off.sync Off.issue) (Off.append (Off.append Off.finish (Off.one .fence)) (Off.one .bar)))))
      (Tagged.clear (Off.one .exit))
    refine Tagged.append (Tagged.append (Tagged.append ?_ (Tagged.clear Off.burst))
      (Tagged.clear (Off.append (Off.append Off.sync Off.issue) Off.sync))) (Tagged.clear Off.burst)
    exact Tagged.append (Tagged.append (Tagged.append (Tagged.append (Tagged.append
      (Tagged.chosen fun _ _ => .post) (bills (.inl rfl))) (Tagged.clear Off.burst))
      (Tagged.clear (Off.append (Off.append Off.sync Off.issue) Off.sync))) (Tagged.clear Off.burst))
      (Tagged.append (Tagged.clear (Off.append Off.sync Off.issue))
        (Tagged.append (Tagged.clear Off.finish) (bills (.inr rfl))))
  intro j a hj
  refine (labels hj).imp_right fun step => step ?_
  rw [staffPath D hw,Book.baseAt,← List.length_append,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hj]

include ticks in
theorem reduced (h : Active D t) (hw : warp t < 4) (poll : PollAt D t i) :
    ¬Stopped σ D t (pos t) i := by
  refine suffix (reduce_total D hw) ?_ ?_ poll
  · have last : work D t-1 < work D t := by have := h.tiles.1; omega
    have met := (ticks (8*((work D t-1)+1)+7)).retire h hw last
    rw [Nat.sub_add_cancel h.tiles.1] at met
    rw [List.length_append]
    exact met
  unfold Reduce.trailer
  exact Tagged.clear (Off.append (Off.optional (Off.one .wait))
    (Off.cons .bar (Off.cons .wait (Off.cons .bar (Off.one .exit)))))

include ticks in
theorem computed (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (poll : PollAt D t i) : ¬Stopped σ D t (pos t) i := by
  refine suffix (staffPath D hw) ?_ ?_ poll
  · rw [List.length_append]
    have paid := (ticks (8*work D t+3)).stat (b:=true) (i:=work D t) h hw le_rfl
    exact paid.less (Nat.le_add_right ..)
  rw [List.length_append]
  exact final_steps ticks h hw


include ticks in
theorem relayed (h : Active D t) (hw : warp t = 14) (poll : PollAt D t i) :
    ¬Stopped σ D t (pos t) i := by
  have path : Main.actions D t =
      (Pulse.relayBook D t).pre ++ (Pulse.relayBook D t).page (work D t) ++
        [fixed Script.exitRecord] := by
    simp only [Main.actions,role,hw,show ¬14<4 by decide,show ¬14<12 by decide,
      show ¬(14:Nat)=12 by decide,show ¬(14:Nat)=13 by decide,↓reduceIte,Pulse.relayBook,
      Book.page,lead,Relay.program,Relay.actions,List.append_assoc,List.cons_append,List.nil_append]
  refine suffix path ?_ (Tagged.clear (Off.one .exit)) poll
  have last : work D t-1 < work D t := by have := h.tiles.1; omega
  have met := (ticks (8*((work D t-1)+1)+5)).relay h hw last
  rw [Nat.sub_add_cancel h.tiles.1] at met
  rw [List.length_append]
  exact met

include ticks in
theorem idle (h : Active D t) (hw : 14 < warp t) (poll : PollAt D t i) :
    ¬Stopped σ D t (pos t) i := by
  have path : Main.actions D t = lead D t ++ [fixed Script.exitRecord] := by
    simp only [Main.actions,role,ite_eq_right (show ¬warp t<4 by omega),
      ite_eq_right (show ¬warp t<12 by omega),ite_eq_right (show warp t≠12 by omega),
      ite_eq_right (show warp t≠13 by omega),ite_eq_right (show warp t≠14 by omega),
      lead,List.append_assoc,List.cons_append,List.nil_append]
  exact suffix path ((ticks 0).opened _ h) (Tagged.clear (Off.one .exit)) poll


include ticks in
theorem drained (h : Active D t) (hw : warp t = 13) (poll : PollAt D t i) :
    ¬Stopped σ D t (pos t) i := by
  have all : Main.actions D t =
      (loadBook D t).pre ++ (loadBook D t).page (loadBook D t).count ++
        [fixed Script.exitRecord] := by
    simp only [Main.actions,role,hw,show ¬13<4 by decide,show ¬13<12 by decide,
      show ¬(13:Nat)=12 by decide,↓reduceIte,loadBook,Book.page,Book.span,lead,
      Load.program,Load.actions,List.append_assoc,List.cons_append,List.nil_append]
  have path : Main.actions D t =
      through (loadBook D t) (work D t) (loadingEnd D (work D t) t) ++
        (Load.waits t (work D t-1) ++ [fixed Script.exitRecord]) := by
    have count : (loadBook D t).count = work D t+1 := by
      change work D t-1+2 = _
      have := h.tiles.1
      omega
    rw [all,count,next_page,stripLast h,through,loadingEnd,ite_eq_left rfl]
    simp only [List.append_assoc]
  refine suffix path ?_ ?_ poll
  · rw [through_length]
    exact (ticks (8*work D t)).loading h hw le_rfl
  rw [through_length]
  exact Tagged.append ((ticks (8*(work D t+1))).drain h hw) (Tagged.clear (Off.one .exit))


include ticks in
theorem emitted (h : Active D t) (hw : warp t = 12) (mid : inside D t i) (poll : PollAt D t i) :
    ¬Stopped σ D t (pos t) i := by
  have lt := mid.1 hw
  by_cases even : block t%2 = 0
  · exact (ticks _).lastIssuer h ⟨hw,even⟩ (Nat.sub_add_cancel h.tiles.1) lt poll
  have paid := (ticks _).voted h hw even le_rfl
  rw [← vote_length D even,show (oddBook D t).count = work D t+1 by
    change work D t-1+2 = _; have := h.tiles.1; omega] at lt
  exact paid i lt

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.emitted
#print axioms Lachesis.Backward.Main.Forward.drained
