import Proofs.Snapshot.Fp4Gemm.StallHand

/-! # A thread stopped at the allocation lacks a thread stopped earlier

The even CTA's lane 0 finds both allocators as the launch left them, so its grant has room, and it finds the byte 0; the odd
one's waits for the byte to be set, and the even one's perhaps for it to be emptied again. The last wait of each lane counts its
warp and lane 0's second arrival. In the timetable's `tick` each comes after what it waits for. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {a i j k st m n : Nat} {r : StepOut Loc} {c : Slot} {p : Spot} {e : {e // C.D e}}

/-- What a stopped thread lacks: a thread stopped at an earlier time. -/
def Lacks (C : Stall (ℓ.prog program)) (wins : Thread ℓ → Bool) (t : Thread ℓ) (p : Spot) (a : Nat) : Prop :=
  ∃ t', ∃ b ∈ tapes wins t', ∃ k', C.Behind (tapes wins) t' b.spot k' ∧ time t' b.spot k' < time t p a

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

omit T in
/-- What a thread stopped at a call that meets waits for: its warp, or the access at its stage. -/
theorem held_at (wait : C.At t (live t) a) (row : (C.runs t)[live t]? = some r) {x : Nat} {ord : Bool} {mt : Meet} {rest : List (List (Ev Loc))}
    (own : r.own = syncEvs ((ℓ.prog program).env t) ((v.run t).st (live t)) x ord mt ++ rest) : C.Joining t (live t) ∨ ∃ b k j y,
      C.X.WaitsAt C.D b ∧ C.name b = .own t (live t) a j ∧ a = k+2 ∧ (rest[k]?).bind (·[j]?) = some (.acc y) ∧ y.op.blocks := by
  rw [H.actual] at own
  refine (C.met H.whole wait.waiting row own).imp_right fun ⟨_,b,k,j,y,pause,pos,part,test⟩ => ?_
  obtain rfl := wait.one ⟨b,j,pause,pos⟩
  exact ⟨b,k,j,y,pause,pos,rfl,part,test⟩

/-- A lane of the warp that has not arrived is stopped earlier. -/
theorem lacks_lane (hc : (tape t (wins t))[live t]? = some c) (meets : c.meets) (cta : s.1.val = t.1.val) (warp : s.2.val/32 = t.2.val/32)
    (late : ¬Early C.X C.D s (.meet t.1 (t.2.val/32) (C.clock t (live t)))) (a : Nat) : Lacks C wins t c.spot a := by
  obtain ⟨wait,b,hb,lt⟩ := H.lane_late hc meets cta warp (fun s _ _ m hm a ha _ => T.good s m a hm ha) late
  obtain ⟨b₀,k,j,h⟩ := wait
  obtain ⟨_,kinds,pairs⟩ := role_eq (t := s) (t' := t) cta warp
  exact ⟨s,b,List.mem_of_getElem? hb,k,⟨_,k,b,⟨b₀,j,h⟩,hb,.inr ⟨rfl,le_rfl⟩⟩,
    time_later (.inl kinds) (List.mem_of_getElem? hb) (List.mem_of_getElem? hc) pairs lt k a⟩

/-- A stage of a step that a thread has not done keeps it there or before. -/
theorem late_at (made : Made s (wins s) p) (more : ∀ x, waitsMore (callAt s p x))
    (does : ∀ m r, Row T s p m r → ((v.run s).st (m+1)).fault = false → ∃ x, (r.own[k]?).bind (·[0]?) = some x)
    (no : ∀ m r, Row T s p m r → ¬∃ e, v.name e = .own s m k 0) : ∃ b ∈ tapes wins s, b.spot = p ∧ C.Behind (tapes wins) s b.spot k := by
  obtain ⟨b,mem,op,rfl⟩ := made
  obtain ⟨m,hb⟩ := List.mem_iff_getElem?.mp mem
  have R {r} (le : m ≤ live s) (row : (C.runs s)[m]? = some r) : Row T s b.spot m r := ⟨le,row,⟨b,hb,op,rfl⟩,T.took le row hb op⟩
  exact ⟨b,mem,rfl,H.late T hb (fun le r row ok => does m r (R le row) ok) (fun e r row blocks => (heads (more _) (R e.le row).run (H.clean e.le) blocks).1)
    fun le ⟨e,he⟩ => no m _ (R le (List.getElem?_eq_getElem (v.index.record (e := e) (by rw [he]; rfl)))) ⟨e,he⟩⟩

/-- The lanes of a warp come to a place after the same number of meetings. -/
theorem clock_same {c' : Slot} (hc : (tape t (wins t))[i]? = some c) (le : i ≤ live t) (hc' : (tape s (wins s))[m]? = some c') (le' : m ≤ live s)
    (meets : c.meets) (spot : c'.spot = c.spot) (cta : s.1.val = t.1.val) (warp : s.2.val/32 = t.2.val/32) : C.clock t i = C.clock s m := by
  rw [H.clock le (List.getElem?_eq_some_iff.mp hc).1.le (T.prior le),H.clock le' (List.getElem?_eq_some_iff.mp hc').1.le (T.prior le')]
  obtain ⟨d,hd,spot',_⟩ := same_beats (win' := wins s) H.reckoned H.host cta.symm warp.symm _ _ (tally_at hc meets)
  obtain ⟨m',hm',tal,_⟩ := tally_find hd
  rw [← tal,(sorted_index (tape_sorted s (wins s)) hm' hc').2.mp (spot'.symm.trans spot.symm)]

/-- The last wait of an allocation lacks a lane, or lane 0's second arrival. -/
theorem counted (hc : (tape t (wins t))[live t]? = some c) (meets : c.meets) {b : C.E} (pause : C.X.WaitsAt C.D b) {w : Val}
    (ev : C.X.ev b = .own t (t,live t) st (.acc ⟨[((ℓ.prog program).env t).meet ((v.run t).st (live t)).meets],.read .weak (.wait (.reached 33)) w⟩)) (a : Nat) :
    Lacks C wins t c.spot a ∨ ¬Extra C.X C.D (.meet t.1 (t.2.val/32) (C.clock t (live t))) := by
  by_cases all : ∀ s : Thread ℓ, s.1 = t.1 → s.2.val/32 = t.2.val/32 → Early C.X C.D s (.meet t.1 (t.2.val/32) (C.clock t (live t)))
  · refine .inr fun extra => ?_
    rw [Warp.env_meet,H.actual] at ev
    exact Exec.AnswersLast.not_blocked (Warp.answer H.whole C.run C.events C.stuck C.restricted C.admitted ev all (.inr ⟨rfl,extra⟩)) (C.denied b pause)
  · push Not at all
    obtain ⟨s,cta,warp,late⟩ := all
    exact .inl (H.lacks_lane T hc meets (congrArg Fin.val cta) warp late a)

/-- A second arrival of lane 0. -/
theorem extra_of (hc : (tape t (wins t))[live t]? = some c) (meets : c.meets) (R : Row T s c.spot m r) (cta : s.1.val = t.1.val) (warp : s.2.val/32 = t.2.val/32)
    (late : 1 < k) {w : Val} (occ : (r.own[k]?).bind (·[0]?) = some (.acc ⟨[((ℓ.prog program).env s).meet ((v.run s).st m).meets],.rmw .weak .rendezvousArrive none w⟩))
    (name : v.name e = .own s m k 0) : Extra C.X C.D (.meet t.1 (t.2.val/32) (C.clock t (live t))) := by
  obtain ⟨c',hc',_,spot⟩ := R.slot
  have ev := v.index.own name R.row occ
  rw [Warp.env_meet,H.actual] at ev
  have : C.clock t (live t) = ((C.tape s).st m).meets := H.clock_same T hc le_rfl hc' R.le meets spot cta warp
  rw [this,← cta,← warp]
  exact ⟨e.1,s,_,k,_,_,e.2,late,C.restricted.own_iff.mp ev⟩

end Halt
end Lachesis.Fp4
