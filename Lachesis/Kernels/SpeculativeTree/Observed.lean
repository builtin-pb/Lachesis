import Kernels.SpeculativeTree.Prefix
import Kernels.AllReduce.Observed

/-! # The explicit exit of a stopped thread

At a live boundary with no valid step every continuation would
record a failure. For an instruction that checks a warp operand
a valid step can itself report failure. Its existence already
suffices for progress, independently of that operand.
Thus a final boundary has reached the exit on the path.
-/

namespace Lachesis.SpeculativeTree
open Front Exec
variable {S : Launches} {count : Nat} {calls : Nat → Batch} {t : S.Thread}
    {H : History S programs count calls} {allow : Record → Prop}

namespace History.Prefix
variable (P : H.Prefix t allow) {n m : Nat} {rs : List (Nat × Record)}

theorem upper (walk : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs) : P.cut ≤ n := by
  by_contra! lt
  apply P.running n lt
  rw [Exited,walk.here.pc,List.getElem?_eq_none (by omega)]

def Finishes : Prop :=
  ∃ n rs, P.toTrack.Path 0 n rs ∧ (∃ i, (i,⟨[[.exit]],[]⟩) ∈ rs) ∧
    (¬ Exited (S.prog.env t) (P.state P.cut) →
      (∀ r z, ¬Valid (S.prog.env t) (P.state P.cut) r z) → (P.recd P.cut).fails = false)

theorem advances (walk : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (exit : ∃ i, (i,⟨[[.exit]],[]⟩) ∈ rs)
    (clean : (∀ r z, ¬Valid (S.prog.env t) (P.state P.cut) r z) → ∀ r, (P.cut,r) ∈ rs → r.fails = false) : P.Finishes := by
  refine ⟨_,_,walk.path,exit,?_⟩
  intro live stop
  rcases (P.upper walk).eq_or_lt with he|lt
  · exfalso
    apply live
    rw [he,Exited,walk.here.pc,List.getElem?_eq_none (by omega)]
  rcases (walk.path.at_step (Nat.zero_le _) lt).2 with silent|act
  · rw [silent]; rfl
  · exact clean stop _ act

theorem finishes (walk : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (exit : ∃ i, (i,⟨[[.exit]],[]⟩) ∈ rs)
    (clean : ∀ r, (P.cut,r) ∈ rs → r.fails = false) : P.Finishes :=
  P.advances walk exit (fun _ => clean)

theorem exit (present : H.Present t) (done : Exited (S.prog.env t) (P.state P.cut))
    (h : P.Finishes) : ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨n,rs,path,⟨i,mem⟩,_⟩ := h
  have le : n ≤ P.cut := le_of_not_gt (fun lt => (path.at_step (Nat.zero_le _) lt).1 done)
  obtain ⟨_,lt,eq⟩ := path.record mem
  obtain ⟨e,he⟩ := present (i := i) (k := 0) (j := 0) (x := .exit)
    (by rw [ownAt,P.agree i (lt.trans_le le),eq]; rfl)
  exact ⟨_,_,e,he⟩

end History.Prefix

namespace History
variable (H : History S programs count calls)

def Exits (t : S.Thread) : Prop :=
  ∃ allow, ∀ P : H.Prefix t allow, P.Aligned ∧ P.Finishes

theorem run_exit {z : Flow.State} (present : H.Present t) (h : H.Exits t)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (stop : ∀ r y, ¬Valid (S.prog.env t) z r y) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨gate,paths⟩ := h
  obtain ⟨P,post⟩ := H.prefix_at t gate run.issues
  obtain ⟨align,fin⟩ := paths P
  rw [show (H.runs t).drop P.cut = [] by rw [align.whole present,List.drop_length]] at post
  obtain rfl : z = P.state P.cut := post
  refine P.exit present ?_ fin
  by_contra live
  have err := (P.next P.cut live).resolve_left (stop _ _)
  obtain ⟨_,_,_,_,clean⟩ := fin
  exact Bool.false_ne_true ((clean live stop).symm.trans err.fail)

theorem complete_exit (full : S.prog.Executes H.runs H.X)
    (complete : S.prog.Complete H.runs) (t : S.Thread) (h : H.Exits t) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨_,run,done⟩ := complete.run (complete.not_cancels H.no_cancel) t
  exact H.run_exit (fun _ _ _ _ h => full.own_event h) h run
    (by intro r s; unfold Valid; rw [show (S.prog.env t).code[_]? = none from done]; exact id)

end History

namespace History.Prefix
open Front Exec
variable {S : Launches} {count : Nat} {calls : Nat → Batch} {H : History S programs count calls} {t : S.Thread}
    {allow : Record → Prop} (P : H.Prefix t allow) {a b i j k m n : Nat} {x y : Ev Location} {r : Record} {e : H.E}
    {rs : List (Nat × Record)}

theorem event (hi : i < P.cut) (hr : P.recd i = r) (hx : AllReduce.Record.Has r k x) :
    ∃ j, ownAt H.runs t i k j = some x := by
  obtain ⟨j,hj⟩ := hx
  exact ⟨j,by simp only [ownAt,P.agree i hi,hr,Option.bind_some,hj]⟩

theorem earlier (ha : P.Aligned) (he : H.X.ev e = .own t (t,i) k x)
    (hr : P.recd a = r) (hy : AllReduce.Record.Has r b y) (lt : a < i ∨ a = i ∧ b < k) :
    ∃ u, H.X.ev u = .own t (t,a) b y := by
  have := ha.seen he
  obtain ⟨_,hm⟩ := P.event (by omega : a < P.cut) hr hy
  exact H.earlier he lt hm

theorem record (ha : P.Aligned) (he : H.X.ev e = .own t (t,i) k x)
    (path : P.toTrack.Path a b rs) (lo : a ≤ i) (hi : i < b) :
    (i,P.recd i) ∈ rs ∧ AllReduce.Record.Has (P.recd i) k x := by
  have step : AllReduce.Record.Has (P.recd i) k x := P.own ha he
  exact ⟨(path.at_step lo hi).2.resolve_left step.ne,step⟩

theorem observed (ha : P.Aligned) (he : H.X.ev e = .own t (t,i) k x)
    (path : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs) :
    (i,P.recd i) ∈ rs ∧ AllReduce.Record.Has (P.recd i) k x :=
  P.record ha he path.path (Nat.zero_le _) ((ha.seen he).trans_le (P.upper path))

end History.Prefix

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.complete_exit
