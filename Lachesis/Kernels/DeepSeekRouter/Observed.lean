import Kernels.DeepSeekRouter.Prefix
import Kernels.AllReduce.Observed

/-! # The explicit exit of a stopped thread

At a live boundary with no valid step every continuation would
record a failure. For an instruction that checks a warp operand
a valid step can itself report failure. Its existence already
suffices for progress, independently of that operand.
Thus a final boundary has reached the exit on the path.
-/

namespace Lachesis.Router
open Front Exec
variable {gate : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {H : History gate S A B} {allow : Record → Prop}

abbrev Actions := List (Nat × Record)

namespace History.Prefix
variable (P : H.Prefix t allow) {n m : Nat} {rs : Actions}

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
end Lachesis.Router

/-! # Looking up observed and earlier records in a walk -/

namespace Lachesis.Router.History.Prefix
open Front Exec
variable {gate : Gate} {S : Launches} {A B : Launched} {H : History gate S A B} {t : S.Thread}
    {allow : Record → Prop} (P : H.Prefix t allow) {a b i j k m n : Nat} {x y : Ev Location} {r : Record} {e : H.E}
    {rs : Actions}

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

end Lachesis.Router.History.Prefix
