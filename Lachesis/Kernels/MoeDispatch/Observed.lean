import Kernels.MoeDispatch.Launch.Exit
import Kernels.AllReduce.Observed

/-! # Looking up observed and earlier records in a walk -/

namespace Lachesis.Dispatch.History.Prefix
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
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

end Lachesis.Dispatch.History.Prefix
