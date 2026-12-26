import Kernels.TopkMask.History
import Kernels.TopkMask.Bar

/-! # A stage with a single event -/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches} (H : History S)

theorem one_event {t : S.Thread} {i k : Nat} {r : Record}
    {e f : H.E} {x y v : Ev (Option Nat × Loc)}
    (hr : (H.runs t)[i]? = some r) (one : r.own[k]? = some [v])
    (he : H.X.ev e = .own t (t,i) k x) (hf : H.X.ev f = .own t (t,i) k y) : e = f := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have pos {a z} (ha : H.X.ev a = .own t (t,i) k z) : name a = .own t i k 0 := by
    obtain ⟨m,j,eq,label,own⟩ := Prog.own_name hn ha
    obtain rfl : m = i := congrArg Prod.snd eq.symm
    rw [ownAt,hr,Option.bind_some,one,Option.bind_some] at own
    cases j
    · exact label
    · simp at own
  exact inj ((pos he).trans (pos hf).symm)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.one_event
