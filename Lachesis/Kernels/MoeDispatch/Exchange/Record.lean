import Kernels.MoeDispatch.Launch.Grid
import Kernels.MoeDispatch.Prefix
import Kernels.AllReduce.Ring.Thread

/-! # Events in the one-component stages of the two exchanges -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow}
    {i j k m : Nat} {e w : H.E} {x y : Ev Location}

def AtStep (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) : Prop :=
  ∃ x, H.X.ev e = .own t (t,i) k x

theorem AtStep.action (h : AtStep H t i k e) (pa : P.Aligned)
    (word : (P.recd i).own[k]? = some [x]) : H.X.ev e = .own t (t,i) k x := by
  obtain ⟨y,ev⟩ := h
  obtain ⟨l,eq⟩ := P.own pa ev
  rw [word] at eq
  cases l <;> simp at eq
  rwa [eq]

theorem AtStep.once (h : AtStep H t i k e) (h' : AtStep H t i k w)
    (pa : P.Aligned) (word : (P.recd i).own[k]? = some [x]) : e = w := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have key {a} (ha : AtStep H t i k a) : name a = .own t i k 0 := by
    obtain ⟨_,ev⟩ := ha
    obtain ⟨n,l,eq,at_,hit⟩ := Prog.own_name hn ev
    obtain rfl : i = n := (Prod.mk.inj eq).2
    rw [ownAt,P.agree _ (pa.seen ev),Option.bind_some,word] at hit
    cases l
    · exact at_
    · simp at hit
  exact inj ((key h).trans (key h').symm)

theorem previous (pa : P.Aligned)
    (he : H.X.ev e = .own t (t,j) m y) (lt : i < j)
    (word : (P.recd i).own[k]? = some [x]) :
    ∃ w, H.X.ev w = .own t (t,i) k x ∧ H.X.po w e :=
  H.earlier_po he lt (j := 0) (by rw [ownAt,P.agree _ (lt.trans (pa.seen he)),Option.bind_some,word]; rfl)

theorem past (pa : P.Aligned)
    (he : H.X.ev e = .own t (t,j) m y) (lt : i < j)
    (grid : P.recd i = ⟨[[.asyncWait .grid]],[]⟩) : H.PastGrid e :=
  H.past_own he lt (n := 0) (j := 0) (by rw [ownAt,P.agree _ (lt.trans (pa.seen he)),grid]; rfl)

end Lachesis.Dispatch.Exchange

namespace Lachesis.Dispatch.History.Prefix
open Front Exec Lachesis.Flow

/-- If an exit has occurred, even the unobserved extension of the walk
cannot step past it. The walk may stop short of the end of the text. -/
theorem exit_lower {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {g : H.E} {i k : Nat}
    (ha : P.Aligned) (he : H.X.ev g = .own t (t,i) k .exit)
    {l pc m b rs} (w : P.toTrack.Walk 0 l pc m b rs) : l ≤ i+1 := by
  by_contra! lt
  have hi := ha.seen he
  obtain ⟨p,eq,hr,_⟩ := H.exit_pos he
  obtain rfl : i = p := (Prod.mk.inj eq).2
  have h := Option.some.inj (((P.agree _ hi).symm).trans hr)
  have live := (w.path.at_step (k := i+1) (Nat.zero_le _) lt).1
  rcases P.next i (P.running _ hi) with valid|fail
  · exact live ((valid.rare (k := 0) (st := [.exit]) (by rw [h]; rfl)).1 (by simp))
  · rw [h] at fail
    rcases fail.record with h|⟨_,q,_,_,h⟩
    · cases h
    · have last := congrArg (fun a => a.own.getLast?) h
      simp [StepOut.fail] at last

end Lachesis.Dispatch.History.Prefix
