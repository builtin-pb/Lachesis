import Kernels.SparseAttention.CancelCursor
import Kernels.SparseAttention.Gate

/-! # Which checks suffice to follow a plan

A warp has one list of meetings. A vote fixes only the site, not the
argument. The list is allowed to depend on the votes at earlier meeting
numbers in the issued records. Each branch is checked against that
list with no premise about the success of a future rendezvous. -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

structure Call where
  pc : Nat
  arg : Option Nat

def agrees (v : Option Call) (_ : Fin 32) (o : Offer) : Prop :=
  ∃ d, v = some d ∧ o.site = d.pc ∧ ∀ arg, d.arg = some arg → o.arg = arg

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m n p q lo : Nat} {r : Rec} {x : Tree.Item} {a : Action}
    {next : Told → Pick → Tree} {cs : List Call}

/-- The lower bound remembers where a previous action was found,
notably the warp rendezvous publishing the handle. -/
structure AtStep (H : History k d) (t : Thread k) (lo m p : Nat) (a : Action)
    (j : Nat) (x : Tree.Item) : Prop where
  le : lo ≤ j
  past : H.Past t j
  receipts : ((H.runs t).take j).countP (receipt t.1) = p
  hr : (H.runs t)[j]? = some x.recd
  node : x.AtNode m a x.recd

inductive Guide (H : History k d) (t : Thread k) : Nat → Nat → Nat → List Call → Tree → Prop
  | done {lo m p : Nat} : Guide H t lo m p [] .done
  | step {lo m p : Nat} {cs : List Call} {a : Action} {next : Told → Pick → Tree}
      (give : ∀ ⦃j x⦄, H.AtStep t lo m p a j x →
        (a.meets ≠ 0 → ∃ l o ins, MeetR x.recd l o ins) ∧
          ∀ o ins, MeetR x.recd (.meet t.1 (wp t) full m) o ins → agrees cs.head? (env k d t).lane o)
      (check : ∀ ⦃j x⦄, H.AtStep t lo m p a j x → H.Here t j →
        (a.meets ≠ 0 → H.PastOffers t m (agrees cs.head?)) → x.Good)
      (rest : ∀ ⦃j x⦄, H.AtStep t lo m p a j x → H.Here t j → x.Good →
        Guide H t (j+1) (m+a.meets) (p + if receipt t.1 x.recd then 1 else 0)
          (cs.drop a.meets) (next x.told x.pick)) :
      Guide H t lo m p cs (.ask a next)

theorem AtStep.advance (at_ : H.AtStep t lo m p a j x) :
    ((H.runs t).take (j+1)).countP (receipt t.1) =
      p + if receipt t.1 x.recd then 1 else 0 := by
  rw [receipt_step at_.hr,at_.receipts]

theorem Guide.ask (g : H.Guide t lo m p cs (.ask a next))
    (h : H.AtStep t lo m p a j x) :
    (a.meets ≠ 0 → ∃ l o ins, MeetR x.recd l o ins) ∧
    (∀ o ins, MeetR x.recd (.meet t.1 (wp t) full m) o ins → agrees cs.head? (env k d t).lane o) ∧
    (H.Here t j → (a.meets ≠ 0 → H.PastOffers t m (agrees cs.head?)) → x.Good) ∧
    (H.Here t j → x.Good → H.Guide t (j+1) (m+a.meets)
      (p + if receipt t.1 x.recd then 1 else 0) (cs.drop a.meets) (next x.told x.pick)) := by
  cases g with
  | step give check rest => exact ⟨(give h).1,(give h).2,check h,rest h⟩

theorem Cursor.finished (h : H.Cursor t i m .done) (hr : (H.runs t)[i]? = some r) :
    r = ⟨[],[]⟩ ∧ H.Cursor t (i+1) m .done := by
  obtain ⟨cm,fuel,sim⟩ := h
  cases fuel with
  | zero => exact sim.elim
  | succ fuel =>
    rcases (H.st_tape t).next hr with hv|hf
    · rcases sim with ⟨_,ne⟩|⟨_,skip,_⟩|⟨_,step⟩
      · exact (ne _ _ hv).elim
      · cases skip
      specialize step _ _ hv trivial
      rw [cm] at step
      rcases step with ⟨tag,q,does,sim⟩|⟨_,_,_,_,eq,_⟩
      · cases tag with
        | none =>
          obtain ⟨eq,mt,rfl⟩ := does
          exact ⟨eq,mt,_,sim⟩
        | some x => obtain ⟨_,_,eq,_⟩ := does; cases eq
      · cases eq
    · rcases sim with ⟨⟨_,ex⟩,_⟩|⟨_,skip,_⟩|⟨⟨z,y,can⟩,_⟩
      · exact (hf.noStep.1 ex).elim
      · cases skip
      · exact (hf.noStep.2 _ _ can).elim

theorem Cursor.done_empty (h : H.Cursor t i m .done) (le : i ≤ n)
    (hr : (H.runs t)[n]? = some r) : r = ⟨[],[]⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have at_n : H.Cursor t n m .done := by
    clear hr
    induction n,le using Nat.le_induction with
    | base => exact h
    | succ n le ih =>
      exact ((ih (by omega)).finished (List.getElem?_eq_getElem (by omega))).2
  exact (at_n.finished hr).1

end Lachesis.SparseAttention.History
