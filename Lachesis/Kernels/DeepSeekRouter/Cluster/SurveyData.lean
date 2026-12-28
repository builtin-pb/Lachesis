import Kernels.DeepSeekRouter.Cluster.MapEvents

/-! # Register frame at the tile loop and the loose continuation -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {S : Launches} {allow : Record → Prop}

def totals (t : S.Thread) (k : KLaunch) (d : Contribution) (h : Nat → Nat) : Regs :=
  (574,partialSum h 8)::(573,partialSum h (rank t))::d.retained t k

def scanIn (t : S.Thread) (k : KLaunch) (d : Contribution) (h : Nat → Nat) : Regs :=
  [(776,rounded k (partialSum h 8)),(771,0)] ++ totals t k d h

def tileRegs (t : S.Thread) (k : KLaunch) (d : Contribution) (h : Nat → Nat)
    (a n : Nat) : Regs :=
  [(843,a),(837,n),(809,0)] ++ scanIn t k d h

def Sheet.regs (s : Sheet) (t : S.Thread) (k : KLaunch) (d : Contribution) : Regs :=
  tileRegs t k d (s.hist k) (s.start t k) s.total

theorem saved (t : S.Thread) (k : KLaunch) (d : Contribution) (h : Nat → Nat) (a n : Nat) :
    ∀ x ∈ tileRegs t k d h a n, x.1 < 851 := by
  have all : (tileRegs t k d h a n).all (fun x => decide (x.1 < 851)) = true := by
    unfold tileRegs scanIn totals Contribution.retained
    split <;> rfl
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp all x hx)

structure Meetings (t : S.Thread) (allow : Record → Prop) : Prop
    extends Gates (S := S) t allow where
  scans : ScanOffers (S := S) t allow
  election : allow (Dispatch.ballot (S := S) t 11 1571 0 (offers 1571 0))

def LooseLoop (t : S.Thread) (T : Track (S.prog.env t) (Follows (S := S) t.1 allow))
    (k : KLaunch) (d : Contribution) (s : Sheet) (cap : Nat) : Prop :=
  (∀ q, tileAt t k d ≤ q → q < cap → GlobalOrFail (S.prog.env t) (T.recd q)) ∨
  ∃ (j : Nat) (ys : Events) (z : Suffix), tileAt t k d ≤ j ∧ j ≤ cap ∧
    T.Path (tileAt t k d) j ys ∧ (∀ y ∈ ys, GlobalOrFail (S.prog.env t) y.2) ∧
    z.Good t k d allow ∧
    T.Walk j (endAt t k d j) (S.prog.env t).code.length (counterMeet t + 3) []
      (z.events t k d s j)

end Lachesis.Router.Cluster
