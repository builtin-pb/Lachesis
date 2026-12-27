import Kernels.DeepSeekRouter.Producer.Joined

/-! # A lane's contributions

A table that includes this lane's actual operands validates one
transition through its local queue. This argument only uses replies
and arithmetic words. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {t : S.Thread}

def Agrees (q : Fin 32) (z : Nat × Pair) : Prop :=
  Key.Offered z.2.hi.ins z.2.lo.ins q z.1

theorem Pass.rounds (p : Pass) (q : Fin 32) (u : Quad) (pad : Nat) (hp : pad < 2^64)
    (more : List (Offers × Offers))
    (h : ∀ i < 4, Agrees q ((p.proposals u pad hp).getD i (0,p.a)))
    (tail : LaneRounds q pad (p.after4 u pad hp).entries more) :
    LaneRounds q pad u.entries (p.tables ++ more) := by
  let a := u.next p.a.winner pad hp
  let b := a.next p.b.winner pad hp
  let c := b.next p.c.winner pad hp
  refine ⟨h 0 (by decide),?_⟩
  rw [← Quad.next_entries _ _ _ hp]
  refine ⟨h 1 (by decide),?_⟩
  rw [← Quad.next_entries _ _ _ hp]
  refine ⟨h 2 (by decide),?_⟩
  rw [← Quad.next_entries _ _ _ hp]
  refine ⟨h 3 (by decide),?_⟩
  rw [← Quad.next_entries _ _ _ hp]
  exact tail

def Decision.tables (d : Decision g t) := d.low.tables ++ d.high.tables

set_option maxHeartbeats 2000000 in
theorem Decision.laneRounds (d : Decision g t) (q : Fin 32)
    (h : ∀ i < 12, Agrees q (d.proposal i)) :
    LaneRounds q (Key.reset (groupTag t)) [groupKey t d.groups.sum] d.groups.tables ∧
    LaneRounds q d.members.pad d.members.sorted.entries d.tables := by
  constructor
  · refine ⟨h 0 (by decide),?_⟩
    rw [Key.shift_one]
    refine ⟨h 1 (by decide),?_⟩
    rw [Key.shift_one]
    refine ⟨h 2 (by decide),?_⟩
    rw [Key.shift_one]
    exact ⟨h 3 (by decide),trivial⟩
  · apply d.low.rounds q _ _ d.members.fits
    · intro i hi
      have h' := h (4+i) (by omega)
      rw [d.expert_eq (n:=i) (by omega),ite_eq_left hi] at h'
      exact h'
    · have h' : LaneRounds q d.members.pad d.rest.entries (d.high.tables ++ []) := by
        apply d.high.rounds q _ _ d.members.fits
        · intro i hi
          have h' := h (4+(4+i)) (by omega)
          rw [d.expert_eq (n:=4+i) (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left] at h'
          exact h'
        exact trivial
      rwa [List.append_nil] at h'

theorem Trace.laneRounds (d : Trace g k t) (h : group t = 0) (q : Fin 32)
    (self : ∀ i < 36, (d.told i).ins q = some ⟨site g i,d.offer i⟩) :
    LaneRounds q (Key.reset (groupTag t)) [groupKey t (d.detail h).groups.sum]
        (d.detail h).groups.tables ∧
    LaneRounds q (d.detail h).members.pad (d.detail h).members.sorted.entries (d.detail h).tables := by
  apply Decision.laneRounds
  intro i hi
  obtain ⟨tables,hiword,loword⟩ := d.offered h hi
  have u := self (7+2*i) (by omega)
  have v := self (8+2*i) (by omega)
  rw [hiword] at u
  rw [loword] at v
  have h1 := congrArg Prod.fst tables
  have h2 := congrArg Prod.snd tables
  change (d.told (7+2*i)).ins = _ at h1
  change (d.told (8+2*i)).ins = _ at h2
  rw [h1] at u
  rw [h2] at v
  exact ⟨_,_,u,v,rfl,rfl⟩

theorem Trace.table_eq (d : Trace g k t) (h : group t = 0) :
    (d.detail h).groups.tables = [d.answers 0,d.answers 1,d.answers 2,d.answers 3] ∧
    (d.detail h).tables = [d.answers 4,d.answers 5,d.answers 6,d.answers 7,
      d.answers 8,d.answers 9,d.answers 10,d.answers 11] := by
  rw [(d.offered h (i:=0) (by decide)).1,(d.offered h (i:=1) (by decide)).1,
    (d.offered h (i:=2) (by decide)).1,(d.offered h (i:=3) (by decide)).1,
    (d.offered h (i:=4) (by decide)).1,(d.offered h (i:=5) (by decide)).1,
    (d.offered h (i:=6) (by decide)).1,(d.offered h (i:=7) (by decide)).1,
    (d.offered h (i:=8) (by decide)).1,(d.offered h (i:=9) (by decide)).1,
    (d.offered h (i:=10) (by decide)).1,(d.offered h (i:=11) (by decide)).1]
  exact ⟨rfl,rfl⟩

end Lachesis.Router.Producer
