import Kernels.SparseAttention.GuideMeet
import Kernels.SparseAttention.HandleResult

/-! # Common calls through CTA barrier zero -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m p pc : Nat} {q : Tree} {cs : List Call}

/-- The read is after this particular performed release/acquire pair. -/
theorem Ready.receive (hw : wp t = 2) (more : H.Ready t 4 0 cs q) :
    H.Ready t 3 0 (.fixed 119 0::cs)
      (Tree.barWarp t 119 (Tree.fixed 4 [handle t.1] (fun _ => 0) q)) := by
  refine meeting rfl meeting_offer ⟨_,rfl,rfl,fun _ e => Option.some.inj e⟩ ?_ ?_
  · intro lo j x h here off
    exact clean_call (fixed_offers off) h.hr h.node here (fun _ _ => rfl) (fun _ _ => rfl)
  intro lo i x h here good
  refine .step ?_ ?_ ?_
  · intro j y hy
    have e : y.recd = ⟨[[.acc ⟨handle t.1,.read .weak .ret (y.told.own 0)⟩]],[]⟩ :=
      hy.node.2.2.2
    refine ⟨fun h => (h rfl).elim,?_⟩
    rw [e]
    rintro _ _ ⟨_|_,_|_,eq⟩ <;> simp at eq
  · intro j y hy full _
    have e : y.recd = ⟨[[.acc ⟨handle t.1,.read .weak .ret (y.told.own 0)⟩]],[]⟩ :=
      hy.node.2.2.2
    have val := received hw h.hr h.node.2.2.2 good hy.le full (hy.hr.trans (congrArg some e))
    refine ⟨by rw [e]; rfl,?_⟩
    rw [hy.node.2.1]
    intro l hl
    obtain rfl : l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
    unfold values
    rw [val]; rfl
  · intro j y hy _ _
    have e : y.recd = ⟨[[.acc ⟨handle t.1,.read .weak .ret (y.told.own 0)⟩]],[]⟩ :=
      hy.node.2.2.2
    have hno : receipt t.1 y.recd = false := by
      rw [e]
      simp only [receipt,beq_eq_false_iff_ne]
      intro eq
      have len := congrArg List.length eq
      simp [handle,smBytesAt] at len
    rw [hno]
    exact more _

def grantCalls : List Call :=
  [.fixed 118 (Nat.pair 512 (adr 229648)),.fixed 119 0,.fixed 124 0]

theorem Ready.reserve (hw : wp t = 2) (more : H.Ready t 5 0 cs q) :
    H.Ready t 2 0 (grantCalls ++ cs) (Tree.reserve t q) := by
  have next : H.Ready t 4 0 (.fixed 124 0::cs) (Tree.relinquish t 124 q) := by
    refine uniform (fun _ heard => arg_agrees heard (fun _ _ e => congrArg Offer.arg e)) ?_ more
    intro u v
    split <;> rfl
  refine meeting (pc := 118) (arg := Nat.pair 512 (adr 229648)) rfl ?_
    ⟨_,rfl,rfl,fun _ e => Option.some.inj e⟩ ?_ ?_
  · intro x h
    rw [h.2.2.2.1]
    exact ⟨0,0,Tree.meetRecord_offer ..⟩
  · intro lo j x h here _
    exact H.grant_ok hw h.hr h.node here
  · intro _ _ _ _ _ _
    exact next.receive hw _

theorem Ready.publish {words : List (Nat × MbCount)} (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed pc 0::cs) (Tree.publish t pc words q) := by
  apply elect
  split
  · induction words with
    | nil => exact more.fence
    | cons w words ih => exact record (fun _ => ⟨by simp,rfl,rfl⟩) ih
  · exact more

def introCalls (w : Nat) : List Call :=
  .fixed 4 w :: .fixed 7 (w/4) ::
    (if w = 2 then grantCalls else if w = 1 then [.fixed 54 0] else
      if w = 0 then [.fixed 17 0] else []) ++ [.fixed 125 0]

theorem Ready.prologue (more : H.Ready t (initialMeetings t) 0 cs q) :
    H.Ready t 0 0 (introCalls (wp t) ++ cs) (Tree.prologue t q) := by
  have group : wp t / 4 = t.2.val / 128 := by unfold wp; rw [Nat.div_div_eq_div_mul]
  rw [Tree.prologue,Nat.mod_eq_of_lt ((H.setup.warp t).trans (by decide)),
    Nat.mod_eq_of_lt (show t.2.val/128 < 2^32 by have := H.setup.thread t; omega),
    introCalls,group,List.cons_append,List.cons_append]
  apply shfl
  apply shfl
  unfold Tree.prepare
  unfold initialMeetings at more
  rcases (show wp t = 2 ∨ wp t = 1 ∨ wp t = 0 ∨ 3 ≤ wp t by omega) with hw|hw|hw|hw
  · rw [if_pos hw] at more
    rw [if_pos hw,if_pos hw]
    exact reserve hw (bar (pc := 125) (b := .start) more)
  · simp only [hw,↓reduceIte,show 1 ≠ (2 : Nat) by decide,show 1 < (2 : Nat) by decide] at more ⊢
    exact publish (bar (pc := 125) (b := .start) more)
  · simp only [hw,↓reduceIte,show 0 ≠ (2 : Nat) by decide,show 0 ≠ (1 : Nat) by decide,
      show 0 < (2 : Nat) by decide] at more ⊢
    exact publish (bar (pc := 125) (b := .start) more)
  · simp only [if_neg (by omega : wp t ≠ 2),if_neg (by omega : wp t ≠ 1),
      if_neg (by omega : wp t ≠ 0),if_neg (by omega : ¬ wp t < 2)] at more ⊢
    exact bar (pc := 125) (b := .start) more

end Lachesis.SparseAttention.History
