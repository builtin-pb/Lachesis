import Kernels.TopkMask.RadixPositions
import Kernels.TopkMask.RadixBound

/-! # A store to the temporary pair identifies the winning lane

The tests consume the rank and the two scan values. In particular the
proof uses no read from the word the candidates are trying to write.
Two issued candidates need only these three transfers each. -/

namespace Lachesis.TopkMask.Radix
open Front

variable {S : Launches} {t u : S.Thread} {i phase d : Nat} {z y : Record}
  {I : Ids} {E : Type} {G : Exec I E} {s : Nat → Nat → Nat} {m : Nat}

namespace PassData

def neighbor (x : PassData) (j : Nat) :=
  if j = 255 then 0 else loaded x.election.other 0

def offer (x : PassData) (t : S.Thread) :=
  Action.writes .weak (Election.pair t 2056)
    [t.2.2.val, AluOp.apply (.sub 32) [x.rank,x.neighbor t.2.2.val]]

theorem vote_get (x : PassData) (i phase d : Nat) (hu : t.2.2.val < 256)
    (yes : fired x.rank (loaded x.election.self 0) (x.neighbor t.2.2.val)) :
    (x.segment t i phase d 23)[if t.2.2.val = 255 then 1 else 2]? = some (572,x.offer t) := by
  rw [segment]
  dsimp only [Election.votes,offer]
  rw [ite_eq_left hu]
  unfold neighbor at *
  by_cases last : t.2.2.val = 255
  · rw [ite_eq_left last] at yes
    simp only [last,↓reduceIte,Election.offered,yes]
    rfl
  · rw [ite_eq_right last] at yes
    simp only [last,↓reduceIte,Election.offered,yes]
    rfl

private theorem offered_only {r a b : Nat} (h : (572,z) ∈ Election.offered t r a b) :
    fired r a b ∧ z = Action.writes .weak (Election.pair t 2056)
      [t.2.2.val, AluOp.apply (.sub 32) [r,b]] := by
  unfold Election.offered at h
  split at h
  · exact ⟨by assumption,(Prod.mk.inj (List.mem_singleton.mp h)).2⟩
  · cases h

theorem vote_only (x : PassData) (h : (572,z) ∈ x.segment t i phase d 23) :
    t.2.2.val < 256 ∧ fired x.rank (loaded x.election.self 0) (x.neighbor t.2.2.val) ∧
      z = x.offer t := by
  rw [segment] at h
  dsimp only [Election.votes] at h
  split at h
  · refine ⟨by assumption,?_⟩
    have h₁ := (List.mem_cons.mp h).resolve_left (by simp)
    unfold offer neighbor
    split at h₁
    · rename_i last
      rw [ite_eq_left last]
      exact offered_only h₁
    · rename_i last
      rw [ite_eq_right last]
      exact offered_only ((List.mem_cons.mp h₁).resolve_left (by simp))
  · cases h

private theorem offered_position {pc k r a b : Nat}
    (h : (Election.offered t r a b)[k]? = some (pc,z)) : pc = 572 ∧ k = 0 := by
  unfold Election.offered at h
  split at h
  · exact ⟨(Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? h))).1,
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (List.getElem?_eq_some_iff.mp h).1)⟩
  · simp at h

/-- A voted store follows one read at the edge and two in every
other lane. No instruction in this interval can occur twice. -/
theorem vote_position (x : PassData) {k pc : Nat}
    (h : (x.segment t i phase d 23)[k]? = some (pc,z)) :
    t.2.2.val < 256 ∧ ((pc = 563 ∧ k = 0) ∨
      (pc = 566 ∧ k = 1 ∧ t.2.2.val ≠ 255) ∨
      (pc = 572 ∧ k = if t.2.2.val = 255 then 1 else 2)) := by
  rw [segment] at h
  dsimp only [Election.votes] at h
  split at h
  · refine ⟨by assumption,?_⟩
    cases k with
    | zero => exact .inl ⟨(Prod.mk.inj (Option.some.inj h.symm)).1,rfl⟩
    | succ k =>
      right
      split at h
      · rename_i last
        rw [ite_eq_left last]
        rw [List.getElem?_cons_succ] at h
        obtain ⟨pc',rfl⟩ := offered_position h
        exact .inr ⟨pc',rfl⟩
      · rename_i other
        rw [ite_eq_right other]
        cases k with
        | zero => exact .inl ⟨(Prod.mk.inj (Option.some.inj h.symm)).1,rfl,other⟩
        | succ k =>
          rw [List.getElem?_cons_succ,List.getElem?_cons_succ] at h
          obtain ⟨pc',rfl⟩ := offered_position h
          exact .inr ⟨pc',rfl⟩
  · simp at h

theorem vote_unique (x : PassData) {k j pc : Nat}
    (h : (x.segment t i phase d 23)[k]? = some (pc,z))
    (h' : (x.segment t i phase d 23)[j]? = some (pc,y)) : k = j ∧ z = y := by
  have positions := (x.vote_position h).2
  have positions' := (x.vote_position h').2
  have eq : k = j := by omega
  subst j
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj (h.symm.trans h'))).2⟩

def VoteReads (x : PassData) (G : Exec I E) (s : Nat → Nat → Nat) (m j : Nat) : Prop :=
  Transfer G m x.rank ∧ Transfer G (s 8 j) (loaded x.election.self 0) ∧
    (j ≠ 255 → Transfer G (s 8 (j+1)) (loaded x.election.other 0))

variable {x : PassData}

theorem VoteReads.iff {j : Nat} (r : x.VoteReads G s m j) (h : G.Admitted)
    (hu : j < 256) :
    fired x.rank (loaded x.election.self 0) (x.neighbor j) ↔ store s m j := by
  apply candidate_iff h hu r.1 r.2.1
  unfold neighbor
  by_cases edge : j = 255
  · rw [ite_eq_left edge,ite_eq_left edge]
  · rw [ite_eq_right edge,ite_eq_right edge]
    exact r.2.2 edge

theorem VoteReads.issued (r : x.VoteReads G s m t.2.2.val) (h : G.Admitted)
    (hz : (572,z) ∈ x.segment t i phase d 23) : store s m t.2.2.val := by
  obtain ⟨hu,yes,_⟩ := x.vote_only hz
  exact (r.iff h hu).mp yes

end PassData

theorem Scanning.one_writer {x w : PassData} (scan : Scanning G s)
    (h : G.Admitted) (start : ∀ v < 256, s 0 v ≤ maxGlobal)
    (hx : x.VoteReads G s m t.2.2.val) (hz : (572,z) ∈ x.segment t i phase d 23)
    (hw : w.VoteReads G s m u.2.2.val) (hy : (572,y) ∈ w.segment u i phase d 23) :
    t.2.2.val = u.2.2.val :=
  (scan.scan h).exclusive start hx.1.1 (hx.issued h hz) (hw.issued h hy)

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Scanning.one_writer
