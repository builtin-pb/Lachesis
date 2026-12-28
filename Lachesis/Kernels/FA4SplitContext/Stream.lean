import Kernels.FA4SplitContext.History
import Kernels.MegaMoeEightGpus.OrderCause

/-! # The ordering supplied by the host stream

Every thread of either consumer starts with the front end's inserted wait.
This also holds for an issued prefix and for the completed part of a stall.
The wait precedes the issue of a copy that reads a partial. In particular
the order does not depend on the position of C205 in the code.
-/

namespace Lachesis.FA4SplitContext.History
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)

theorem prereq {u t : S.Thread} (lt : u.1.val < t.1.val) : H.X.Prereq u t := by
  rw [Prereq, H.launch, H.launch]
  have n : S.launches.length = 3 := by rw [H.launches]; rfl
  have cases : t.1.val = 1 ∧ u.1.val = 0 ∨ t.1.val = 2 ∧ (u.1.val = 0 ∨ u.1.val = 1) := by omega
  change u.1.val ∈ S.host.prereqs t.1.val
  rcases cases with ⟨ht,hu⟩ | ⟨ht,hu|hu⟩ <;>
    simp [Launches.host,H.launches,ht,hu,H.contract.stream.2.1,H.contract.stream.2.2]

include H in
theorem entry {t : S.Thread} (ht : 0 < t.1.val) :
    (S.prog.env t).code[(S.prog.env t).start.pc]? = some (none,.asyncWait .start) := by
  have n : S.launches.length = 3 := by rw [H.launches]; rfl
  have e : S.launches[t.1].prereqs ≠ [] := by
    have pred : (S.launches[t.1.val]?).elim [] (·.prereqs) ≠ [] := by
      rcases (show t.1.val = 1 ∨ t.1.val = 2 by omega) with h|h <;>
        simp [H.launches,h,H.contract.stream.2.1,H.contract.stream.2.2]
    rwa [List.getElem?_eq_getElem t.1.isLt, Option.elim_some] at pred
  rw [Launches.env_own t]
  let E := Launches.late S.launches[t.1] ((Launches.own S.launches[t.1]).env t.2)
  change E.code[E.entry]? = _
  unfold E Launches.late
  rw [if_neg (show ¬(S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = true by
    rw [Bool.and_eq_true, List.isEmpty_iff]; exact fun h => e h.1)]
  simp [startAfter]

variable {x y w : H.E} {u t : S.Thread}

private theorem start_record {L : Type} {e : Env Reg L} {s z : TState Reg} {r}
    (first : e.code[s.pc]? = some (none,.asyncWait .start)) (h : Next e s r z) :
    r = ⟨[[.asyncWait .start]],[]⟩ := by
  have ok : Valid e s ⟨[[.asyncWait .start]],[]⟩ s.adv := by
    unfold Valid
    rw [first]
    exact ⟨.all .leftover, .all 0, rfl⟩
  rcases h with step | fail
  · unfold Valid at step
    rw [first] at step
    obtain ⟨_,_,eq⟩ := step
    change some (⟨[[.asyncWait .start]],[]⟩, s.adv) = some (r,z) at eq
    exact (Prod.mk.inj (Option.some.inj eq)).1.symm
  · cases fail with
    | error _ _ stuck | unset _ stuck => exact (stuck _ _ ok).elim

theorem after_entry {q k v} (ht : 0 < t.1.val) (ev : H.X.ev y = .own t q k v)
    (ne : v ≠ .asyncWait .start ∨ ∃ n r, q = (t,n) ∧ (H.runs t)[n]? = some r ∧ r.unit ≠ []) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ H.X.po w y := by
  obtain ⟨i,j,rfl,at_⟩ := H.own ev
  obtain ⟨z,hz⟩ := H.issued.1 t
  have first : (H.runs t)[0]? = some ⟨[[.asyncWait .start]],[]⟩ := by
    cases eq : H.runs t with
    | nil => simp [ownAt,eq] at at_
    | cons r rs =>
      rw [eq] at hz
      obtain ⟨b,step,_⟩ := hz
      exact congrArg some (start_record (H.entry ht) step)
  have lt : 0 < i := by
    by_contra! hi
    obtain rfl : i = 0 := by omega
    rcases ne with ne | ⟨n,r,eq,rec,unit⟩
    · cases k <;> cases j <;> simp [ownAt, first] at at_
      exact ne at_.symm
    · cases eq
      rw [first] at rec
      cases rec
      exact unit rfl
  have line : ownAt H.runs t 0 0 0 = some (.asyncWait .start) := by simp [ownAt,first]
  obtain ⟨w,hw⟩ := H.earlier ev (.inl lt) line
  exact ⟨w,hw,H.po hw ev (.inl lt)⟩

theorem started {q k v} (ht : 0 < t.1.val) (ev : H.X.ev y = .own t q k v)
    (ne : v ≠ .asyncWait .start) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ H.X.po w y :=
  H.after_entry ht ev (.inl ne)

theorem stream {q k v} (lt : u.1.val < t.1.val) (prev : H.X.thOf x = some u)
    (ev : H.X.ev w = .own t q k v) (ne : v ≠ .asyncWait .start)
    (edge : y = w ∨ H.X.issueOf y = some w) (plain : H.X.Plain y)
    (nt : H.X.proxy y ≠ .tensormap) (diff : x ≠ y) : H.X.Cause x y := by
  obtain ⟨z,hz,po⟩ := H.started (Nat.zero_le _ |>.trans_lt lt) ev ne
  have st : H.X.IsStart z := ⟨_,_,_,hz⟩
  have grid : H.X.AfterGrid x z :=
    ⟨u,prev,t,by simp [thOf,hz],.inl ⟨st,H.prereq lt⟩⟩
  have later : H.X.Later z y := by
    rcases edge with rfl|h
    · exact .inl po
    · exact .inr ⟨w,h,po⟩
  exact .inl ((Come.of grid st).later later plain nt diff)

end Lachesis.FA4SplitContext.History

#print axioms Lachesis.FA4SplitContext.History.stream
