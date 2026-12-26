import Kernels.TopkMask.Failures
import Kernels.TopkMask.Weight

/-! # Locating an action between barriers in the admitted graph

Silent instructions can introduce gaps between positions in the
script. The cover of the earlier stages rules out any extra meeting
in a gap, including before the first action. -/

namespace Lachesis.TopkMask.History
open Front Classical

variable {S : Launches} (H : History S)

theorem aligned (clean : ¬H.X.Failed) : Lane.Aligned H Sites.sites where
  locate := by
    intro e t i k x he hx
    obtain ⟨T⟩ := H.trace t
    exact T.meeting he hx
  clean := fun he => clean ⟨_,_,_,_,he⟩
  uniform := Sites.same

private theorem silent_gap {rs : List Record} {a b : Nat} (hab : a ≤ b)
    (hl : b ≤ rs.length) (no : ∀ i, a ≤ i → i < b → ∀ r, rs[i]? = some r → ¬ Lane.exchanges r) :
    Lane.count rs b = Lane.count rs a := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    have hr := List.getElem?_eq_getElem (show b < rs.length by omega)
    rw [Lane.count_succ hr,ite_eq_right (no b h (by omega) _ hr), Nat.add_zero]
    exact ih (by omega) (fun i hi hj => no i hi (by omega))

namespace Trace
variable {H} {t : S.Thread} (T : H.Trace t)
  {e : H.E} {j k : Nat} {x : Ev (Option Nat × Loc)}

theorem counted (hj : j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos j) k x) :
    Lane.count (H.runs t) (T.path.pos j) = weight (T.seq.full.take j) := by
  obtain ⟨_,_,eq,ho⟩ := H.own he
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp ho
  have len : T.path.pos j < (H.runs t).length := by
    rw [show T.path.pos j = _ from congrArg Prod.snd eq]
    exact (List.getElem?_eq_some_iff.mp hr).1
  have no (i : Nat) (hi : i < T.path.pos j) (skip : ∀ a < j, T.path.pos a ≠ i) :
      ∀ r, (H.runs t)[i]? = some r → ¬ Lane.exchanges r := by
    rintro u hu ⟨l,o,y,b,c,hm⟩
    have meet : ownAt H.runs t i b c = some (.meet l o y) := by rw [ownAt,hu]; exact hm
    obtain ⟨_,hv⟩ := H.earlier he (.inl hi) meet
    obtain ⟨a,_,_,_,_,_,ea,_⟩ := T.cover hv
    exact skip a (T.path.inc.lt_iff_lt.mp (ea.symm ▸ hi)) ea
  have result (n : Nat) (hn : n ≤ j) :
      Lane.count (H.runs t) (T.path.pos n) = weight (T.seq.full.take n) := by
    have pos := T.path.inc.monotone hn
    induction n with
    | zero =>
      exact silent_gap (a := 0) (Nat.zero_le _) (by omega)
        (fun i _ hi => no i (by omega) (fun a _ => ne_of_gt
          (lt_of_lt_of_le hi (T.path.inc.monotone (Nat.zero_le a)))))
    | succ n ih =>
      have hprev : T.path.pos n + 1 ≤ T.path.pos (n+1) := T.path.inc (Nat.lt_succ_self n)
      have pn : T.path.pos (n+1) ≤ T.path.pos j := T.path.inc.monotone hn
      have lt : n < T.seq.full.length := by
        obtain ⟨post,h⟩ := T.cut.1
        have := T.path.size
        rw [← h,List.length_append]
        omega
      obtain ⟨p,v,hv⟩ : ∃ p v, T.seq.full[n]? = some (p,v) := by
        rw [List.getElem?_eq_getElem lt]
        exact ⟨_,_,rfl⟩
      rw [silent_gap (a := T.path.pos n+1) hprev (by omega) (fun i h hi => no i (by omega)
          (fun a _ eq => by
            have := T.path.inc.lt_iff_lt.mp (show T.path.pos n < T.path.pos a by omega)
            have := T.path.inc.lt_iff_lt.mp (show T.path.pos a < T.path.pos (n+1) by omega)
            omega)),
        Lane.count_succ (T.get (by omega) hv),weight.next hv,ih (by omega) (le_trans (Nat.le_of_lt hprev) pn)]
  exact result j le_rfl

theorem clock (clean : ¬H.X.Failed) (hj : j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos j) k x) :
    H.barIndex t (T.path.pos j) =
      Lane.barriersBefore (Sites.sites t) (weight (T.seq.full.take j)) := by
  rw [(H.aligned clean).before he le_rfl,T.counted hj he]

end Trace
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Trace.clock
