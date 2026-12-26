import Kernels.TopkMask.CommonWord
import Kernels.TopkMask.RadixWindow
import Kernels.TopkMask.EdgeClock

/-! # The shared pair between adjacent radix passes

For the original pair, two setup barriers lie between its publication
and the first load. Later pairs cross just the end of the previous
pass. The fourth result is read at the opening of the mask. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u b q o n m : Nat}
  {A : Crew T κ c i} {E R : H.E} {a : Op Empty .thread} {v : Val}

theorem Point.before {x y : Op Empty .thread}
    (p : A.Point j b E (.acc ⟨Lane.sharedWord (A.thread j) o,x⟩))
    (r : A.Point u q R (.acc ⟨Lane.sharedWord (A.thread u) o,y⟩))
    (clean : ¬H.X.Failed) (hj : j < 1024) (hu : u < 1024)
    (lt : b < q) : H.X.Cause E R := by
  obtain ⟨_,_,he,ne,te⟩ := p.location clean hj
  obtain ⟨_,_,hr,_,tr⟩ := r.location clean hu
  exact History.shared_order he hr ((A.launch _ hj).trans (A.launch _ hu).symm)
    ((A.cta _ hj).trans (A.cta _ hu).symm) (by rw [te,tr]; omega) ne

def previous (d : Nat) := if d = 0 then 1 else 4+25*(d-1)+24

private theorem Point.pair (p : A.Point j b E (.acc ⟨Lane.sharedWord (A.thread j) o,a⟩))
    (hj : j < 1024) (write : a.writes) (pair : o = 2048 ∨ o = 2052) :
    j = 0 ∧
      ((b = 1 ∧ Nonempty ((A.body j).SetupAt 348 E (.acc ⟨Lane.sharedWord (A.thread j) o,a⟩))) ∨
       ∃ d, b = 4+25*d+24 ∧ Nonempty ((A.body j).At d 24 578 E
         (.acc ⟨Lane.sharedWord (A.thread j) o,a⟩))) := by
  have lane := A.lane j hj
  cases p with
  | setup h => exact ⟨lane.symm.trans h.initial.2,.inl ⟨rfl,⟨h⟩⟩⟩
  | pivot h => simp [h.no_write] at write
  | digit h =>
    rcases h.access.pair_writer write (by omega) with h'|h'|⟨rfl,rfl,_,leader⟩
    · omega
    · omega
    · exact ⟨lane.symm.trans leader,.inr ⟨_,rfl,⟨h⟩⟩⟩

private theorem pair_unique
    (p : A.Point 0 (previous d) E (.acc ⟨Lane.sharedWord (A.thread 0) o,.write .weak n⟩))
    (r : A.Point j b R (.acc ⟨Lane.sharedWord (A.thread j) o,a⟩))
    (hj : j < 1024) (write : a.writes) (pair : o = 2048 ∨ o = 2052)
    (start : previous d ≤ b) (stop : b ≤ 4+25*d) : E = R := by
  obtain ⟨rfl,other⟩ := r.pair hj write pair
  have leader := (p.pair (by decide) rfl pair).2
  unfold previous at leader start
  rcases leader with ⟨_,⟨s⟩⟩|⟨d₁,_,⟨s⟩⟩ <;>
    rcases other with ⟨_,⟨t⟩⟩|⟨d₂,_,⟨t⟩⟩
  · exact s.same_write t
  · split_ifs at * <;> omega
  · split_ifs at * <;> omega
  · obtain rfl : d₁ = d₂ := by split_ifs at * <;> omega
    exact s.same_write t rfl (by omega)

theorem adjacent (clean : ¬H.X.Failed) (between : A.Between)
    (source : A.Point 0 (previous d) E (.acc ⟨Lane.sharedWord (A.thread 0) o,.write .weak n⟩))
    (target : A.Point j (4+25*d) R (.acc ⟨Lane.sharedWord (A.thread j) o,.read .weak .ret v⟩))
    (hj : j < 1024) (pair : o = 2048 ∨ o = 2052) (bound : n < 2^32)
    (read : Loaded 4 v m) : Transfer H.X n m ∧ v = .num n := by
  have hk := (A.launch 0 (by decide)).trans (A.launch j hj).symm
  have hc := (A.cta 0 (by decide)).trans (A.cta j hj).symm
  have lt : previous d < 4+25*d := by unfold previous; split <;> omega
  obtain ⟨_,_,he,_⟩ := source.location clean (by decide)
  obtain ⟨_,_,hr,_⟩ := target.location clean hj
  refine word_transfer he hr hk hc bound read
    (source.before target clean (by decide) hj lt) ?_
  intro f hw overlap hi ne nr
  rcases between (by decide : 0 < 1024) hj (o := o) (by omega) (by omega) lt
      source target f hw overlap hi ne nr with h|h|⟨u,hu,b,lo,up,op,w,other⟩
  · exact .inl h
  · exact .inr h
  exact (ne (pair_unique source other hu w pair lo up).symm).elim

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.adjacent
