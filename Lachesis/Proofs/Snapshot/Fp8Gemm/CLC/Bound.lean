import Proofs.Snapshot.Fp8Gemm.CLC.History

/-! # One shared work count without equating unfinished lanes -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas}
  {x : Actor} {i : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e : E}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)

theorem acknowledged (full : Total (ℓ.prog program) runs v.name)
    (hx : x ∈ readers) (hi : i ≤ (B x).last)
    (live : (B x).ack i < (runs (T x)).length) :
    ∃ e, returnAt v u x i e := by
  have row := List.getElem?_eq_getElem live
  obtain ⟨b,out⟩ := credit_row v u hx hi row
  rw [out] at row
  obtain ⟨e,pos⟩ := full (.own (T x) ((B x).ack i) 0 0) (by rw [Prog.evAt,ownAt,row]; rfl)
  exact ⟨e,hx,hi,pos⟩

namespace Responses
variable {v u} {d : Flow.Barriers.Mailbox.Stream} (D : Responses v u d)
include D

/-- A lane that has not read its final response may still have work left.
The final response is common to all lanes that have actually read it. -/
theorem agrees (sch : (ℓ.prog program).Scheduled runs) (read : reading v u x i e) :
    i ≤ d.extra ∧ (B x).raw i = d.payload i ∧ (i = (B x).last ↔ i = d.extra) := by
  obtain ⟨hi,eq⟩ := D.correct (read_answer v u sch read)
  refine ⟨hi,eq.symm,?_⟩
  have stop := (v.lane u read.1).failed
  have more := d.more i
  rw [eq] at more
  constructor
  · intro endAt
    rcases hi.eq_or_lt with h|lt
    · exact h
    have yes : ((B x).raw i).testBit 64 := more.mpr lt
    simp only [endAt,stop] at yes
    contradiction
  intro endAt
  by_contra late
  have next := more.mp ((v.lane u read.1).ok i (lt_of_le_of_ne read.2.1 late))
  omega

theorem stopped (sch : (ℓ.prog program).Scheduled runs)
    (full : Total (ℓ.prog program) runs v.name)
    (hx : x ∈ readers) (endAt : Exited ((ℓ.prog program).env (T x))
      ((v.run (T x)).st (runs (T x)).length)) :
    (B x).last = d.extra ∧ ∀ i ≤ d.extra, (B x).raw i = d.payload i := by
  have finish := (v.lane u hx).complete endAt
  have eq (i) (le : i ≤ (B x).last) : (B x).raw i = d.payload i ∧
      (i = (B x).last ↔ i = d.extra) := by
    have live : (B x).ack i < (runs (T x)).length := by
      rcases le.eq_or_lt with rfl|lt
      · exact finish
      exact ((v.lane u hx).strict lt le_rfl).2.trans finish
    obtain ⟨_,post⟩ := acknowledged v u full hx le live
    obtain ⟨_,read⟩ := ack_load v u post
    exact (D.agrees sch read).2
  have equal := (eq _ le_rfl).2.mp rfl
  exact ⟨equal,fun i le => (eq i (le.trans equal.symm.le)).1⟩

end Responses

end Lachesis.Gemm.CLC
