import Proofs.Snapshot.Fp8Gemm.Halt.Entry
import Proofs.Snapshot.Fp8Gemm.Permit.Blocked

/-! # All prior payments of the loader and scheduler -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {n i j k m : Nat} {l : Fin 32} {s : Fin 2}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "B" => fun x => v.book (place h u x)

open Permit (writer)
local notation "F" => fun l => place h u (loader 0 l)

def paidAll (d : Permit.Side) (i : Nat) : Prop :=
  ∀ l, i ≤ (B (writer d l)).last ∧ Permit.post v u d l i < f.stop (writer d l)

theorem recovered {d : Permit.Side} (ready : f.paidAll d (turn s n)) :
    ¬ (Permit.ledger v u).Missing (d,s) n := by
  rintro ⟨l,_,miss⟩
  obtain ⟨hi,past⟩ := ready l
  have row := List.getElem?_eq_getElem (f.record past)
  obtain ⟨b,out⟩ := Permit.posted_row v u hi row
  rw [out] at row
  obtain ⟨e,pos⟩ := f.event past row (k := 0) (m := 0)
    (ev := Permit.receipt d (Permit.location ℓ u (d,s)) b) rfl
  exact miss ⟨e,Permit.posted v u ⟨hi,pos⟩⟩

theorem credited (paid : f.retired i) : f.paidAll .refund i := by
  intro l
  obtain ⟨hi,past⟩ := paid _ (manager_reads l)
  refine ⟨hi,lt_trans ?_ past⟩
  change begin v u l i + 10 < (B (manager l)).ack i
  apply lt_trans _ (show (B (manager l)).wake i < (B (manager l)).ack i by
    unfold Journal.ack Journal.release; omega)
  exact lt_trans (by omega) (past_wake (v := v) (u := u) l i).1

theorem no_credit_wait (hi : i ≤ (B (loader 0 l)).last)
    (earlier : ∀ j < i, f.retired j) :
    ¬C.Waiting (F l) (v.head (F l) i+7) := by
  intro pause
  rw [← turn_index i] at hi pause
  obtain ⟨k,le,miss⟩ := Permit.need v u f.aligned (d := .refund) (l := l)
    (s := cell i) (n := i/2) hi pause
  apply f.recovered (f.credited (earlier (turn (cell i) k) _)) miss
  simp only [Permit.due,Nat.add_zero] at le
  simp only [CLC.turn,cell]
  omega

theorem sent_of_offers (hi : i ≤ f.stream.extra)
    (earlier : ∀ j < i, f.retired j) (all : ∀ j ≤ i, f.paidAll .offer j) : f.sent i := by
  refine f.dispatch hi earlier ?_
  intro l pause
  have live := (f.before (l := l) hi (f.entered _) earlier).1
  rw [← turn_index i] at live pause
  obtain ⟨k,le,miss⟩ := Permit.need v u f.aligned (d := .offer) (l := l)
    (s := cell i) (n := i/2) live pause
  apply f.recovered (all (turn (cell i) k) _) miss
  simp only [Permit.due] at le
  simp only [CLC.turn,cell]
  omega

end Lachesis.Gemm.Halt
