import Proofs.Snapshot.Fp8Gemm.Halt.Manager

/-! # Reaching the reply and retiring the manager's visit -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {i j : Nat} {l : Fin 32}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

theorem before (hi : i ≤ f.stream.extra)
    (entered : v.entry (S l) ≤ f.stop (manager l))
    (earlier : ∀ j < i, f.retired j) :
    i ≤ (B (manager l)).last ∧ begin v u l i ≤ f.stop (manager l) := by
  cases i with
  | zero => exact ⟨Nat.zero_le _,f.start l entered⟩
  | succ i =>
    obtain ⟨j,past⟩ := earlier i (Nat.lt_succ_self _) _ (manager_reads l)
    have diff : i ≠ (B (manager l)).last :=
      fun e => (Nat.ne_of_lt hi) ((f.agreed (manager_reads l) j past).2.mp e)
    exact ⟨lt_of_le_of_ne j diff,f.next j past⟩

theorem send (hi : i ≤ f.stream.extra)
    (entered : ∀ l, v.entry (S l) ≤ f.stop (manager l))
    (earlier : ∀ j < i, f.retired j)
    (received : ∀ l, ¬C.Waiting (S l) (begin v u l i + 6)) : f.sent i := by
  intro l
  obtain ⟨le,lo⟩ := f.before hi (entered l) earlier
  refine ⟨le,?_⟩
  by_contra! stop
  have delay := past_wake (v := v) (u := u) l i
  have wake : (B (manager l)).wake i < (B (manager l)).ack i := by
    unfold Journal.ack Journal.release; omega
  obtain ⟨wait,eq|eq|eq⟩ := f.inside le lo (stop.trans_lt ((delay.1.trans wake).trans delay.2))
  · rw [eq] at wait
    exact received l wait
  · rw [eq] at wait
    exact f.no_return_wait (le.trans (Nat.le_add_right _ _))
      (fun j h => earlier j (by omega)) wait
  · omega

theorem retire (sent : ∀ j ≤ i, f.sent j) :
    i ≤ (B (manager l)).last ∧ (B (manager l)).ack i < f.stop (manager l) := by
  obtain ⟨le,lo⟩ := sent i le_rfl l
  refine ⟨le,?_⟩
  by_contra! stop
  obtain ⟨wait,eq|eq|eq⟩ := f.inside le (Nat.le_of_lt (by omega))
    (stop.trans_lt (past_wake (v := v) (u := u) l i).2)
  · omega
  · simp only [checkAt,le,↓reduceIte] at eq
    omega
  · rw [eq] at wait
    exact f.no_reply_wait (manager_reads l) le sent wait

end Lachesis.Gemm.Halt
