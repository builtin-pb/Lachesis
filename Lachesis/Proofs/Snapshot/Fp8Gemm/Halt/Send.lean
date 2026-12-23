import Proofs.Snapshot.Fp8Gemm.Halt.Requests
import Proofs.Snapshot.Shared.Project.Skip

/-! # The next response is dispatched whenever the previous ones have retired -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {i j : Nat} {l : Fin 32} {s : Fin 2} {r : Fin 4}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
theorem outside_loader :
    free 373 410 program.body ∧ free 568 644 program.body := by
  exact ⟨by by_reduction,by by_reduction⟩

theorem loader_head (l : Fin 32) (r : Fin 4) (hi : i ≤ f.stream.extra)
    (earlier : ∀ j < i, f.retired j) :
    i ≤ (B (loader r l)).last ∧ v.head (T (loader r l)) i ≤ f.stop (loader r l) := by
  have before := f.entered (loader r l)
  have c := f.cursor (loader r l)
  have role : View.assigned (T (loader r l)) .loader := place_job h u (loader r l)
  obtain ⟨site,s,eq⟩ := v.turns _ role (before.trans c.bound)
  cases i with
  | zero => exact ⟨Nat.zero_le _,c.skip (f.actual _) outside_loader.1 s.setup before⟩
  | succ i =>
    obtain ⟨le,past⟩ := earlier i (Nat.lt_succ_self _) _ (loader_reads r l)
    have diff : i ≠ (B (loader r l)).last :=
      fun e => (Nat.ne_of_lt hi) ((f.agreed (loader_reads r l) le past).2.mp e)
    obtain ⟨q,atQ,tail⟩ := (s.visits.run _ le).later
    change (v.book (T (loader r l))).ack i < _ at past
    rw [eq] at past
    change site i+5+13+4 < _ at past
    refine ⟨lt_of_le_of_ne le diff,?_⟩
    rw [atQ]
    exact c.through (f.actual _) outside_loader.2 tail (by omega)

theorem offers (hi : i ≤ f.stream.extra) (earlier : ∀ j < i, f.retired j) :
    f.paidAll .offer i := by
  intro l
  obtain ⟨le,past⟩ := f.loader_head l 0 hi earlier
  refine ⟨le,?_⟩
  change v.head (T (loader 0 l)) i+9 < f.stop (loader 0 l)
  by_contra! falseOrder
  have run := Permit.offered v u (l := l) le
  obtain ⟨pause,position⟩ := (f.cursor (loader 0 l)).position (f.actual _) run past
    (show f.stop (loader 0 l) < v.head (T (loader 0 l)) i+15 by omega)
  have eq : f.stop (loader 0 l) = v.head (T (loader 0 l)) i+7 := List.mem_singleton.mp position
  rw [eq] at pause
  exact f.no_credit_wait le earlier pause

theorem requested (hi : i ≤ f.stream.extra) (earlier : ∀ j < i, f.retired j) :
    f.sent i :=
  f.sent_of_offers hi earlier (fun _ le => f.offers (le.trans hi)
    (fun _ lt => earlier _ (lt.trans_le le)))

end Lachesis.Gemm.Halt
