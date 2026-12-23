import Proofs.Snapshot.Fp8Gemm.Halt.Boot
import Proofs.Snapshot.Fp8Gemm.Halt.Drain

/-! # Every lane passes dispatch -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {i j k : Nat} {l : Fin 32}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "T" => place h u
local notation "S" => fun l => place h u (manager l)

theorem entered (x : Actor) : v.entry (T x) ≤ f.stop x := by
  obtain ⟨k,le,pc⟩ := f.published x
  obtain ⟨p,gate⟩ := (v.log (T x)).chose
  have lo : p ≤ f.stop x := by
    by_contra! early
    have low := (gate.head.inside (Nat.zero_le k) (le.trans_lt early)
      (le.trans (f.cursor x).bound)).2
    rw [f.actual] at low
    exact low.not_ge pc
  by_contra! mid
  rw [gate.index] at mid
  have waits := (f.cursor x).position (f.actual _) gate.dispatch lo
    (by simpa only [laws,Project.Word.expand,List.length_replicate] using mid)
  exact List.not_mem_nil waits.2

theorem busy (pause : C.Waiting (T x) (f.stop x)) : x ∈ readers := by
  apply reader_iff.mpr
  intro idle
  let t := T x
  obtain ⟨p,gate⟩ := (v.log t).chose
  have pc := gate.first ((f.entered x).trans (f.cursor x).bound)
  rw [place_job,idle] at pc
  have endAt : (v.run t).Stop (v.entry t) := by
    have line : ((ℓ.prog program).env t).code[((v.run t).st (v.entry t)).pc]? = some (none,.exit) := by
      rw [pc]
      exact Scheduler.exit_line
    apply Trace.stop
    intro le
    exact ⟨line,(v.run t).unfaulted (v.start t) le line rfl⟩
  have le := f.entered x
  have lt := C.record pause
  have hi : (C.runs (T x)).length ≤ v.entry (T x) + 1 := endAt.limit
  rw [show f.stop x = v.entry (T x) by omega] at pause lt
  have bad := C.blocks pause (endAt.last lt).1
  simp [Blocks] at bad

theorem dispatch (hi : i ≤ f.stream.extra)
    (earlier : ∀ j < i, f.retired j)
    (got : ∀ l, ¬C.Waiting (S l) (begin v u l i + 6)) : f.sent i :=
  f.send hi (fun l => f.entered (manager l)) earlier got

end Lachesis.Gemm.Halt
