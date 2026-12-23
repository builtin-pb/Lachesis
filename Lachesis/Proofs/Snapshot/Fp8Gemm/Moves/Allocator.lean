import Proofs.Snapshot.Fp8Gemm.Cells.Allocator

/-! # Who changes a CTA's allocator

Only the grant, the permit's return and the free change it. A CTA's word is changed by the one grant of its pair, made by
the even CTA's first lane, and by its own first lane's return and free. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Prog Grant

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c} {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View h runs G) {t : Thread ℓ} {i j k st n u : Nat} {r : StepOut Loc}
  {e : E}
local notation "X" => v.run t
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The records of the permit and the free: a failed meeting's offer, or the meeting and the step. -/
theorem yielded (real : Valid Eₜ ((X).st k) r ((X).st (k+1))) (pc : ((X).st k).pc = 1026) :
    ((∃ i, r = ⟨[[meetEv Eₜ ((X).st k) 0 i]],[]⟩) ∧ ((X).st (k+1)).fault = true) ∨
    ∃ mt w w' blk, r = ⟨syncEvs Eₜ ((X).st k) 0 false mt ++ ((if t.2.val % 32 = 0 then
      [[.acc ⟨[.alloc t.1],.rmw .weak .relinquish none w⟩]] else []) ++
        (Eₜ).peerWait (.alloc t.1) blk .relinquished w'),[]⟩ := by
  have run := Flow.took (by rw [pc]; exact Defined.Mma.quits) rfl real.fault real
  rcases Grant.quits h run with ⟨⟨i,rfl⟩,bad⟩|⟨mt,x,blk,w,rfl,_⟩
  · exact .inl ⟨⟨_,rfl⟩,bad⟩
  exact .inr ⟨mt,x,w,blk,by rw [waits_peer h]; unfold closing Grant.quit; by_cases z : t.2.val % 32 = 0 <;> simp [z]⟩

theorem freed (live : k ≤ (runs t).length) (real : Valid Eₜ ((X).st k) r ((X).st (k+1))) (pc : ((X).st k).pc = 1080) :
    ∃ a, ((X).st k).val Eₜ (.reg 683) = some a ∧
    (((∃ i, r = ⟨[[meetEv Eₜ ((X).st k) (Nat.pair 512 a) i]],[]⟩) ∧ ((X).st (k+1)).fault = true) ∨
    ∃ mt w w' w'' cs blk, (t.2.val % 32 = 0 → (Eₜ).span a tmemLanes (unitCols*16) = some cs) ∧
      r = ⟨syncEvs Eₜ ((X).st k) (Nat.pair 512 a) false mt ++ ((if t.2.val % 32 = 0 then
      [[.acc ⟨[.alloc t.1],.rmw .weak (.dealloc a 16) none w⟩,.acc ⟨cs,.rmw .weak (.dealloc a 16) none w''⟩]] else []) ++
        (Eₜ).peerWait (.alloc t.1) blk (.freed a 16) w'),[]⟩) := by
  have run := Flow.took (by rw [pc]; exact Defined.Mma.frees) rfl real.fault real
  have cols : ((X).st k).val Eₜ (.reg 904) = some 512 :=
    (X).calculate (xs := [512]) (v.start t) rfl live Defined.Mma.kept Defined.Mma.size (by omega) pc.le (fun _ _ _ => rfl)
  cases addr : ((X).st k).val Eₜ (.reg 683) with
  | none =>
    obtain ⟨_,step⟩ := run
    simp [Instr.step,addr] at step
  | some a =>
    refine ⟨a,rfl,?_⟩
    refine (freed_from h addr cols run).imp_right ?_
    rintro ⟨mt,x,y,blk,w,cs,span,rfl,_⟩
    exact ⟨mt,x,w,y,cs,blk,span,by rw [waits_peer h]; unfold closing; by_cases z : t.2.val % 32 = 0 <;> simp [z]⟩

theorem change {u : Nat} (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (.alloc u)) : Cells.Change v u e := by
  refine (Cells.changed v at_ (.inr wr) real).resolve_right ?_
  rintro ⟨_,_,_,_,_,_,ev,_⟩
  simp [Exec.Writes,ev,Exec.acc?,Op.mapR,Op.writes] at wr

end Lachesis.Gemm.Moves
