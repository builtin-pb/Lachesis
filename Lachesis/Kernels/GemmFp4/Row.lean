import Kernels.GemmFp4.Region

/-! # Where the four row stores write -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (Took State)
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot}

def Stage.strips (V p : Nat) : Spot := ⟨1,V/8,1,V%8,p⟩

/-- **The calls of the strips' lines.** -/
theorem Stage.made_out (line : p.pc ∈ outLines) :
    Made t win p ↔ ∃ V < 8 * turns ℓ (pair t), p = strips V p.pc ∧ kind t < 4 ∧ (p.pc ∈ shipping → kind t = 0) := by
  have who (b : Bool) := Role.Ok.each (P := fun r => ∀ b, ∀ q ∈ outLines, r.inStep b q ↔ r.w < 4 ∧ (q ∈ shipping → r.w = 0)) (by decide +kernel)
    (Contract.kind_role t win) b _ line
  obtain ⟨on,a,b,c,d⟩ := Role.Ok.each (P := fun r => ∀ q ∈ outLines, q ∈ control ∧ r.inHead q = false ∧ r.inOpening q = false ∧ r.inClosing q = false ∧ r.inTail q = false)
    (by decide +kernel) (Contract.kind_role t win) _ line
  rw [made_iff on]; simp only [a,b,c,d,who,Bool.false_eq_true,and_false,or_false,false_or]
  have eight (low : kind t < 4) : (role t win).bodies ℓ = 8 := ite_eq_left low
  constructor
  · rintro ⟨i,hi,k,hk,e,yes⟩
    rw [eight yes.1] at hk
    refine ⟨8*i+k,by omega,?_,yes⟩
    rw [strips,show (8*i+k)/8 = i by omega,show (8*i+k)%8 = k by omega]; exact e
  · rintro ⟨V,lt,e,yes⟩
    exact ⟨V/8,by omega,V%8,by rw [eight yes.1]; exact Nat.mod_lt _ (by decide),e,yes⟩

theorem Stage.low_warp (h : Contract ℓ text.program) (low : kind t < 4) : t.2.val < 128 := by
  have := t.2.isLt; have := h.threads
  unfold kind at low; split_ifs at low <;> omega


namespace Stage
variable {V q m c : Nat} {r : StepOut Loc} {runs : Thread ℓ → List (StepOut Loc)}

/-- The first byte of the `c`-th store of a strip, for lane `tid`. -/
def rowAt (V tid c : Nat) : Nat := stagedAt (V % 4) + 64 * tid + 16 * (c ^^^ (tid / 2 % 4))

theorem chunk {c tid : Nat} (hc : c < 4) : c ^^^ (tid / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hc (Nat.mod_lt _ (by decide))

theorem rowAt_in {V tid c : Nat} (hc : c < 4) (low : tid < 128) : stagedAt (V % 4) ≤ rowAt V tid c ∧ rowAt V tid c + 16 ≤ stagedAt (V % 4) + 8192 ∧
    rowAt V tid c % 16 = 0 := by
  have := chunk (tid := tid) hc
  unfold rowAt stagedAt; omega

set_option maxRecDepth 1500
private theorem store_four {env : Env Reg Loc} {s z : State} {a b d e addr : Nat}
    {where_ : Nat → List Loc}
    (at_ : env.elems (.sp .shared) 4 4 addr = some ((List.range 4).map where_))
    (run : Took env s (.st .weak (.sp .shared) 4 (.imm addr) [.imm a,.imm b,.imm d,.imm e]) r z) :
    ∃ f : Nat → Nat, r = ⟨[(List.range 4).map fun i => .acc ⟨where_ i,.write .weak (f i)⟩],[]⟩ := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,List.length_cons,List.length_nil,show 0+1+1+1+1 = 4 by rfl,TState.val,
    at_,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.bind_some,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨xs,hx,rfl,_⟩ := step
  have mapped : [.imm a,.imm b,.imm d,.imm e].mapM (TState.val env s) = some [a,b,d,e] := by
    simp [List.mapM_cons,TState.val]
  obtain rfl := Option.some.inj (mapped.symm.trans hx)
  exact ⟨fun i => [a,b,d,e].getD i 0 % 2^(8*4),by simp [List.range_succ]⟩

/-- A lane's four words of its row. -/
theorem _root_.Lachesis.GemmFp4.Contract.stored (h : Contract ℓ text.program) (low : t.2.val < 128) (hc : c < 4) {regs : List Nat} (four : regs.length = 4) {x : Nat → Nat} {s z : State}
    (run : Took ((ℓ.prog text.program).env t) s (keep (rank t) t.2.val (V % 4) c regs x) r z) : ∃ f : Nat → Nat,
    r = ⟨[(List.range 4).map fun i => .acc ⟨bytes t.1 (rowAt V t.2.val c + 4*i) 4,.write .weak (f i)⟩],[]⟩ := by
  have small := rowAt_in (V := V) hc low
  have at_ := h.elems (t := t) (w := 4) (m := regs.length) (o := rowAt V t.2.val c) .own (by omega) (by unfold stagedAt at small; omega) (by rw [four]) (by rw [four]; omega)
  obtain ⟨a,b,d,e,rfl⟩ : ∃ a b d e, regs = [a,b,d,e] := by
    match regs, four with
    | [a,b,d,e], _ => exact ⟨a,b,d,e,rfl⟩
  rw [four] at at_
  simp only [Nat.mul_comm _ 4] at at_
  exact store_four at_ run

set_option maxRecDepth 5000
/-- A lane's record at one of the four lines: four words of its row. -/
theorem _root_.Lachesis.GemmFp4.Did.stored (h : Contract ℓ text.program) (D : Did runs t (strips V q) m r) (hq : rows[c]? = some q) : ∃ f : Nat → Nat,
    r = ⟨[(List.range 4).map fun i => .acc ⟨bytes t.1 (rowAt V t.2.val c + 4*i) 4,.write .weak (f i)⟩],[]⟩ := by
  obtain ⟨_,_,_,k,_⟩ := (made_out (List.mem_append_left _ (List.mem_of_getElem? hq) : (strips V q).pc ∈ outLines)).mp D.made
  have hc : c < 4 := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨regs,four,call⟩ : ∃ regs : List Nat, regs.length = 4 ∧ ∀ x, callAt t (strips V q) x = keep (rank t) t.2.val (V % 8 % 4) c regs x := by
    interval_cases c <;> cases Option.some.inj hq <;> exact ⟨_,rfl,fun _ => rfl⟩
  obtain ⟨s,z,run⟩ := D.took
  rw [call,show V % 8 % 4 = V % 4 by omega] at run
  exact h.stored (low_warp h k) hc four run


end Stage
end Lachesis.GemmFp4
