import Kernels.FA4SplitContext.CorrWriterSite

/-! # Read, write and copy footprints at a shared data byte -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Output
open Front Flow Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {k pc addr x j : Nat} {d : Src Reg} {xs : List (Src Reg)}
  {u : Told} {v : Pick}

structure Writers (t : S.Thread) (pc : Nat) (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.op.writes →
    ∀ ⦃x j⦄, used j → atByte x j ∈ b.fp → t.2.1.val=x ∧ place pc j ∧ ∃ v, b.op=.write .weak v
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes →
    ∀ ⦃x j⦄, used j → atByte x j ∈ b.fp → t.2.1.val=x ∧ 2432 ≤ j

theorem Writers.empty : Writers t pc ⟨[],[]⟩ := by constructor <;> simp

theorem Writers.fail (h : Writers t pc r) : Writers t pc r.fail := by
  refine ⟨?_,h.unit⟩
  intro st hs b hb
  rcases List.mem_append.mp hs with hs|hs
  · exact h.own st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  simp at hb

theorem outside (yes : used j) : ¬ Outside ctrls (atByte x j) := by
  intro h
  apply h x j _ rfl
  apply Bool.eq_false_iff.mpr
  intro ok
  simp only [Tile.ctrls,Tile.control,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
  unfold used at yes
  omega

theorem Writers.only (h : Only ctrls r) : Writers t pc r :=
  ⟨fun st hs b hb _ _ _ yes hit => (outside yes (h.own st hs b hb _ hit)).elim,
   fun us hu b hb _ _ _ yes hit => (outside yes (h.unit us hu b hb _ hit)).elim⟩

theorem store (H : History c S p f a) (ht : t.1.val=1)
    (val : s.val (S.prog.env t) d = some addr) (where_ : Located s.pc addr (k*xs.length))
    (step : Instr.step (S.prog.env t) s u v (.st .weak (.sp .shared) k d xs) = some (r,z)) :
    Writers t s.pc r := by
  simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨fps,hf,_,_,rfl,_⟩ := step
  refine ⟨?_,by simp⟩
  intro st hs b hb _ x j yes hit
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨fp,w⟩,hi,he⟩ := List.mem_map.mp hb
  cases he
  have mem : fp ∈ fps := (List.of_mem_zip hi).1
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨i,hi,h⟩ := mapM_mem read _ mem
  obtain ⟨o,ho,here⟩ := mapM_mem h _ hit
  obtain ⟨j',eq,loc⟩ := window H ht (.inl rfl) here
  simp only [atByte,Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq,true_and,and_true] at loc
  have lt := List.mem_range.mp ho
  have le := Nat.mul_le_mul_right k (show i+1 ≤ xs.length from List.mem_range.mp hi)
  rw [Nat.succ_mul,Nat.mul_comm xs.length] at le
  exact ⟨loc.1.symm,where_ yes (by omega) (by omega),_,rfl⟩

end Lachesis.FA4SplitContext.Corr.Fix.Output
