import Kernels.FA4SplitContext.CorrQueryTrace

/-! # The two data accesses and the completion of their copying unit -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Exec Prepare Tile Loader
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e z : H.E} {k x u h o : Nat}
  {b : Access Location H.E .unit} {ls ld lf : List Location} {v w : Val}

def Within (x : Nat) (ls : List Location) : Prop :=
  ∀ l ∈ ls, ∃ k, l = (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) k)

theorem Within.strip {xs : List (Nat × Nat × Nat)} :
    Within x (xs.map (Strip.toByte x o)) := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨_,rfl⟩

theorem payload (U : H.Units)
    (hr : (H.runs t)[k]?=some (tileRec ls ld (shared t.2.1.val (8*u) 8) lf 16384 v w))
    (issue : H.X.ev z=.own t (t,k) 0 (.issue .bulkMb))
    (unit : H.X.ev e=.unit z b) (wr : H.X.Writes e) (hu : u<2) (hi : 3072≤h)
    (hit : H.X.In e (Output.atByte t.2.1.val h))
    (dst : Within t.2.1.val ld) (fill : Within t.2.1.val lf) :
    ((∃ src, b.op = .copy src) ∨ b.op = .write .weak 0) ∧ Within t.2.1.val b.fp ∧
    ∃ a, H.X.ev a = .unit z (.signal (shared t.2.1.val (8*u) 8) (.mb 0 (-16384)) w) := by
  obtain ⟨ix,act,all⟩ := U hr issue
  have signal : H.X.ev (ix 2) =
      .unit z (.signal (shared t.2.1.val (8*u) 8) (.mb 0 (-16384)) w) :=
    act 2 (.signal (shared t.2.1.val (8*u) 8) (.mb 0 (-16384)) w) rfl
  obtain ⟨m,lt,rfl⟩ := all _ _ unit
  refine and_assoc.mp ⟨?_,ix 2,signal⟩
  have small : m<4 := by split at lt <;> simp at lt <;> omega
  interval_cases m
  · cases unit.symm.trans (act 0 ⟨ls,.read .weak (.feed .src) v⟩ rfl)
    rw [Writes,acc?,unit] at wr
    cases wr
  · cases unit.symm.trans (act 1 ⟨ld,.copy 0⟩ rfl)
    exact ⟨.inl ⟨_,rfl⟩,dst⟩
  · rw [In,fp_unit signal] at hit
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        (some 1,.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) h) := inferInstance
    obtain ⟨_,_,eq⟩ := W15.shared_byte (x:=t.2.1.val) (o:=8*u) (n:=8) (lone.mem.mp hit)
    simp at eq
    omega
  have nonempty : lf.isEmpty=false := by
    cases h : lf.isEmpty
    · rfl
    simp [h] at lt
  cases unit.symm.trans (act 3 ⟨lf,.write .weak 0⟩ (by rw [if_neg (by simp [nonempty])];rfl))
  exact ⟨.inr rfl,fill⟩

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.payload
