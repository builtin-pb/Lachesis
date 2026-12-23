import Proofs.Snapshot.Fp4Gemm.Places
import Proofs.Snapshot.Fp4Gemm.Handoff
import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Snapshot.Fp8Gemm.Named.Ledger

/-! # The uses of the CTA's barriers, by places

Barrier 2 is used once, by the epilogue's warps (line 644) and the MMA warp (378); barrier 1 by the epilogue's 128 threads:
twice a strip (819 and 834) and once in the tail (873). `visit` lists a thread's uses in order; whoever sits at a barrier has
them all on its tape, and no other call is of a barrier. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t s : Thread ℓ} {win : Bool} {p : Spot} {o : Option (Instr Term)}

/-! ## The two barriers -/

/-- Barrier 1 (`one`) or 2: its name, how many arrivals close a use, and who sits at it. -/
def barId (one : Bool) : BarId := if one then 1 else 2
def quota (one : Bool) : Nat := if one then 128 else 160
def Sits (one : Bool) (t : Thread ℓ) : Prop := if one then kind t < 4 else kind t ≠ 5

/-- A thread's `n`-th use of a barrier, and how many there are. -/
def uses (one : Bool) (t : Thread ℓ) : Nat := if one then 16 * turns ℓ (pair t) + 1 else 1
def visit (one : Bool) (t : Thread ℓ) (n : Nat) : Spot :=
  if one then if n < 16 * turns ℓ (pair t) then ⟨1,n/16,1,n%16/2,if n%2 = 0 then 819 else 834⟩ else farewell t 873
  else ⟨0,0,0,0,if kind t = 4 then 378 else 644⟩

def barLines : List Nat := [378,644,819,834,873]

/-- **A call at a barrier's line is one of its uses**, and all uses are there. -/
theorem visit_iff (line : p.pc ∈ barLines) : Made t win p ↔ ∃ one, Sits one t ∧ ∃ n < uses one t, p = visit one t n := by
  have low : (¬kind t = 4 ∧ ¬kind t = 5) ↔ kind t < 4 := by
    have : kind t = 0 ∨ kind t = 1 ∨ kind t = 4 ∨ kind t = 5 := by simpa [role] using (Host.kind_role t win).2
    omega
  constructor
  · intro made
    simp only [barLines,List.mem_cons,List.not_mem_nil,or_false] at line
    have step {i k d : Nat} (hi : i < turns ℓ (pair t)) (hk : k < 8) (kd : kind t < 4) (hd : d < 2) (at_ : p = ⟨1,i,1,k,if d = 0 then 819 else 834⟩) :
        ∃ one, Sits one t ∧ ∃ n < uses one t, p = visit one t n := by
      refine ⟨true,kd,16*i+2*k+d,show _ < 16 * turns ℓ (pair t) + 1 by omega,?_⟩
      rw [at_,visit,ite_eq_left rfl,ite_eq_left (show 16*i+2*k+d < 16 * turns ℓ (pair t) by omega),show (16*i+2*k+d)/16 = i by omega,
        show (16*i+2*k+d)%16/2 = k by omega,show (16*i+2*k+d)%2 = d by omega]
    rcases line with e | e | e | e | e <;> locate made e with h
    · exact ⟨false,show kind t ≠ 5 by omega,0,Nat.one_pos,by rw [h.1]; simp [visit,heading,h.2]⟩
    · exact ⟨false,h.2.2,0,Nat.one_pos,by rw [h.1]; simp [visit,heading,h.2.1]⟩
    · obtain ⟨i,hi,k,hk,at_,kd⟩ := h; simp only [low.mp kd,ite_true] at hk; exact step (d := 0) hi hk (low.mp kd) (by decide) at_
    · obtain ⟨i,hi,k,hk,at_,kd⟩ := h; simp only [low.mp kd,ite_true] at hk; exact step (d := 1) hi hk (low.mp kd) (by decide) at_
    · exact ⟨true,low.mp h.2,16 * turns ℓ (pair t),Nat.lt_succ_self _,by rw [h.1,visit,ite_eq_left rfl,ite_eq_right (Nat.lt_irrefl _)]⟩
  · rintro ⟨one,sits,n,lt,rfl⟩
    have ctl := (by decide : ∀ q ∈ barLines, q ∈ control) _ line
    rw [made_iff ctl]
    cases one with
    | false =>
      have five : kind t ≠ 5 := sits
      by_cases four : kind t = 4 <;> exact .inl (by simp [visit,heading,four,five,Role.inHead,role])
    | true =>
      have kd := low.mpr sits
      by_cases inside : n < 16 * turns ℓ (pair t)
      · refine .inr (.inl ⟨n/16,by omega,.inr (.inl ⟨n%16/2,?_,?_⟩)⟩)
        · rw [Role.bodies,ite_eq_left (show (role t win).w < 4 from sits)]; omega
        · simp only [visit,ite_true,ite_eq_left inside,true_and]; split_ifs <;> simp [Role.inStep,role,kd]
      · exact .inr (.inr (by simp [visit,inside,Role.inTail,role,kd,farewell]))

theorem visit_line (one : Bool) (t : Thread ℓ) (n : Nat) : (visit one t n).pc ∈ barLines := by
  unfold visit; split_ifs <;> simp [barLines,farewell]

/-- A thread's uses come in order. -/
theorem visit_lt {one : Bool} {m n : Nat} (lt : m < n) (hn : n < uses one t) : visit one t m < visit one t n := by
  cases one with
  | false => simp only [uses,Bool.false_eq_true,ite_false] at hn; omega
  | true =>
    simp only [uses,ite_true] at hn
    simp only [visit,ite_true]
    rw [ite_eq_left (show m < 16 * turns ℓ (pair t) by omega),Spot.lt_def]
    by_cases inside : n < 16 * turns ℓ (pair t)
    · rw [ite_eq_left inside]; dsimp only
      by_cases a : m/16 < n/16
      · exact .inr ⟨rfl,.inl a⟩
      refine .inr ⟨rfl,.inr ⟨by omega,.inr ⟨rfl,?_⟩⟩⟩
      split_ifs <;> omega
    · rw [ite_eq_right inside]; exact .inl (Nat.lt_succ_self 1)

/-- The call at a use. -/
theorem visit_call (one : Bool) (n : Nat) (x : Nat → Nat) (sits : Sits one t) :
    callAt t (visit one t n) x = .bar (.imm (barId one).val) (.imm (quota one)) .sync := by
  cases one with
  | false =>
    simp only [visit,Bool.false_eq_true,ite_false]
    split <;> rfl
  | true =>
    simp only [visit,ite_true]
    split_ifs <;> rfl

/-- The lanes of a barrier's warps use it at the same places. -/
theorem visit_same {one : Bool} (h : pair t = pair s) (k : one = true ∨ kind t = kind s) (n : Nat) : visit one t n = visit one s n ∧ uses one t = uses one s := by
  unfold visit uses farewell
  rw [h]
  rcases k with rfl | k
  · simp
  · rw [k]; exact ⟨rfl,rfl⟩

end Lachesis.Fp4
