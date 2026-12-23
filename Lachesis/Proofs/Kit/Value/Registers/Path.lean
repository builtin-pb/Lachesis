import Proofs.Kit.Value.Registers.Trace
import Proofs.Kit.Warp.Lanes

/-!
# Register snapshots between two visits

A straight region can be read from the code between its endpoints. Registers
which remain fixed in a region closed under successors can be read anywhere
in that region, even across arbitrary branches and back edges.
-/

namespace Lachesis.Flow.Tape

open Lachesis.Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {i j a n : Nat}

theorem next (x : Tape e rs) (hi : i + 1 < rs.length) :
    ∃ g z, e.code[(x.st i).pc]? = some (g,z) ∧ (x.st (i+1)).pc ∈ succs (x.st i).pc g z ∧
      (isBranch z = false → (x.st (i+1)).pc = (x.st i).pc+1) ∧
      ∀ d, d ∉ Instr.dsts z → (x.st (i+1)).regs d = (x.st i).regs d := by
  classical
  obtain ⟨_,g,z,h,hf⟩ := stepFacts (x.step (List.getElem?_eq_getElem (show i < rs.length by omega)))
  have hs := x.fault_free hi
  have he : (x.st (i+1)).pc ≠ e.code.length := by
    obtain ⟨_,_,_,hl,_⟩ := stepFacts (x.step (List.getElem?_eq_getElem hi))
    intro hpc
    simp [hpc] at hl
  exact ⟨g,z,h,(nextPc_mem (hf.pc hs)).resolve_right he,
    fun hb => (nextPc_plain hb (hf.pc hs)).resolve_right he, hf.regs hs⟩

def straight (code : List Line) (a n : Nat) : Bool :=
  ((code.drop a).take n).all fun l => !(isBranch l.2)

theorem span (x : Tape e rs) (hc : straight e.code a n)
    (hi : i < j) (hj : j < rs.length) (ha : (x.st i).pc = a) (hb : ∀ k < n, (x.st j).pc ≠ a+k) :
    i+n ≤ j ∧ (∀ k ≤ n, (x.st (i+k)).pc = a+k) ∧
      Origin.Segment x i ((e.code.drop a).take n) := by
  have hp (k) (hk : k ≤ n) : i+k ≤ j ∧ (x.st (i+k)).pc = a+k := by
    induction k with
    | zero => simpa using And.intro hi.le ha
    | succ k ih =>
      obtain ⟨hle,hpc⟩ := ih (by omega)
      have he : i+k ≠ j := fun he => hb k hk (he ▸ hpc)
      obtain ⟨g,z,hl,_,hs,_⟩ := x.next (i := i+k) (by omega)
      have hz : isBranch z = false := by
        rw [hpc] at hl
        have hm : ((e.code.drop a).take n)[k]? = some (g,z) := by
          rwa [List.getElem?_take_of_lt (by omega : k < n),List.getElem?_drop]
        simpa using List.all_eq_true.mp hc _ (List.mem_of_getElem? hm)
      have hs' := hs hz
      rw [hpc] at hs'
      exact ⟨by omega,hs'⟩
  have hn := (hp n le_rfl).1
  refine ⟨hn,fun k hk => (hp k hk).2, x.live_of_lt ?_, ?_⟩
  · have := List.length_take_le n (e.code.drop a)
    omega
  · intro k l hl
    have hk := (List.getElem?_eq_some_iff.mp hl).1
    simp only [List.length_take] at hk
    rwa [(hp _ (by omega)).2, ← List.getElem?_drop, ← List.getElem?_take_of_lt (by omega : k < n)]

def untouched (code : List Line) (a stop : Nat) (ds : List Nat) : Bool :=
  ((code.drop a).take (stop-a)).all fun l => (Instr.dsts l.2).all fun d => !ds.contains d

theorem keeps {stop : Nat} {ds : List Nat} (x : Tape e rs) (hc : untouched e.code a stop ds)
    (hi : i ≤ j) (hj : j < rs.length)
    (hpc : ∀ k, i ≤ k → k < j → a ≤ (x.st k).pc ∧ (x.st k).pc < stop) :
    ∀ d ∈ ds, (x.st j).regs d = (x.st i).regs d := by
  induction j, hi using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ j hij ih =>
    obtain ⟨g,z,hl,_,_,hf⟩ := x.next hj
    obtain ⟨ha,hb⟩ := hpc j hij (Nat.lt_succ_self _)
    have hm : ((e.code.drop a).take (stop-a))[(x.st j).pc-a]? = some (g,z) := by
      rwa [List.getElem?_take_of_lt (by omega : (x.st j).pc-a < stop-a),List.getElem?_drop,
        Nat.add_sub_of_le ha]
    intro d hd
    have hu := List.all_eq_true.mp hc _ (List.mem_of_getElem? hm)
    have hx : d ∉ Instr.dsts z := by
      intro hw
      simpa [hd] using List.all_eq_true.mp hu d hw
    exact (hf d hx).trans (ih (by omega) (fun k hk h => hpc k hk (by omega)) d hd)

def fixed (code : List Line) (inside : Nat → Bool) (ds : List Nat) : Bool :=
  code.zipIdx.all fun (l,p) => !inside p ||
    ((succs p l.1 l.2).all inside && (Instr.dsts l.2).all fun d => !ds.contains d)

theorem preserves {inside : Nat → Bool} {ds : List Nat} (x : Tape e rs) (hc : fixed e.code inside ds)
    (hi : i ≤ j) (hj : j < rs.length) (ha : inside (x.st i).pc) :
    inside (x.st j).pc ∧ ∀ d ∈ ds, (x.st j).regs d = (x.st i).regs d := by
  induction j, hi using Nat.le_induction with
  | base => exact ⟨ha,fun _ _ => rfl⟩
  | succ j _ ih =>
    obtain ⟨hp,hr⟩ := ih (by omega)
    obtain ⟨g,z,hl,hs,_,hf⟩ := x.next hj
    have hm : e.code.zipIdx[(x.st j).pc]? = some ((g,z),(x.st j).pc) := by
      simp [hl]
    have hu := List.all_eq_true.mp hc _ (List.mem_of_getElem? hm)
    simp [hp,List.all_eq_true] at hu
    refine ⟨hu.1 _ hs,fun d hd => (hf d ?_).trans (hr d hd)⟩
    exact fun hw => hu.2 d hw hd

end Lachesis.Flow.Tape

namespace Lachesis.Flow

theorem walk_before {cfg : Config} {code : Array Line} {stop fuel pc cursor : Nat} {b : Bank} {p : Path}
    (h : walk cfg code stop fuel pc b cursor = some p) (hb : pc < stop) : ∀ z ∈ p.log, z.1 < stop := by
  induction fuel generalizing pc b p cursor with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨k',_,_,hk,_,_,hl⟩ := walk_cases h
    cases Nat.succ.inj hk
    rcases hl with ⟨_,hs,r,hr,rfl⟩ | ⟨_,rfl⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h'
      · exact hb
      · exact ih hr hs _ h'
    · simp [hb]

end Lachesis.Flow
