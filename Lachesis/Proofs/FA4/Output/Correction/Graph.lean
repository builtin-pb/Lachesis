import Proofs.FA4.Output.Factor
import Proofs.Kit.Value.Registers.Store
import Proofs.Kit.Value.Ballot

/-!
# Correction data flow

The load, ballot and tensor transfers are at schedule-dependent PCs.
Check the vote's input against the actual load destination. Each
stored word must be the matching part of a packed multiplication of
the loaded pair by that same scalar in both halves.
-/

namespace Lachesis.FA4.Out.Rescale

open Front Flow Warp Lachesis.FA4.Matrix
open Softmax (pair packed)

structure Layout where
  start : Nat
  vote : Nat
  pc : LaneOp → Nat → Nat

namespace Layout

variable (s : Layout)

def offset (op : LaneOp) (j : Nat) := s.pc op j - s.start

def width := s.offset .rescaleSt 7 + 1

/-- The store wait, load wait and before-fence follow the last store. -/
def target := s.start + s.width + 3

def code (d : KDecoded) := (d.body.drop s.start).take s.width

def scaled (j k : Nat) (factor : Origin) : Origin :=
  let ld := s.offset .rescaleLd j
  let o := pair (.tensor ld (2*(k/2))) (.tensor ld (2*(k/2)+1))
  .part (.alu (packed .mul) [o,pair factor factor]) (32*(k%2)) 32

end Layout

def below : AluOp := .fsetp ⟨true,false,false,false⟩ Float.f32 false 1

private def predicate (d : KDecoded) (s : Layout) : Bool :=
  match d.body[s.start]?, d.body[s.start+(s.vote-1)]?, d.body[s.start+s.vote]? with
  | some (none,.ld .weak (.sp .shared) 4 [dst] _), some (none,.alu op p [.reg r,.imm one]),
      some (none,.vote .ballot _ (.reg pred) false _) =>
    op == below && one == 0x3f800000 && r == dst && p == pred &&
    Tape.untouched d.body (s.start+1) (s.start+(s.vote-1)) [dst]
  | _,_,_ => false

def check (d : KDecoded) (s : Layout) : Bool :=
  let cs := s.code d
  let t := Origin.tables (fun _ => false) cs
  decide (2 ≤ s.vote) && decide (s.vote+3 < s.width) &&
  Tape.straight d.body s.start s.vote && ballotJump d.body (s.start+s.vote) s.target &&
  Tape.straight d.body (s.start+(s.vote+3)) (s.width-(s.vote+3)) && predicate d s &&
  (List.range 8).all fun j =>
    [LaneOp.rescaleLd,LaneOp.rescaleSt].all (fun op =>
      decide (s.vote+3 ≤ s.offset op j) && decide (s.offset op j < s.width) &&
      s.pc op j == s.start+s.offset op j) &&
    (List.range 16).all fun k =>
      Origin.stores cs t (s.offset .rescaleSt j) k (s.scaled j k (Origin.result cs 0))

variable {d : KDecoded} {g j k dst : Nat} {addr : Src Reg} {s : Layout}

theorem decision (hc : check d s)
    (hl : d.body[s.start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr)) :
    2 ≤ s.vote ∧ s.vote+3 < s.width ∧
    Tape.straight d.body s.start s.vote ∧ ballotJump d.body (s.start+s.vote) s.target ∧
    Tape.straight d.body (s.start+(s.vote+3)) (s.width-(s.vote+3)) ∧
    Tape.untouched d.body (s.start+1) (s.start+(s.vote-1)) [dst] ∧ ∃ p out m,
      d.body[s.start+(s.vote-1)]? = some (none,.alu below p [.reg dst,.imm 0x3f800000]) ∧
      d.body[s.start+s.vote]? = some (none,.vote .ballot out (.reg p) false m) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hv,hw⟩,h₁⟩,h₂⟩,h₃⟩,h⟩,-⟩ := hc
  refine ⟨hv,hw,h₁,h₂,h₃,?_⟩
  unfold predicate at h
  rw [hl] at h
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,keep⟩ := h
    rename_i hPred hLoad hVote
    cases hLoad
    exact ⟨keep,_,_,_,hPred,hVote⟩
  · contradiction

theorem slot {op : LaneOp} (hc : check d s) (ho : op = .rescaleLd ∨ op = .rescaleSt) (hj : j < 8) :
    s.vote+3 ≤ s.offset op j ∧ s.offset op j < s.width ∧
      s.pc op j = s.start+s.offset op j := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp hc).2 j (List.mem_range.mpr hj))).1
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using
    List.all_eq_true.mp h op (by simp [ho])

theorem store (hc : check d s)
    (hl : d.body[s.start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hj : j < 8) (hk : k < 16) :
    Origin.stores (s.code d) (Origin.tables (fun _ => false) (s.code d))
      (s.offset .rescaleSt j) k (s.scaled j k (.source 1 (.reg dst))) := by
  have hv := (Bool.and_eq_true_iff.mp hc).2
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  have h := (hv j hj).2 k hk
  have hs : (s.code d)[0]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) := by
    rw [Layout.code,List.getElem?_take_of_lt (by unfold Layout.width; omega : 0 < _),
      List.getElem?_drop,Nat.add_zero]
    exact hl
  simpa only [Origin.result,hs,Option.map_some,Option.getD_some,Instr.dsts,List.headD_cons] using h

def layout (g : Nat) : Layout :=
  ⟨Stats.Request.pc false ⟨false,128*g,false⟩,2,fun op j => Lane.pc ⟨op,g,j⟩ 0⟩

theorem checked (hd : decodeKernelText text = .ok d) (hg : g < 2) : check d (layout g) := by
  have hv : (decodeKernelText text).toOption.map (fun d =>
      (List.range 2).all fun g => check d (layout g)) = some true := by native_decide
  exact List.all_eq_true.mp (FA4.of_decode hv hd) g (List.mem_range.mpr hg)

#print axioms checked
end Lachesis.FA4.Out.Rescale
