import Kernels.FA4SplitContext.W15Action

/-! # Two parity registers alternate independently

The empty parity starts at one and the full parity at zero. The final
drain uses the same empty parity as a new visit would use. -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n pc x : Nat} {b : Regs} (ht : t.1.val = 1)

def fixed : Regs := [(130,3392),(137,3400),(37,1024),(43,15)]
def cycle (n : Nat) : Regs := (466,(n+1)%2)::(469,n%2)::fixed
def half (n : Nat) : Regs := (466,(n+2)%2)::(469,n%2)::fixed
def drain (n : Nat) : Regs := (466,(n+1)%2)::fixed

theorem toggle (n : Nat) :
    AluOp.apply (.xor 32) [n%2,1] = (n+1)%2 := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
  · rw [h,show (n+1)%2=1 by omega]; rfl
  rw [h,show (n+1)%2=0 by omega]; rfl

theorem empty_bit (n : Nat) : Phase.odd .parity ((n+1)%2) = (n%2 == 0) := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
  · rw [h,show (n+1)%2=1 by omega]; rfl
  rw [h,show (n+1)%2=0 by omega]; rfl

theorem full_bit (n : Nat) : Phase.odd .parity (n%2) = ((n+1)%2 == 0) := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
  · rw [h,show (n+1)%2=1 by omega]; rfl
  rw [h,show (n+1)%2=0 by omega]; rfl

include ht

theorem empty (bound : Nat.blt pc 5309)
    (line : forward.line pc = (none,.waitLoop .acquire .cta x (.disp 137 32 0)
      .parity (.reg 466) [] x false (some (.imm 10000000))))
    (base : opd 0 b (.disp 137 32 0) = some 3400)
    (value : b.lookup 466 = some ((n+1)%2))
    (next : Proof H t n 1 m (pc+1) ((x,1)::b)) :
    Proof H t n 0 m pc b := by
  refine watch ht bound line base (Tile.mail H ht).empty value ?_ ?_ next
  · intro j r Q sh
    rw [empty_bit] at sh
    exact .take Q sh
  rintro j r Q ⟨v,w,rfl⟩ hr vis
  obtain ⟨e,ev⟩ := vis (k:=1) (j:=0) rfl
  exact Q.next (phase Q.start hr) (by decide)
    (fun _ => ⟨_,e,w,ev⟩) (by omega) (by omega)

theorem full_wait (next : Proof H t n 4 m 736 (half n)) :
    Proof H t n 3 m 735 (half n) := by
  refine watch ht (n':=n) (h':=4) (v:=n%2) rfl rfl rfl (Tile.mail H ht).full rfl ?_ ?_ ?_
  · intro j r Q sh
    rw [full_bit] at sh
    exact .hear Q sh
  · rintro j r Q ⟨v,w,rfl⟩ hr vis
    obtain ⟨e,ev⟩ := vis (k:=1) (j:=0) rfl
    exact Q.next (phase Q.start hr) (by decide)
      (by omega) (by omega) (fun _ => ⟨_,e,w,ev⟩)
  refine select ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem load_batch (next : Proof H t n 5 m 737 (half n)) :
    Proof H t n 4 m 736 (half n) := by
  intro s eq kn j Q i r k le path
  have code : (S.prog.env t).code[s.pc]? = some
      (none,.ld .weak (.sp .shared) 4 [643] (.disp 37 32 2392)) := by
    rw [eq]; exact (Tile.text H ht).code rfl
  cases path with
  | here _ h => exact .other (clear rfl code h)
  | @more _ _ y _ _ _ h hr _ rest =>
    obtain ⟨jump,keep⟩ := Tile.edge H ht code h
    simp only [Combine.Control.targets,eq,List.mem_cons,List.not_mem_nil,or_false] at jump
    rcases jump with eq'|end_
    · have q := Q.fetched rfl ((phase Q.start hr).trans (clear rfl code h).tag)
      exact next eq' (Corr.preserved (ds:=[466,469,130,137,37,43]) rfl kn keep rfl)
        q (Nat.le_of_succ_le le) rest
    exact (end_code ht end_ rest).elim

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.empty
#print axioms Lachesis.FA4SplitContext.W15.Check.full_wait
