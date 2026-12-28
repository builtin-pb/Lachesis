import Kernels.FA4SplitContext.MatrixStep
import Kernels.FA4SplitContext.Ring

/-! # Repeated elections, commits and the two addresses of each K/V slot -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {n m pc x j off : Nat} {r : Regs}
  {winner : Fin 32} {tail : List (Entry Location)}
  (text : OfText e forward.line 5309 0) (d : Device e x)

def signal (pc x off : Nat) : Entry Location where
  pc := pc
  shape _ out := ∃ v, out = ⟨[[.issue .commit]],[[.signal (shared x off 8) (.mb 1 0) v]]⟩

def give (e : Env Reg Location) (winner : Fin 32) (pc x off : Nat) :=
  exchange e pc (fun _ => 0) :: only e winner (signal (pc+3) x off)

include text d

private theorem commit {a : Src Reg}
    (hp : Nat.blt pc 5309 = true) (line : forward.line pc = (none,.commit a none))
    (addr : opd 0 r a = some (1024+off)) (al : off%8 = 0) (size : off+8 ≤ 232448)
    (next : Walk e n (pc+1) m r tail) :
    Walk e (n+1) pc m r (signal pc x off :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m r) (u : Told) (v : Pick) :
      Instr.step e s u v (.commit a none) =
        some (⟨[[.issue .commit]],[[.signal (shared x off 8) (.mb 1 0) (u.unit 0 0)]]⟩,s.adv) := by
    simp [Instr.step,hs.kn.opd text addr,d.commit off al size]
  refine act text hp line (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s out z hs ⟨u,v,h⟩
  rw [step s hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨_,rfl⟩,fun _ => ⟨_,_,hs.next,next⟩⟩

theorem hand {a : Src Reg} {dst p skip : Nat} (pick : e.elected full = some winner)
    (hp : Nat.blt (pc+3) 5309 = true)
    (c0 : forward.line pc = (none,.elect dst p (.imm full)))
    (c1 : forward.line (pc+1) = (none,.alu (.not 1) skip [.reg p]))
    (c2 : forward.line (pc+2) = (some (skip,true),.bra (pc+4)))
    (c3 : forward.line (pc+3) = (none,.commit a none))
    (addr : opd 0 ((skip,ind (winner ≠ e.lane))::(p,ind (winner = e.lane))::(dst,winner.val)::r)
      a = some (1024+off))
    (al : off%8 = 0) (size : off+8 ≤ 232448)
    (next : Walk e n (pc+4) (m+1)
      ((skip,ind (winner ≠ e.lane))::(p,ind (winner = e.lane))::(dst,winner.val)::r) tail) :
    Walk e (n+4) pc m r (give e winner pc x off ++ tail) := by
  have ok (i : Nat) (hi : i ≤ 3) : Nat.blt (pc+i) 5309 = true := by
    rw [Nat.blt_eq] at hp ⊢
    omega
  simp only [give,List.cons_append,only]
  refine elect text (ok 0 (by decide)) c0 pick ?_
  refine Go.alu text (ok 1 (by decide)) c1 (by simp [vals,opd]) rfl rfl (ind_not (p:=winner = e.lane)) ?_
  by_cases wins : winner = e.lane
  · rw [ite_eq_left wins]
    refine Go.past text (ok 2 (by decide)) c2 (by simp) (ind_zero (not_not.mpr wins)) ?_
    exact commit text d hp c3 addr al size next
  · rw [ite_eq_right wins]
    exact Go.taken text (ok 2 (by decide)) c2 (by simp) (ind_ne.mpr wins) (Go.mono next (by omega))

omit text d in
theorem dispFull {a : Nat} (h : r.lookup a = some (1024+fullOff j)) :
    opd 0 r (.disp a 32 0) = some (1024+fullOff j) := by
  rw [opd,h]
  change some (ofInt 32 ((↑(1024+fullOff j : Nat) : Int) + 0)) = _
  rw [Int.add_zero,ofInt_nat (show 1024+fullOff j < 2^32 by unfold fullOff; omega)]

omit text d in
theorem dispEmpty {a : Nat} (h : r.lookup a = some (1024+8*(j%4))) :
    opd 0 r (.disp a 32 64) = some (1024+emptyOff j) := by
  rw [opd,h]
  change some (ofInt 32 ((↑(1024+8*(j%4) : Nat) : Int) + 64)) = _
  rw [show ((↑(1024+8*(j%4) : Nat) : Int) + 64) = ((1024+emptyOff j : Nat) : Int) by
    unfold emptyOff; omega,ofInt_nat (show 1024+emptyOff j < 2^32 by unfold emptyOff; omega)]

end Lachesis.FA4SplitContext.Tile.Matrix
