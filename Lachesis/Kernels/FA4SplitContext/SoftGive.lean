import Kernels.FA4SplitContext.SoftBank
import Kernels.FA4SplitContext.CorrTrim
import Kernels.FA4SplitContext.TileWait
import Kernels.FA4SplitContext.TileSync
import Kernels.FA4SplitContext.TileSetup

/-! # A single lane releases the upper half of the score tile -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Below)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {b : Regs} {pc r n m tid off : Nat} {tail : List (Entry Location)}

def lead (f : Launched) (t : S.Thread) :=
  Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val / 32) full)

def event (t : S.Thread) (off : Nat) := shared t.2.1.val (flag t.2.2.val off) 8

theorem barloc (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (off : Nat) (al : off%8 = 0) (small : off ≤ 208) :
    (S.prog.env t).mbar (.sp .shared) (loc t.2.2.val off) = some (event t off) := by
  have := inside hw
  exact array H ht (off:=flag t.2.2.val off) (k:=8) (n:=8) rfl
    (by unfold flag; omega) (by decide) (by unfold flag; omega)

theorem disp (hw : tid < 256) (ho : off ≤ 208)
    (h : b.lookup r = some (loc tid off)) :
    opd 0 b (.disp r 32 0) = some (loc tid off) := by
  rw [opd,h]
  change some (ofInt 32 ((↑(loc tid off) : Int) + 0)) = _
  have := inside hw
  rw [Int.add_zero,ofInt_nat (show loc tid off < 2^32 by unfold loc flag; omega)]

def give (f : Launched) (t : S.Thread) (pc : Nat) :=
  let e := S.prog.env t
  exchange e pc (fun _ => 0) ::
    (if lead f t = e.lane then [release (pc+4) (event t 128)] else [])

theorem give_walk (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (site : pc = 2887 ∨ pc = 3224)
    (reg : b.lookup 1849 = some (loc t.2.2.val 128))
    (small : Below (if pc=2887 then 2432 else 2865) b)
    (next : Walk (S.prog.env t) n (pc+5) (m+1) b tail) :
    Walk (S.prog.env t) (n+5) pc m b (give f t pc ++ tail) := by
  let e := S.prog.env t
  have pick : e.elected full = some (lead f t) := chosen H ht
  have code := Tile.text H ht
  have mem := barloc H ht hw 128 (by decide) (by decide)
  simp only [give,List.cons_append]
  rcases site with rfl|rfl
  all_goals
    refine elect code rfl rfl pick ?_
    refine Go.alu (w:=ind (lead f t ≠ e.lane)) code rfl rfl rfl rfl rfl ind_not ?_
    by_cases yes : lead f t = e.lane
    · rw [if_pos yes,List.singleton_append]
      refine Go.past code rfl rfl rfl (ind_zero (not_not.mpr yes)) ?_
      refine Go.alu (w:=1) code rfl rfl rfl rfl rfl rfl ?_
      refine arrive code rfl rfl (disp hw (by decide) ?_) mem rfl rfl (by decide)
        fun y => Corr.Fix.trim 5 small rfl rfl next
      exact reg
    rw [if_neg yes,List.nil_append]
    refine Go.taken code rfl rfl rfl (ind_ne.mpr yes) ?_
    exact Corr.Fix.trim 3 small rfl rfl (Go.mono next (by omega))

end Lachesis.FA4SplitContext.Soft
