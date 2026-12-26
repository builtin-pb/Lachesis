import Kernels.MegaMoeEightGpus.GValid
import Kernels.MegaMoeEightGpus.Held

/-! # Shared addresses: what is asked of each line -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

/-- `n` bytes at `v` in the window of rank `r`, or in the pair's, on a multiple of `n`. -/
def inSm (n : Nat) (pair : Bool) (r v : Nat) : Bool := (Nat.beq (v / 2 ^ 24) r || pair && Nat.blt (v / 2 ^ 24) 2) && Nat.ble 1024 (v % 2 ^ 24) && Nat.beq (v % n) 0 && [1, 2, 4, 8, 16].any (Nat.beq n) && Nat.ble (v % 2 ^ 24 + n) (1024 + smBytes)
/-- An address whose range is the block's window: rows of an array by a count that a branch bounds. -/
def sIvOk (p : Nat) : Bool := Nat.ble 118 p && (taps (line p).2).all fun x => [1, 2, 4, 8, 16].any (Nat.beq x.n) && (rd (bankAt p) x.src).any fun t => (rngAt (knownAt facts (ranges ++ owed) p) p [] t).any (·.le ⟨2, 1024, 1024 + smBytes - x.n, x.n, 0⟩)
/-- An address found by trying all threads and small numbers. -/
def sTry (p : Nat) : Bool := (taps (line p).2).all fun x => Nat.ble 24 p && (rd (bankAt p) x.src).any fun t => tryAt p t fun _ r _ _ v => inSm x.n x.pair r v

/-- What a lane of the last unit reads is where it was written, by line 3353: a row of its half warp, a quarter of it. -/
def at3353 (w r l : Nat) : Nat := let a := 2 * (w % 4) + l / 16
  r * 2 ^ 24 + 1024 + 8192 * ((w - 8) / 4) + (16 * ((a ^^^ l) % 8) ||| 4096 * (l % 16 / 8)) + 128 * a
def sHeld : List Nat := [5333, 5351, 5369, 5386, 5514, 5532, 5550, 5568, 5700, 5718, 5736, 5754]
def sHeldOk (p : Nat) : Bool := within [(3354, 5767)] p && (taps (line p).2).all fun x => (rd (bankAt p) x.src).any fun t => only (ans 3353 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => inSm x.n x.pair r (t.eval fun _ => at3353 w r l)
/-- The lines that signal the leader's barrier through its address. -/
def mapLs : List Nat := [4911, 5685, 6495, 6500]
def mapOk (p : Nat) : Bool := Nat.blt (headOf p) p && (match line (p - 1) with
  | (none, .mapa _ a b) => (match rd (bankAt (p - 1)) a, rd (bankAt (p - 1)) b with
    | some a, some b => a.avoids (ans (p - 1) 0) (ans p 8) && b.avoids (ans (p - 1) 0) (ans p 8) && (rngAt (knownAt facts (ranges ++ owed) (p - 1)) (p - 1) [] a).any (·.le ⟨2, 230608, 230616, 8, 0⟩) && sameT (strip b) (.lit 0)
    | _, _ => false)
  | _ => false) && (taps (line p).2).all fun x => Nat.beq x.n 8 && x.pair && (rd (bankAt p) x.src).any fun t => sameT (strip t) (.disp (.var (ans (p - 1) 0)) 32 0)
def sOk (p : Nat) : Bool := (taps (line p).2).isEmpty || sIvOk p || sTry p || (sHeld ++ mapLs).any (Nat.beq p)
end Lachesis.MegaMoeEightGpus
