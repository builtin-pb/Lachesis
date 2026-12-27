import Kernels.SparseAttention.MmaProfileProviders
import Kernels.SparseAttention.MmaProfileHost

/-! # The supplying copy of a main or rotary operand

The group of the selected cache position determines one elected
issuer. Its last non-skipped tile gave the resident bytes. Rotary has
one issuer per 16-byte vector and always uses the current tile. -/

namespace Lachesis.SparseAttention.Mma
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {c : Fin k.nctas} {r p I j l e y g : Nat}
    {A : Providers k runs c r p I} {rd unit : E} {fp : List Loc} {v : Val}

def CacheOrder (A : Providers k runs c r p I) (X : Exec (ids (Thread k) Nat Nat Loc) E)
    (rd : E) (j l e y : Nat) :=
  let a := sm c (Layout.kv ((I+j)%3) l e y)
  if e < 512 then
    let u := l/4%4
    let b := resident k r j l
    TransferOrder X rd (A.group u)
      ((A.gather u).pos (Gather.atCopy k r u b (l/16) (e/64))) .bulkMb a
  else
    let lane := 8*(l%8)+(e-512)/8
    TransferOrder X rd (A.lane lane)
      ((A.rotary lane).pos (Rotary.atCopy j (l/8))) .cpAsync a

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option pp.maxSteps 200

theorem CacheOrder.byte (order : CacheOrder A X rd j l e y)
    (H : Setup k d) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (ro : ReadOnly X) (hw : Written k r g)
    (hj : j < tiles k r) (hl : l < 64) (he : e < 576) (hy : y < 2)
    (read : X.ev rd = .unit unit ⟨fp,.read .weak (.feed .src) v⟩)
    (hit : sm c (Layout.kv ((I+j)%3) l e y) ∈ fp) :
    operand k d false r j l e < 2^16 ∧
      Layout.ByteOf X rd (sm c (Layout.kv ((I+j)%3) l e y)) (operand k d false r j l e) y := by
  dsimp only [CacheOrder] at order
  by_cases main : e < 512
  · rw [ite_eq_left main] at order
    let b := resident k r j l
    let u := l/4%4
    have hu : u < 4 := by unfold u; omega
    obtain ⟨le,stage,active,_⟩ := last_fill k r j l
    have hb : b < tiles k r := by unfold b; omega
    have eq : (I+b)%3 = (I+j)%3 := by unfold b; omega
    have site := Gather.copy (A.gather u) hb (by omega : l/16 < 4) (by omega : e/64 < 8)
      (by rw [A.idG _ hu]; exact active)
    have site := Eq.mp (congrArg (fun i => Soft.Site (A.gather u).items
      (Gather.atCopy k r i b (l/16) (e/64)) (A.gather u).m
      (Tree.gather k (A.group u).1 r b ((I+b)%3) i (l/16) (e/64) ((I+b)/3) .done)) (A.idG _ hu)) site
    rw [eq] at site
    have block := A.blockG u
    have h := gathered H exe ha (t := b) hl main hy (hw.2 _ (by omega)) site (A.gather u).placed
      (ro.gather (by omega)) read (by rw [block]; exact hit) (by
        rw [show sm (A.group u).1 (Layout.kv ((I+j)%3) l e y) =
          sm c (Layout.kv ((I+j)%3) l e y) by rw [block]]
        exact order)
    rw [block] at h
    simpa only [operand,Bool.false_and,Bool.false_or,Bool.false_eq_true,↓reduceIte,
      decide_eq_false (by omega : ¬512 ≤ e),b] using h
  · rw [ite_eq_right main] at order
    let lane := 8*(l%8)+(e-512)/8
    have inLane : lane < 64 := by unfold lane; omega
    have site := Rotary.copy (A.rotary lane) hj (by omega : l/8 < 8)
    have site := Eq.mp (congrArg (fun i => Soft.Site (A.rotary lane).items
      (Rotary.atCopy j (l/8)) (A.rotary lane).m
      (Tree.rotaryCopy k (A.lane lane).1 i (l/8) (slot k r (Rotary.index j i (l/8))) .done))
      (A.idR _ inLane)) site
    rw [show Rotary.index j lane (l/8) = 64*j+l by
      unfold Rotary.index lane; omega] at site
    have block := A.blockR lane
    have h := Rotary.supplied H exe ha (t := j) (s := (I+j)%3) hl (by omega) he hy
      (hw.2 _ (by omega)) site (A.rotary lane).placed (fun valid => ro.rotary valid)
      read (by rw [block]; exact hit) (by
        rw [show sm (A.lane lane).1 (Layout.kv ((I+j)%3) l e y) =
          sm c (Layout.kv ((I+j)%3) l e y) by rw [block]]
        exact order)
    rw [block] at h
    simpa only [operand,Bool.false_and,Bool.false_or,Bool.false_eq_true,↓reduceIte,
      decide_eq_true (by omega : 512 ≤ e)] using h

end Lachesis.SparseAttention.Mma
