import Kernels.FA4Backward.Main.ForwardRouteBook
import Kernels.FA4Backward.Main.ForwardPages

/-! # Locations of the synchronized cuts in the producer warps

The loader's last interval includes the Qᵗ copy and the +328
announcement. Its five free waits follow in the drain. The issuer
stops at dP or dK for the early cut, before the terminal +152
on the final late cut. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load Main.Bundle
open Issuer (waitAt report a1114)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j : Nat}

def readsLast (D : Setup S) (t : S.Thread) :=
  (Load.wait t 312 .cluster (((work D t-1)+1)%2) :: Load.wait t 304 .cluster (((work D t-1)+1)%2) :: Load.expect D t 714 304 16384) ++
    Load.tensor D t 719 .qt (D.c.tiles-1) 0 ++ Load.wake D t (work D t-1)

def loadingEnd (D : Setup S) (i : Nat) (t : S.Thread) :=
  if i = work D t then readsLast D t else (loadBook D t).turn i

def early0 (D : Setup S) (t : S.Thread) :=
  [waitAt t 0 0,waitAt t 72 1,Issuer.after] ++ a887 D t ++ report D t 833 64 ++
    report D t 838 8 ++ [waitAt t 16 0] ++
    [waitAt t 88 1,Issuer.after] ++ a960 D t ++ report D t 906 80

def earlyTurn (D : Setup S) (t : S.Thread) (i : Nat) :=
  a1114 D t i ++ ([waitAt t 16 ((i+1)%2)] ++ [Issuer.after] ++ a1210 D t ++ report D t 1155 80)

def earlyLast (D : Setup S) (t : S.Thread) (i : Nat) :=
  report D t 1333 112 ++ [waitAt t 304 (i%2)] ++ [waitAt t 88 (i%2)] ++
    [Issuer.after] ++ aK D t 1341 (Issuer.acc i) ++ report D t 1376 312 ++ report D t 1381 120

def early (D : Setup S) (t : S.Thread) : Nat → List Act
  | 0 => early0 D t
  | i+1 => if i < work D t-1 then earlyTurn D t i else earlyLast D t (work D t-1)

def sentLast (D : Setup S) (t : S.Thread) (i : Nat) :=
  earlyLast D t i ++ [waitAt t 96 (i%2)] ++ [waitAt t 352 (i%2)] ++
    [waitAt t 152 ((i+1)%2)] ++ [Issuer.after] ++ a1507 D t 0 ++ a1507 D t 1 ++
    report D t 1502 144 ++ report D t 1507 336

theorem lastTwo (D : Setup S) (t : S.Thread) (i : Nat) :
    Issuer.a1446 D t i = sentLast D t i ++ [waitAt t 152 ((i+2)%2),Issuer.after] := rfl

def issuedPage (D : Setup S) (t : S.Thread) : Nat → List Act
  | 0 => Issuer.warm D t ++ [waitAt t 320 0]
  | i+1 => if i < work D t-1 then Issuer.turn D t i else sentLast D t (work D t-1)

def emitEnd (D : Setup S) (first : Bool) (i : Nat) (t : S.Thread) :=
  if first then early D t i else issuedPage D t i

theorem stripLast (h : Active D t) :
    (loadBook D t).turn (work D t) = readsLast D t ++ Load.waits t (work D t-1) := by
  have hw := h.tiles.1
  conv => lhs; rhs; rw [← Nat.sub_add_cancel hw]
  simp only [loadBook,Book.sandwich,lt_self_iff_false,↓reduceIte,readsLast,drain]

theorem emit_part (D : Setup S) (t : S.Thread) (i : Nat) (first : Bool) :
    List.IsPrefix (emitEnd D first i t) ((mmaBook D t).turn i) := by
  cases first
  · cases i with
    | zero => exact ⟨[],by rw [List.append_nil]; rfl⟩
    | succ i =>
      simp only [mmaBook,Book.sandwich,emitEnd,Bool.false_eq_true,↓reduceIte,issuedPage]
      split
      · exact ⟨[],List.append_nil _⟩
      rw [lastTwo]
      exact ⟨_,rfl⟩
  cases i with
  | zero =>
    refine ⟨[waitAt t 72 0,Issuer.after] ++ a1026 D t ++ report D t 951 24 ++
      [waitAt t 320 0],?_⟩
    simp only [mmaBook,Book.sandwich,emitEnd,↓reduceIte,early,early0,
      Issuer.warm,List.append_assoc]
  | succ i =>
    simp only [mmaBook,Book.sandwich,emitEnd,↓reduceIte,early]
    split
    · refine ⟨[waitAt t 96 (i%2)] ++ [waitAt t 352 (i%2)] ++ [Issuer.after] ++
        a1280 D t 0 ++ a1280 D t 1 ++ report D t 1275 144 ++ report D t 1280 336 ++
        Issuer.a1398 D t i,?_⟩
      simp only [earlyTurn,Issuer.turn,Issuer.a1208,List.append_assoc]
    let j := work D t-1
    refine ⟨[waitAt t 96 (j%2)] ++ [waitAt t 352 (j%2)] ++ [waitAt t 152 ((j+1)%2)] ++
      [Issuer.after] ++ a1507 D t 0 ++ a1507 D t 1 ++ report D t 1502 144 ++
      report D t 1507 336 ++ [waitAt t 152 ((j+2)%2),Issuer.after],?_⟩
    simp only [j,earlyLast,Issuer.a1446,List.append_assoc]

theorem load_part (h : Active D t) (i : Nat) :
    List.IsPrefix (loadingEnd D i t) ((loadBook D t).turn i) := by
  unfold loadingEnd
  split
  · next eq => subst i; rw [stripLast h]; exact ⟨_,rfl⟩
  exact ⟨[],List.append_nil _⟩

theorem load_path (h : Active D t) (hw : warp t = 13) (hi : i ≤ work D t) :
    List.IsPrefix (through (loadBook D t) i (loadingEnd D i t)) (Main.actions D t) :=
  through_cut (load_exact D hw) (show i < work D t-1+2 by omega) (load_part h i)

theorem emit_path (D : Setup S) (hw : Pulse.issuing t) (hi : i ≤ work D t) (first : Bool) :
    List.IsPrefix (through (mmaBook D t) i (emitEnd D first i t)) (Main.actions D t) :=
  through_cut (mma_exact D hw.1 hw.2) (show i < work D t-1+2 by omega) (emit_part D t i first)

theorem emit_length (D : Setup S) (hw : Pulse.issuing t) :
    (mmaBook D t).baseAt ((mmaBook D t).count) = atStop D t := by
  simp only [Book.baseAt,mmaBook,Book.page,Book.span,lead,Issuer.start,atStop,atTake,
    Issuer.leg,hw.2,↓reduceIte,Issuer.products,Issuer.more,Issuer.turns,List.length_append,
    List.length_cons,List.length_nil]
  omega

theorem reached_limit {b : Book} {l : List Act} (part : List.IsPrefix l (b.turn i))
    (hi : i < b.count) : b.baseAt i+l.length ≤ b.baseAt b.count := by
  exact le_trans (Nat.add_le_add_left part.length_le _)
    ((next_base b i) ▸ (base_le b (show i+1 ≤ b.count from hi)))

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.emit_length
