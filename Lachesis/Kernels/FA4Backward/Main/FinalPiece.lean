import Kernels.FA4Backward.Main.Dispatch

/-! # Straight-line paths retaining the record positions

The ordinary spans let the continuation forget the received log. For
these stores, retain the log prefix, the length of every interval,
and the correspondence between each TMEM issue and its eight stores.
The lists seen by the postconditions are in program order. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

variable {a b c : Regs} {i j k x y : Nat} {f g : List Act}
    {R Q : Nat → List Record → Prop}

def Piece (t : S.Thread) (i j : Nat) (a b : Regs) (x : Nat) (f : List Act)
    (R : Nat → List Record → Prop := fun _ _ => True) : Prop :=
  ∀ {n m : Nat} {log : List Record} {tail : List Act} {done : List Record → Prop},
    (∀ rs : List Record, rs.length = f.length → R m rs →
      (script t done).Walk t (round 2) n j (m+x) b tail (rs.reverse ++ log)) →
    (script t done).Walk t (round 2) (n+(j-i)) i m a (f++tail) log

def join (f : List Act) (x : Nat) (R Q : Nat → List Record → Prop)
    (m : Nat) (rs : List Record) : Prop :=
  R m (rs.take f.length) ∧ Q (m+x) (rs.drop f.length)

theorem Piece.thenDo (A : Piece t i j a b x f R) (B : Piece t j k b c y g Q)
    (ij : i ≤ j) (jk : j ≤ k) :
    Piece t i k a c (x+y) (f++g) (join f x R Q) := by
  intro n m log tail done cont
  rw [List.append_assoc,show n+(k-i) = n+(k-j)+(j-i) by omega]
  apply A
  intro l len h
  apply B
  intro r size e
  rw [Nat.add_assoc,← List.append_assoc,← List.reverse_append]
  refine cont (l++r) (by simp only [List.length_append,len,size]) ?_
  unfold join
  rw [← len,List.take_left,List.drop_left]
  exact ⟨h,e⟩

/-- Control-only sections need just the total number of entries. -/
theorem Piece.control (A : Piece t i j a b x f) (B : Piece t j k b c y g)
    (ij : i ≤ j) (jk : j ≤ k) :
    Piece t i k a c (x+y) (f++g) := by
  intro n m log tail done cont
  exact A.thenDo B ij jk (fun rs len _ => cont rs len trivial)

theorem Piece.run {n m : Nat} {log : List Record} {tail : List Act} {done : List Record → Prop}
    (P : Piece t i j a b x f R)
    (cont : ∀ rs : List Record, rs.length = f.length → R m rs →
      (script t done).Walk t (round 2) n j (m+x) b tail (rs.reverse ++ log)) :
    (script t done).Walk t (round 2) (n+(j-i)) i m a (f++tail) log := P cont

theorem Piece.pick (h : Active D t) {d p r : Reg}
    (hp : Nat.blt (i+2) 3164 = true)
    (hc : backward.line i = (none,.elect d p (.imm full)))
    (neg : backward.line (i+1) = (none,.alu (.not 1) r [.reg p]))
    (branch : backward.line (i+2) = (some (r,true),.bra j))
    (ij : i+2 < j)
    (retain : Keeps ((r,ind (¬lane t = leader D t))::(p,ind (lane t = leader D t))::
      (d,leader D t)::a) a)
    (body : Piece t (i+3) j a a 0 f) :
    Piece t i j a a 1 (picked D t i f) := by
  intro n m log tail done cont
  have small := Nat.blt_eq.mp hp
  rw [show n+(j-i) = n+(j-(i+3))+3 by omega]
  refine election h (Nat.blt_eq.mpr (by omega)) hc ?_
  intro u
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) neg (ns:=[ind (lane t = leader D t)])
    (by simp [vals,opd]) rfl rfl ind_not ?_
  have test : ind (¬lane t = leader D t) = 0 ↔ lane t = leader D t := by simp [ind]
  change (script t done).Walk t (round 2) _ _ _ _ (gate _ f ++ tail) _
  by_cases ok : lane t = leader D t
  · rw [gate,ite_eq_left ok]
    refine Go.past h.text hp branch (w:=ind (¬lane t = leader D t)) (by simp)
      (test.mpr ok) (Go.sel retain ?_)
    apply body
    intro rs len _
    have next := cont (sync t m i 0 false u []::rs)
      (by simp only [picked,gate,ite_eq_left ok,List.length_cons,len]) trivial
    rw [List.reverse_cons,List.append_assoc] at next
    exact next
  rw [gate,ite_eq_right ok]
  refine Go.taken h.text hp branch (w:=ind (¬lane t = leader D t)) (by simp)
    (mt test.mp ok) (Go.sel retain ?_)
  exact (cont [sync t m i 0 false u []] (by simp [picked,gate,ok]) trivial).mono (by omega)

def extra (t : S.Thread) := if warp t%4 = 0 then 1 else 0

theorem Piece.skip (h : Active D t) {r : Reg}
    (hp : Nat.blt i 3164 = true) (hc : backward.line i = (some (r,true),.bra j))
    (hv : a.lookup r = some (ind (warp t%4 ≠ 0))) (ij : i < j)
    (body : Piece t (i+1) j a a 1 f) :
    Piece t i j a a (extra t) (gate (warp t%4 = 0) f) := by
  intro n m log tail done cont
  rw [show n+(j-i) = n+(j-(i+1))+1 by omega]
  unfold gate extra at cont
  unfold gate
  by_cases ok : warp t%4 = 0
  · simp only [ite_eq_left ok] at cont ⊢
    exact Go.past h.text hp hc hv (by simp [ind,ok]) (body cont)
  simp only [ite_eq_right ok] at cont ⊢
  exact Go.taken h.text hp hc hv (by rw [ind_one ok]; decide)
    ((cont [] rfl trivial).mono (by omega))

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.Piece.pick
#print axioms Lachesis.Backward.Main.Final.Piece.skip
