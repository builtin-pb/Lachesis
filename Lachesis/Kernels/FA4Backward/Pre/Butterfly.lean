import Kernels.FA4Backward.Shuffle
import Kernels.FA4Backward.Pre.Fma
import Kernels.FA4Backward.Pre.Dot

/-! # The thirty-two exchanges of one lane

Each shuffle has a distinct full-mask slot. Keep the actual offer table
until we can identify the other lane by its matching record. The final
two rows reverse the operands of the add. -/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
open Script (partner shuffleRecord ShflReply)
open FA4Causal (G)
open Lachesis.Float (f32)

structure Round where
  u : Told
  other : Nat
  sum : Nat

def site (i : Nat) := 415+2*i
def distance (i : Nat) := 2^(i%4)
def outgoing (r : Nat → Nat → Nat) (w : Nat → Round) (i : Nat) :=
  if i%4 = 0 then r (i/4) 8 else (w (i-1)).sum

variable {S : Launches} (t : S.Thread) (r : Nat → Nat → Nat) (w : Nat → Round)

def exchange (i : Nat) :=
  shuffleRecord t i (site i) (outgoing r w i) (partner t (distance i)) (w i).u

def exchanges (k : Nat) := ((List.range k).map (exchange t r w)).reverse

def operands (i x y : Nat) := if i < 24 then [y,x] else [x,y]

def Added (i : Nat) :=
  (w i).u.ins (partner t (distance i)) = some ⟨site i,(w i).other⟩ ∧
  G .add (operands i (outgoing r w i) (w i).other) (w i).sum

def sums (j : Nat) := (w (4*j+3)).sum

structure Butterflies {A : Type} (p : Script A) (a : Nat → A) : Prop where
  meet : ∀ i < 32, p.meetings (a i) = 1
  shape : ∀ i < 32, ∀ x u, p.shape (a i) i
    (shuffleRecord t i (site i) x (partner t (distance i)) u)
  reply : ∀ i < 32, ∀ s, p.reply (a i) i s → ShflReply s

namespace Butterfly
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {D : Setup S} {A : Type} {p : Script A} {a : Nat → A} {f : List A}
  {t r w} {n i : Nat} {b : Regs} {log : List Record}

private def base (i : Nat) := 520+3*i
private def src (i : Nat) := if i%4 = 0 then 517-3*(i/4) else base (i-1)+2

private theorem lines (hi : i < 32) :
    prepare.line (site i) = (none,.shfl .bfly (base i) (base i+1)
      (.reg (src i)) (.imm (distance i)) (.imm 31) (.imm full)) ∧
    prepare.line (site i+1) = (none,.alu (.flt .add f32 1 .rn false false) (base i+2)
      (if i < 24 then [.reg (base i),.reg (src i)] else [.reg (src i),.reg (base i)])) := by
  interval_cases i <;> exact ⟨rfl,rfl⟩

private theorem low {j d x : Nat} (lt : j < d) :
    ((d,x)::b).lookup j = b.lookup j := by
  simp only [List.lookup_cons,show (j == d) = false by simpa using lt.ne]

private theorem start {j : Nat} (hj : j < 8) :
    (fmaRegs r ++ b).lookup (517-3*j) = some (r j 8) := by
  interval_cases j <;> rfl

private theorem step (h : Active D t) (acts : Butterflies t p a) (hi : i < 32)
    {x : Nat} (hx : b.lookup (src i) = some x)
    (cont : ∀ (z : Round), z.u.ins (partner t (distance i)) = some ⟨site i,z.other⟩ →
      G .add (operands i x z.other) z.sum →
      ∀ b' : Regs, b'.lookup (base i+2) = some z.sum →
      (∀ j < base i, b'.lookup j = b.lookup j) →
      p.Walk t (fun _ => True) n (site (i+1)) (i+1) b' f
        (shuffleRecord t i (site i) x (partner t (distance i)) z.u :: log)) :
    p.Walk t (fun _ => True) (n+2) (site i) i b (a i :: f) log := by
  have tx := D.preText t h.launch
  obtain ⟨sh,add⟩ := lines hi
  have hs : src i < base i := by unfold src base; split <;> omega
  refine Script.shfl tx (Nat.blt_eq.mpr (by unfold site; omega)) sh hx
    (Script.bfly t _) (acts.meet i hi) (acts.shape i hi x)
    (fun _ => acts.reply i hi _) ?_
  intro u y he _
  refine Go.any (ns:=operands i x y) tx (Nat.blt_eq.mpr (by unfold site; omega)) add ?_ ?_
    (AluOp.exists_result _ (by decide) _) ?_
  · unfold operands
    split <;> simp only [vals,opd,low hs,low (show src i < base i+1 by omega),
      low (show base i < base i+1 by omega),hx] <;> simp
  · split <;> rfl
  intro z hz
  rw [show site i + 1 + 1 = site (i+1) by unfold site; omega]
  refine cont ⟨u,y,z⟩ he hz _ ?_ ?_
  · simp
  intro j hj
  rw [low (by omega),low (by omega),low hj]

/-- A later step never changes an earlier exchange, including its
incoming value at the start of a group of four. -/
private theorem unchanged {k : Nat} {z : Round} (h : i ≤ k) :
    outgoing r (fun j => if j = k then z else w j) i = outgoing r w i := by
  by_cases e : i%4 = 0
  · simp only [outgoing,ite_eq_left e]
  have lt : i-1 ≠ k := by omega
  simp only [outgoing,ite_eq_right e,ite_eq_right lt]

private theorem push {k : Nat} {z : Round} :
    exchanges t r (fun j => if j = k then z else w j) (k+1) =
      shuffleRecord t k (site k) (outgoing r w k) (partner t (distance k)) z.u ::
      exchanges t r w k := by
  have eq : (List.range k).map (exchange t r (fun j => if j = k then z else w j)) =
      (List.range k).map (exchange t r w) := by
    refine List.map_congr_left fun i hi => ?_
    have lt := List.mem_range.mp hi
    simp only [exchange,unchanged lt.le,ite_eq_right lt.ne]
  rw [exchanges,List.range_succ,List.map_append,eq,List.reverse_append,List.map_singleton,
    List.reverse_singleton]
  simp only [exchange,unchanged (le_refl k),ite_true,exchanges,List.singleton_append]

private theorem scan (h : Active D t) (acts : Butterflies t p a)
    (r : Nat → Nat → Nat) (k : Nat) (hk : k ≤ 32)
    (cont : ∀ (w : Nat → Round) (b' : Regs), (∀ i < k, Added t r w i) →
      (∀ i < k, b'.lookup (base i+2) = some (w i).sum) →
      (∀ j < 520, b'.lookup j = (fmaRegs r ++ b).lookup j) →
      p.Walk t (fun _ => True) n (site k) k b' f (exchanges t r w k ++ log)) :
    p.Walk t (fun _ => True) (n+2*k) 415 0 (fmaRegs r ++ b)
      ((List.range k).map a ++ f) log := by
  induction k generalizing n f with
  | zero =>
    exact cont (fun _ => ⟨.all,0,0⟩) _ (by simp) (by simp) (fun _ _ => rfl)
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append,
      show n+2*k.succ = n+2+2*k by omega]
    refine ih (n:=n+2) (by omega) ?_
    intro w b' done stored keep
    have hx : b'.lookup (src k) = some (outgoing r w k) := by
      unfold src outgoing
      split
      · rw [keep _ (by omega),start (by omega)]
      · exact stored (k-1) (by omega)
    refine step h acts hk hx ?_
    intro z offer sum b'' here old
    have hi : k < 32 := hk
    have next := cont (fun j => if j = k then z else w j) b''
    rw [push] at next
    refine next ?_ ?_ ?_
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
      · simpa only [Added,unchanged lt.le,ite_eq_right lt.ne] using done i lt
      subst i
      simp only [Added,unchanged (le_refl k)]
      exact ⟨offer,sum⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
      · simp only [ite_eq_right lt.ne,old _ (show base i+2 < base k by unfold base; omega),stored i lt]
      subst i
      simpa using here
    intro j hj
    rw [old _ (by unfold base; omega),keep j hj]

theorem walk (h : Active D t) (acts : Butterflies t p a) {u v : Nat} (r : Nat → Nat → Nat)
    (cont : ∀ w, (∀ i < 32, Added t r w i) →
      p.Walk t (fun _ => True) n 479 32 (dotRegs (sums w) ++ saved D t u v) f
        (exchanges t r w 32 ++ log)) :
    p.Walk t (fun _ => True) (n+64) 415 0 (fmaRegs r ++ saved D t u v)
      ((List.range 32).map a ++ f) log := by
  refine scan (n:=n) h acts r 32 le_rfl ?_
  intro w b done stored keep s hs
  refine cont w done s ⟨hs.pc,hs.mt,?_,hs.rest⟩
  intro i x hit
  apply hs.kn
  rw [List.lookup_append] at hit
  cases eq : (dotRegs (sums w)).lookup i with
  | some y =>
    rw [eq] at hit
    cases hit
    have mem := Fma.member eq
    obtain ⟨j,hj,he⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hlt := List.mem_range.mp hj
    rw [show 531+12*j = base (4*j+3)+2 by unfold base; omega]
    exact stored _ (by omega)
  | none =>
    rw [eq] at hit
    have prior : (saved D t u v).lookup i = some x := hit
    have mem := Fma.member prior
    have lt : i < 199 := by
      have h := saved_range D t u v (i,x) mem
      simp only at h
      omega
    have miss : (fmaRegs r).lookup i = none := by
      unfold fmaRegs
      repeat' rw [low (by omega)]
      rfl
    rw [keep i (by omega),List.lookup_append,miss]
    exact prior

end Butterfly
end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.Butterfly.walk
