import Kernels.FA4SplitContext.CombineStart
import Kernels.FA4SplitContext.CombineForecast

/-! # Inverting the output addresses

The LSE is stored by one lane in a warp, the output by every lane in
two words. A byte of either result determines its request, thread and
word. No stride assumption on adjacent requests is needed.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front
variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {b b' j j' off off' i i' : Nat} {x : Buffer}

inductive Target (c : Call) (t : S.Thread) (b : Nat) : Buffer → Nat → Nat → Prop where
  | lse (lead : t.2.2.val%32 = 0) :
      Target c t b .lse (4*c.logIndex (token c t b) (head c t b) 0) 0
  | out (d : Nat) (small : d < 2) :
      Target c t b .out (2*c.vector (token c t b) (head c t b) (4*(t.2.2.val%32)) 0 + 4*d) d

variable (H : History c S p f a)
include H

theorem assigned (A : Active c t b) :
    head c t b < 16 ∧ flat c t b % c.nq b < c.nq b ∧ token c t b < c.queries ∧
      2*c.q b + (head c t b * c.nq b + flat c t b % c.nq b)/8 = t.2.1.val ∧
      (head c t b * c.nq b + flat c t b % c.nq b)%8 = t.2.2.val/32 :=
  decode H.contract A.request A.lo A.hi (w:=t.2.2.val/32)
    (by have := (H.combine_thread A.third).1; omega)

theorem assigned_unique (A : Active c t b) (B : Active c u b')
    (row : token c t b = token c u b') (hd : head c t b = head c u b')
    (lane : t.2.2.val%32 = u.2.2.val%32) : b = b' ∧ t = u := by
  obtain ⟨_,ha,_,xa,wa⟩ := assigned H A
  obtain ⟨_,hb,_,xb,wb⟩ := assigned H B
  obtain ⟨rfl,eq⟩ := H.contract.query_inj A.request ha B.request hb row
  rw [hd,eq] at xa wa
  exact ⟨rfl,same_thread (A.third.trans B.third.symm) (xa.symm.trans xb) (by omega)⟩

theorem target_size (A : Active c t b) (T : Target c t b x off j) : off + 4 ≤ c.bytes x := by
  obtain ⟨hh,_,hr,_⟩ := assigned H A
  cases T with
  | lse =>
    change _ ≤ 64*c.queries
    have le := Nat.mul_le_mul_right c.queries (show head c t b+1 ≤ 16 from hh)
    rw [Nat.succ_mul] at le
    rw [Call.logIndex,Nat.mul_zero,Nat.zero_add]
    omega
  | out d small =>
    change _ ≤ 4096*c.queries
    rw [Call.vector,Nat.zero_mul,Nat.zero_add]
    omega

theorem target_unique (A : Active c t b) (B : Active c u b')
    (T : Target c t b x off j) (V : Target c u b' x off' j')
    (hi : i < 4) (hi' : i' < 4) (eq : off+i = off'+i') :
    b = b' ∧ t = u ∧ j = j' ∧ off = off' := by
  obtain ⟨hh,_,hr,_⟩ := assigned H A
  obtain ⟨hh',_,hr',_⟩ := assigned H B
  cases T with
  | lse lead =>
    cases V with
    | lse lead' =>
      have same : c.logIndex (token c t b) (head c t b) 0 =
          c.logIndex (token c u b') (head c u b') 0 := by omega
      obtain ⟨row,hd,_⟩ := Call.logIndex_inj hr hh hr' hh' same
      obtain ⟨rfl,rfl⟩ := assigned_unique H A B row hd (lead.trans lead'.symm)
      exact ⟨rfl,rfl,rfl,rfl⟩
  | out d small =>
    cases V with
    | out d' small' =>
      have same : c.vector (token c t b) (head c t b) (4*(t.2.2.val%32)) 0 =
          c.vector (token c u b') (head c u b') (4*(u.2.2.val%32)) 0 := by
        unfold Call.vector at eq ⊢
        omega
      obtain ⟨row,hd,col,_⟩ := Call.vector_inj hr hh (by omega) hr' hh' (by omega) same
      obtain ⟨rfl,rfl⟩ := assigned_unique H A B row hd (by omega)
      exact ⟨rfl,rfl,by omega,by omega⟩

end Lachesis.FA4SplitContext.Combine
