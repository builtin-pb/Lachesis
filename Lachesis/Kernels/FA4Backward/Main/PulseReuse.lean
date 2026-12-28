import Kernels.FA4Backward.Main.PulseArr

/-! # Reuse of internal counters

On the three successive full and empty handshakes choose a credit
from the rank holding the full counter. For the dS exchange use the
peer credit for a remote arm and the local dQ credit for a local vote. No hypothesis about the
completion of the execution or the outcome of future waits is used. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

variable {P : Ring.Plan Word H.E}

theorem Arr.reuse (h : Arr D H pos w (i+1) k a)
    (onWord : ∀ ⦃c p j r e⦄, p ∈ offsets → P.arr (.mb c p) j r e →
       Arr D H pos (.mb c p) j r e)
    (embed : ∀ ⦃w j q⦄, Wait D H pos w j q → P.wait w j q)
    (prev : P.Previous Word.mode H.X a) :
    ∃ q, P.wait w (i+1) q ∧ H.X.Before q a := by
  have hear {e : H.E} {b p n : Nat} (heard : Heard D H pos e b p n) :
      ∃ q, P.wait (.mb b p) n q ∧ H.X.Before q e :=
    heard.imp fun _ g => ⟨embed g.1,g.2⟩
  obtain ⟨c,p,rfl,port,anchor,rep⟩ : ∃ c p, w = .mb c p ∧ p ∈ offsets ∧
      (p ∈ [72,88,96,152,352] → c%2 = 0) ∧ p ∉ [112,120,296,328] := by
    obtain ⟨t,p,c,s,eq,_⟩ := h
    exact ⟨c,p,eq,s.port,s.anchor,fun e => Nat.succ_ne_zero _ (s.single e)⟩
  have paid {d j : Nat} (seen : ∃ q, P.wait (.mb d 104) (j+1) q ∧ H.X.Before q a) :
      ∃ q, P.wait (.mb d 336) (j+1) q ∧ H.X.Before q a :=
    prev.hop seen (Nat.lt_succ_self j) (p:=0) (show 0 < 2 by decide)
      fun _ e => hear (b:=d) (p:=336) (n:=j+1) (onWord (by decide : 104 ∈ offsets) e).prior
  have issues {d j : Nat} (seen : ∃ q, P.wait (.mb d 336) (j+1) q ∧ H.X.Before q a) :
      (∃ q, P.wait (.mb (base d) 96) (j+1) q ∧ H.X.Before q a) ∧
      (∃ q, P.wait (.mb (base d) 352) (j+1) q ∧ H.X.Before q a) := by
    have both {e} (he : P.arr (.mb d 336) j 0 e) :
        Heard D H pos e (base d) 96 (j+1) ∧ Heard D H pos e (base d) 352 (j+1) :=
      (onWord (by decide : 336 ∈ offsets) he).prior
    exact ⟨prev.hop seen (Nat.lt_succ_self j) (p:=0) (by exact Nat.zero_lt_one)
      fun _ e => hear (both e).1,prev.hop seen (Nat.lt_succ_self j) (p:=0) (by exact Nat.zero_lt_one)
      fun _ e => hear (both e).2⟩
  have fromStage {d} (seen : ∃ q, P.wait (.mb (base d) 96) (i+2) q ∧ H.X.Before q a) :
      ∃ q, P.wait (.mb d 104) (i+1) q ∧ H.X.Before q a := by
    refine prev.hop seen (Nat.lt_succ_self (i+1)) (p:=8*(d%2)) (show 8*(d%2) < 16 by omega) ?_
    intro e post
    have pr : Heard D H pos e (base d+8*(d%2)/8) 104 (i+1) :=
      (onWord (by decide : 96 ∈ offsets) post).prior
    rw [show base d+8*(d%2)/8 = d by unfold base; omega] at pr
    exact hear pr
  have fromFill {d} (seen : ∃ q, P.wait (.mb d 344) (i+2) q ∧ H.X.Before q a) :
      ∃ q, P.wait (.mb d 104) (i+1) q ∧ H.X.Before q a :=
    prev.hop seen (Nat.lt_succ_self (i+1)) (p:=1) (show 1 < 3 by decide)
      fun _ e => hear (b:=d) (p:=104) (n:=i+1) (onWord (by decide : 344 ∈ offsets) e).prior
  have relay {d} (seen : ∃ q, P.wait (.mb (base d) 352) (i+1) q ∧ H.X.Before q a) :
      ∃ q, P.wait (.mb d 344) (i+1) q ∧ H.X.Before q a := by
    refine prev.hop seen (Nat.lt_succ_self i) (p:=d%2) (show d%2 < 2 by omega) ?_
    intro e post
    have pr : Heard D H pos e (base d+d%2) 344 (i+1) :=
      (onWord (by decide : 352 ∈ offsets) post).prior
    rw [show base d+d%2 = d by unfold base; omega] at pr
    exact hear pr
  have back : peer (peer c) = c := by unfold peer base; omega
  have cases_ : p = 64 ∨ p = 72 ∨ p = 80 ∨ p = 88 ∨ p = 144 ∨ p = 152 ∨
      p = 96 ∨ p = 352 ∨ p = 104 ∨ p = 344 ∨ p = 336 := by
    simp [offsets] at port rep
    omega
  rcases cases_ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ready : Heard D H pos a (base c) 72 (i+1) := h.prior
    refine prev.hop (hear ready) (Nat.lt_succ_self i) (p:=8*(c%2)) ?_ ?_
    · change 8*(c%2) < 16
      omega
    intro e pay
    have prior : Heard D H pos e (base c+8*(c%2)/8) 64 (i+1) :=
      (onWord (by decide : 72 ∈ offsets) pay).prior
    rw [show base c+8*(c%2)/8 = c by unfold base; omega] at prior
    exact hear prior
  · have ready : Heard D H pos a (c+k/8) 64 (i+1+1) := h.prior
    refine prev.hop (hear ready) (Nat.lt_succ_self (i+1)) (p:=0) (by exact Nat.zero_lt_one) ?_
    intro e pay
    have prior : Heard D H pos e (base (c+k/8)) 72 (i+1) :=
      (onWord (by decide : 64 ∈ offsets) pay).prior
    have small : k < 16 := h.bounds
    have even := anchor (by decide)
    rw [show base (c+k/8) = c by unfold base; omega] at prior
    exact hear prior
  · have ready : Heard D H pos a (base c) 88 (i+1) := h.prior
    refine prev.hop (hear ready) (Nat.lt_succ_self i) (p:=8*(c%2)) ?_ ?_
    · change 8*(c%2) < 16
      omega
    intro e pay
    have prior : Heard D H pos e (base c+8*(c%2)/8) 80 (i+1) :=
      (onWord (by decide : 88 ∈ offsets) pay).prior
    rw [show base c+8*(c%2)/8 = c by unfold base; omega] at prior
    exact hear prior
  · have ready : Heard D H pos a (c+k/8) 80 (i+1+1) := h.prior
    refine prev.hop (hear ready) (Nat.lt_succ_self (i+1)) (p:=0) (by exact Nat.zero_lt_one) ?_
    intro e pay
    have prior : Heard D H pos e (base (c+k/8)) 88 (i+1) :=
      (onWord (by decide : 80 ∈ offsets) pay).prior
    have small : k < 16 := h.bounds
    have even := anchor (by decide)
    rw [show base (c+k/8) = c by unfold base; omega] at prior
    exact hear prior
  · have ready : Heard D H pos a (base c) 152 (i+1) := h.prior
    refine prev.hop (hear ready) (Nat.lt_succ_self i) (p:=4*(c%2)) ?_ ?_
    · change 4*(c%2) < 8
      omega
    intro e pay
    have prior : Heard D H pos e (base c+4*(c%2)/4) 144 (i+1) :=
      (onWord (by decide : 152 ∈ offsets) pay).prior
    rw [show base c+4*(c%2)/4 = c by unfold base; omega] at prior
    exact hear prior
  · have ready : Heard D H pos a (c+k/4) 144 (i+1+1) := h.prior
    refine prev.hop (hear ready) (Nat.lt_succ_self (i+1)) (p:=0) (by exact Nat.zero_lt_one) ?_
    intro e pay
    have prior : Heard D H pos e (base (c+k/4)) 152 (i+1) :=
      (onWord (by decide : 144 ∈ offsets) pay).prior
    have small : k < 8 := h.bounds
    have even := anchor (by decide)
    rw [show base (c+k/4) = c by unfold base; omega] at prior
    exact hear prior
  · have pr : Heard D H pos a (c+k/8) 104 (i+1) := h.prior
    have small : k < 16 := h.bounds
    have even := anchor (by decide)
    have done := (issues (paid (hear pr))).1
    rwa [show base (c+k/8) = c by unfold base; omega] at done
  · have pr : Heard D H pos a (c+k) 344 (i+2) := h.prior
    have small : k < 2 := h.bounds
    have even := anchor (by decide)
    have done := (issues (paid (fromFill (hear pr)))).2
    rwa [show base (c+k) = c by unfold base; omega] at done
  · have small : k < 2 := h.bounds
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · have pr : Heard D H pos a c 336 (i+2) := h.prior
      exact fromStage (d:=c) (issues (hear pr)).1
    have pr : Heard D H pos a (peer c) 344 (i+2) := h.prior
    refine prev.hop (hear pr) (Nat.lt_succ_self (i+1)) (p:=0) (show 0 < 3 by decide) ?_
    intro e post
    have prevWait : Heard D H pos e (peer (peer c)) 104 (i+1) :=
      (onWord (by decide : 344 ∈ offsets) post).prior
    rw [back] at prevWait
    exact hear prevWait
  · have pr : Heard D H pos a (if k = 1 then c else peer c) 104 (i+1) := h.prior
    split at pr
    · exact relay (d:=c) (issues (paid (hear pr))).2
    refine prev.hop (hear pr) (Nat.lt_succ_self i) (p:=1) (show 1 < 2 by decide) ?_
    intro e post
    have prevWait : Heard D H pos e (peer (peer c)) 344 (i+1) :=
      (onWord (by decide : 104 ∈ offsets) post).prior
    rw [back] at prevWait
    exact hear prevWait
  have pr : Heard D H pos a (base c) 96 (i+2) ∧ Heard D H pos a (base c) 352 (i+2) := h.prior
  exact paid (fromStage (d:=c) (hear pr.1))

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Arr.reuse
