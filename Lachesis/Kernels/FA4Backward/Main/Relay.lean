import Kernels.FA4Backward.Main.Init
import Kernels.FA4Backward.Main.Work
import Kernels.FA4Backward.Main.Signal

/-! # Warp fourteen publishes dS and returns the two reuse credits

The first election in each turn sends a vote to the issuer. Except
in the final turn the next election returns the copy source to the
peer and the third returns the local operand after the dQ read. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

def residentRelease : Record := ⟨[[.fence (.restricted (.sharedCta false))]],[]⟩

namespace Relay

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m k i : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

def regs (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  [(135,Issuer.rank t*PTX.ctaSharedWindow+1024+104),(131,i),(130,i%2),
    (129,1024+352),(127,work D t)] ++ Init.ready D t

def notifyPeer (t : S.Thread) : Act :=
  .signal (sharedBytes (block t - block t%2) 352 8) .cluster .relaxed 0

def giveBack (t : S.Thread) : Act :=
  .signal (sharedBytes (Issuer.other t) 104 8) .cluster .release 0

def giveLocal (t : S.Thread) : Act :=
  .signal (sharedBytes (block t) 104 8) .cta .release 0

def proxy : Record := ⟨[[.fence (.proxy (.sp .shared))]],[]⟩

def step (D : Setup S) (t : S.Thread) (i : Nat) : List Act :=
  .poll (sharedBytes (block t) 344 8) .cluster (Phase.odd .parity (i%2)) ::
    (picked D t 173 [fixed residentRelease,notifyPeer t] ++
      gate (i+1 < work D t) (picked D t 179 [giveBack t]) ++
      [.poll (sharedBytes (block t) 336 8) .cluster (Phase.odd .parity (i%2))] ++
      gate (i+1 < work D t) (picked D t 185 [fixed proxy,giveLocal t]))

def mid (D : Setup S) (t : S.Thread) (i k : Nat) : Regs :=
  [(137,ind (k = 0)),(135,Issuer.rank t*PTX.ctaSharedWindow+1024+104),(131,i+1),
    (130,i%2),(129,1024+352),(127,work D t)] ++ Init.ready D t

theorem signal (h : Active D t) : Span t 173 178 2 2
    (mid D t i k) (mid D t i k) 1 (picked D t 173 [fixed residentRelease,notifyPeer t]) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine fixed_step h rfl rfl (fun _ _ _ _ => rfl) (by simp [Simple,residentRelease]) ?_
  refine h.arrive rfl rfl (addr:=1024+352) rfl rfl rfl
    (h.mbar_zero (p:=352) (by decide) rfl) (by decide) ?_
  intro u v
  exact Go.sel (by trivial) (cont _)

theorem answer (h : Active D t) : Span t 179 183 2 2
    (mid D t i k) (mid D t i k) 1 (picked D t 179 [giveBack t]) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  have hr : Issuer.rank t < 2 := by unfold Issuer.rank; omega
  have disp := ofInt_add (w:=32) (a:=Issuer.rank t * PTX.ctaSharedWindow + 1024 + 104)
    (j:=0) (b:=Issuer.rank t * PTX.ctaSharedWindow + 1024 + 104) (by omega) (by unfold PTX.ctaSharedWindow; omega)
  refine h.arrive rfl rfl (addr:=Issuer.rank t*PTX.ctaSharedWindow+1024+104) (congrArg some disp) rfl rfl
    (h.cluster_mbar hr (p:=104) (by decide) rfl) (by decide) ?_
  intro u v
  exact Go.sel (by trivial) (cont _)

theorem localCredit (h : Active D t) : Span t 185 190 2 2
    (mid D t i k) (mid D t i k) 1 (picked D t 185 [fixed proxy,giveLocal t]) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine fixed_step h rfl rfl (fun _ _ _ _ => rfl) (by simp [Simple,proxy]) ?_
  have disp := ofInt_add (w:=32) (a:=base t+104) (j:=0) (b:=base t+104) (by omega) (h.shared_lt (p:=104) (by decide))
  refine h.arrive rfl rfl (addr:=base t+104) (congrArg some disp) rfl rfl
    (h.shared_mbar (p:=104) (by decide) rfl) (by decide) ?_
  intro u v
  exact Go.sel (by trivial) (cont _)

def actions (D : Setup S) (t : S.Thread) (i k : Nat) : List Act :=
  (List.range' i k).flatMap (step D t)

theorem loop (h : Active D t) (len : i+k+1 = work D t)
    (cont : ∀ j l, (script t done).Walk t (round 2) n 1610 j (Init.ready D t) f l) :
    (script t done).Walk t (round 2) (n+22*(k+1)) 170 m (regs D t i)
      (actions D t i (k+1) ++ f) log := by
  induction k using Nat.strong_induction_on generalizing i m log with
  | ind k ih =>
    rw [show n+22*(k+1) = n+22*k+22 by omega]
    have adv : actions D t i (k+1) = step D t i ++ actions D t (i+1) k := by
      simp only [actions,List.range'_succ,List.flatMap_cons]
    rw [adv,List.append_assoc,step,List.cons_append]
    simp only [List.append_assoc,List.singleton_append]
    have addr : opd (block t%2*PTX.ctaSharedWindow) (regs D t i) (.disp 75 32 0) =
        some (base t+344) := by
      have bound := h.shared_lt (p:=344) (by decide)
      exact congrArg some (ofInt_add (a:=base t+344) (j:=0) (by omega) bound)
    refine h.poll rfl rfl addr (parity:=i%2) rfl (h.shared_mbar (p:=344) (by decide) rfl) rfl ?_
    intro u
    have small := h.tiles.2
    have next : AluOp.apply (.add 32) [i,1] = i+1 := Nat.mod_eq_of_lt (by omega)
    refine Go.alu h.text rfl rfl rfl rfl rfl next ?_
    have eq : AluOp.apply (.setp .eq 32 false) [i+1,work D t] = ind (k = 0) := by
      rw [a_eq,Nat.mod_eq_of_lt (by omega : i+1 < 2^32),
        Nat.mod_eq_of_lt (by omega : work D t < 2^32)]
      unfold ind
      split <;> split <;> omega
    refine Go.alu h.text rfl rfl rfl rfl rfl eq ?_
    refine Go.sel (b':=mid D t i k) (by trivial) ?_
    refine Span.run (n:=n+22*k+14) (signal h) ?_
    intro l
    refine Span.run (n:=n+22*k+9) (Span.skip (j:=183) (x:=1) h (i+1 < work D t) rfl rfl
      (y:=ind (k=0)) rfl (by simp [ind]; omega) (by decide) (by trivial) (answer h)) ?_
    intro l
    have disp := ofInt_add (w:=32) (a:=base t) (j:=336) (b:=base t+336) (by omega)
      (h.shared_lt (p:=336) (by decide))
    refine h.poll rfl rfl (addr:=base t+336) (congrArg some disp) (parity:=i%2) rfl
      (h.shared_mbar (p:=336) (by decide) rfl) rfl ?_
    intro v
    refine Go.sel (b':=mid D t i k) (by trivial) ?_
    cases k with
    | zero =>
      simp only [gate,show ¬i+1 < work D t by omega,↓reduceIte,List.nil_append]
      refine Go.taken h.text rfl rfl (w:=ind (0 = 0)) rfl (by decide) ?_
      exact Go.sel (by trivial) ((cont _ _).mono (by omega))
    | succ r =>
      simp only [gate,show i+1 < work D t by omega,↓reduceIte]
      refine Go.past h.text rfl rfl (w:=ind (r+1 = 0)) rfl (by simp [ind]) ?_
      refine Span.run (n:=n+22*(r+1)+2) (localCredit h) ?_
      intro _
      refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
      refine Go.jump h.text rfl rfl ?_
      refine Go.sel (b':=regs D t (i+1)) (by trivial) ?_
      exact ih r (by omega) (by omega)

end Relay
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Relay.loop
