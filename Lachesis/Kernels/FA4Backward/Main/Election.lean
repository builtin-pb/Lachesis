import Kernels.FA4Backward.Main.Meeting
import Proofs.Kit.Flow.Arith

/-! # Elections and broadcasts in the main grid

The chosen lane is the launch's choice in this block and warp. This
number is the same for all full-mask elections here. Each broadcast
returns the operand the lanes agreed on. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread}
    {n pc d pred m x : Nat} {log : List Record} {f : List Act}
    {K : State → Prop} {b : Regs} {done : List Record → Prop}

def leader (D : Setup S) (t : S.Thread) := D.M.ℓ.leader (block t) (warp t) full % 32

theorem Active.elected (h : Active D t) :
    (S.prog.env t).elected full = some (⟨leader D t, Nat.mod_lt _ (by decide)⟩ : Fin 32) := by
  have hi := (D.main_bounds t h.launch).1
  have room : tid t/32*32 + 32 ≤ (job t).ℓ.nthreads := by rw [h.threads]; omega
  have localEq := (job t).ℓ.env_elected (job t).d (block t) room
  have eq : D.M.ℓ.leader (block t) (warp t) full = (job t).ℓ.leader (block t) (warp t) full :=
    by rw [D.main t h.launch]
  unfold leader
  simp only [eq]
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> exact localEq

theorem Active.leader_unique (h : Active D t) :
    ∃! u : S.Thread, SameWarp t u ∧ lane u = leader D u := by
  have hi := (D.main_bounds t h.launch).1
  have small : 32*warp t+leader D t < (job t).ℓ.nthreads := by
    rw [h.threads]
    unfold warp leader
    omega
  let u : S.Thread := ⟨t.1,t.2.1,⟨_,small⟩⟩
  have tidEq : tid u = 32*warp t+leader D t := rfl
  have wu : warp t = warp u := by unfold warp leader at *; omega
  have lead : lane u = leader D u := by
    unfold leader
    rw [← wu]
    change lane u = leader D t
    unfold lane leader at *
    omega
  refine ⟨u,⟨⟨rfl,rfl,wu⟩,lead⟩,?_⟩
  rintro v ⟨⟨a,bl,wp⟩,lv⟩
  have we : warp v = warp u := wp.symm.trans wu
  have same : lane v = lane u := by
    rw [lv,lead,leader,leader,we,← bl]
  exact Setup.thread_ext a.symm bl.symm (by unfold warp at we; unfold lane at same; omega)

def elect (t : S.Thread) (pc : Nat) := together t pc false (fun _ => [])

theorem election (h : Active D t) (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.elect d pred (.imm full)))
    (cont : ∀ u, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1)
      ((pred,ind (lane t = leader D t))::(d,leader D t)::b) f
      (sync t m pc 0 false u [] :: log)) :
    (script t done).Walk t K (n+1) pc m b (elect t pc :: f) log := by
  refine collective (K':=K) h hp hc rfl false (fun _ => []) (fun _ => simple_empty) ?_ cont
  intro s hs
  refine ⟨_,((hs.set d (leader D t)).set pred (ind (lane t = leader D t))).next,?_⟩
  intro u v
  change ((S.prog.env t).elected full).bind _ = _
  rw [h.elected,Option.bind_some]
  simp only [Fin.ext_iff,lane_val,ind,eq_comm]

theorem announce (h : Active D t) {src : Src Reg} (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.shfl .idx d pred src (.imm 0) (.imm 31) (.imm full)))
    (hv : opd (block t%2*PTX.ctaSharedWindow) b src = some x) (hx : x < 2^32)
    (cont : ∀ u, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1)
      ((pred,1)::(d,x)::b) f (shuffleRecord t m pc x 0 u :: log)) :
    (script t done).Walk t K (n+1) pc m b (.broadcast pc x :: f) log := by
  refine Script.shfl h.text hp hc hv (idx_zero t) rfl (fun u => ⟨u,rfl⟩) ?_ ?_
  · intro u yes l o ins he j
    exact ⟨_,yes _ rfl _ _ _ he j⟩
  intro u y hy yes
  have eq := yes _ rfl _ _ _ shuffle_head (0 : Fin 32)
  rw [hy,Nat.mod_eq_of_lt hx] at eq
  obtain rfl : y = x := congrArg Offer.arg (Option.some.inj eq)
  exact cont u

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.election
#print axioms Lachesis.Backward.Main.announce
