import Kernels.DeepSeekRouter.Entrance
import Kernels.DeepSeekRouter.Demand
import Kernels.DeepSeekRouter.Replay
import Kernels.DeepSeekRouter.Words

/-! # The refined responses leave the launch prefix intact

Before publication the instructions load only host fields and the
packed record. Writes to the histogram (including increments) are
unconstrained here. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {k : KLaunch} {i j : Nat} {P : Start H t} {r : Record}
    {v w u : Told} {d : Contribution}

private theorem no_field (a : Region) (c p : Nat) (y : Var) (o n : Nat) :
    paramBytes (S:=S) t.1 y o n ≠ a.word c p := by
  intro h
  have e := congrArg (fun ls => ls[0]?) h
  cases n <;> simp [Region.word,Region.bytes,Region.byte,Dispatch.paramBytes] at e

theorem Initial.no_shared {a : Access Location Empty .thread}
    (h : Initial t k d i a) (u : Region) (c p : Nat) (v : Val) :
    a ≠ ⟨u.word c p,.read .weak .ret v⟩ := by
  intro eq
  obtain ⟨fp,op⟩ := Access.mk.inj eq
  cases h with
  | field => exact no_field (t:=t) _ _ _ _ _ _ fp
  | packed =>
    have hm : u.byte c (4*p+0) ∈ u.word c p := Region.mem.mpr ⟨0,by decide,rfl⟩
    rw [← fp] at hm
    obtain ⟨_,_,never⟩ := Producer.array_heap hm
    cases (Prod.mk.inj never).2
  | _ => cases op

namespace Publisher
variable (D : Publisher P)

theorem demand (V : Values A.ℓ) (hi : i < D.d.arrived t A.ℓ)
    (ok : Intake (S:=S) t (P.recd i)) : Demand V t (P.recd i) := by
  refine ⟨ok,?_,?_⟩
  · intro j a c p val hit
    rcases (D.path.path.at_step (Nat.zero_le _) hi).2 with quiet|h
    · rw [quiet] at hit; cases hit
    have ini := (initial_access h (stage:=0) (a:=⟨a.word c p,.read .weak .ret val⟩)
      ⟨j,hit⟩ rfl).2
    exact (ini.no_shared _ _ _ _ rfl).elim
  intro n _ x u eq
  let b := exchange_named (S:=S) t (5+n) (1017+4*n) x (source .up (tid t) (2^n) 0) u
  rw [← eq] at b
  have hit := b.first
  have meet : Warp.MeetR (P.recd i) _ _ _ := ⟨0,0,hit⟩
  obtain ⟨_,loc,_⟩ := AllReduce.Meet.advance (P.next i (D.path.path.at_step (Nat.zero_le _) hi).1) meet
  have ord := (same_place loc.symm).2.2
  have lt := strict (P:=P) meet (fun j _ h => (D.path.path.at_step (Nat.zero_le _) h).1) hi
  rw [D.path.here.mt] at lt
  omega

theorem replay (V : Values A.ℓ) {z} (tail : P.Tail z) (le : D.d.arrived t A.ℓ ≤ P.cut) :
    ∃ U : H.Prefix t (Demand V t), P.Keeps U (D.d.arrived t A.ℓ) ∧ U.Tail z ∧
      Segment U.toTrack 0 (D.d.arrived t A.ℓ) 782 2 0 (D.d.retained t A.ℓ)
        (headEvents t A.ℓ D.first D.block D.d) := by
  obtain ⟨U,h,s⟩ := P.replay (Demand V t) tail le (fun _ hi => D.demand V hi)
    (fun _ v => v.toIntake)
  exact ⟨U,h,s,h.walk D.path.toWalk,by rw [h.atState _ le_rfl]; exact D.path.phase⟩

end Publisher
end Lachesis.Router.Cluster
