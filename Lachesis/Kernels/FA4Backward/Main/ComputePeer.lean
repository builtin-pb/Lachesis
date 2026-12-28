import Kernels.FA4Backward.Main.ComputeCopy
import Kernels.FA4Backward.Main.ComputeRead

/-! # Once per tile from thread 256

The thread that adds the expected count in the peer also issues
the transfer of the opposite half. It uses the sender's rank
to select the destination half and the other rank as address window. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Final (Piece)

private theorem across (h : Active D t) {b : Regs} {d a pc p : Nat}
    (hp : p < 231424)
    (lo : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.mapa d (.reg a) (.reg 2491)))
    (ha : b.lookup a = some (base t+p)) (hr : b.lookup 2491 = some (Issuer.rank t))
    (cont : (script t done).Walk t (round 2) n (pc+1) m ((d,remote t p)::b) f log) :
    (script t done).Walk t (round 2) (n+1) pc m b f log := by
  have step (s : State) (hs : At (round 2) s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.mapa d (.reg a) (.reg 2491)) =
        some (⟨[],[]⟩,(s.set d (remote t p)).adv) := by
    simp only [Instr.step,TState.val,hs.kn ha,hs.kn hr,Option.bind_eq_bind,Option.bind_some,
      h.mapa (other_lt t) hp]
    rfl
  refine Go.silent (pc':=pc+1) h.text lo hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans eq))
  exact ⟨rfl,_,(hs.set _ _).next,cont⟩

def r2740 (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  (2234,tid t) :: rest D t i

def a2743 (t : S.Thread) : List Act :=
  [fixed proxy,.signal (sharedBytes (block t) 344 8) .cta .release 0,
    .signal (sharedBytes (Issuer.other t) 344 8) .cluster .relaxed 16384,copy t]

def a2740 (t : S.Thread) := gate (tid t%256 = 0) (a2743 t)

theorem disp (t : S.Thread) {p : Nat} (hp : p < 231424) :
    some (ofInt 32 ((remote t p : Int)+0)) = some (remote t p) := by
  have r := other_lt t
  exact congrArg some (ofInt_add (by omega) (by unfold remote PTX.ctaSharedWindow; omega))

theorem s2743 (h : Active D t) :
    Piece t 2719 2733 (r2740 D t i) (rest D t i) 0 (a2743 t) := by
  intro n m log f done cont
  have hs : AluOp.apply (.shl 32) [block t%2,14] = 16384*(block t%2) := by
    rw [a_shl (P:=16384) rfl]; omega
  have ha : AluOp.apply (.add 32) [base t+16384*(block t%2),181248] =
      base t + landing t := by
    rw [a_add,show base t+16384*(block t%2)+181248 = base t + landing t by unfold landing;omega]
    exact Nat.mod_eq_of_lt (h.shared_lt (by have := room t; omega))
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=344) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl hs ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=16384*(block t%2)) (by omega)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl ha ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=132096) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=16384) rfl ?_
  refine plain h rfl rfl ?_
  refine h.arrive rfl rfl (addr:=base t+344) (Load.localDisp h (p:=344) (by decide)) rfl rfl
    (h.shared_mbar (p:=344) (by decide) rfl) (by decide) ?_
  intro result token
  refine h.arrive rfl rfl (addr:=peer t) (disp t (p:=344) (by decide)) rfl rfl
    (h.cluster_mbar (other_lt t) (p:=344) (by decide) rfl) (by decide) ?_
  intro u v
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=Issuer.rank t)
    (a_flip (Nat.mod_lt _ Nat.two_pos) (by decide)) ?_
  have fit : landing t < 231424 := by have := room t; omega
  refine across h fit rfl rfl rfl rfl ?_
  refine across h (p:=344) (by decide) rfl rfl rfl rfl ?_
  refine issue h rfl rfl (disp t fit) (Load.localDisp h (p:=132096) (by decide))
    (disp t (p:=344) (by decide)) rfl ?_
  intro w
  exact Go.sel (b':=rest D t i) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
    (cont [proxy,signalRecord (sharedBytes (block t) 344 8) .cta .release 0 result,
      signalRecord (sharedBytes (Issuer.other t) 344 8) .cluster .relaxed 16384 u,
      copyRecord t w] rfl trivial)

theorem s2740 (h : Active D t) :
    Piece t 2716 2733 (r2740 D t i) (rest D t i) 0 (a2740 t) := by
  intro n m log f done cont
  have low : AluOp.apply (.and 32) [tid t,255] = tid t%256 :=
    a_low (k:=8) rfl (by decide)
  have ne : AluOp.apply (.setp .ne 32 false) [tid t%256,0] = ind (tid t%256≠0) := by
    rw [a_ne,Nat.mod_eq_of_lt (by omega : tid t%256 < 2^32)]
    rfl
  refine Go.alu h.text rfl rfl rfl rfl rfl low ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl ne ?_
  unfold a2740 gate at cont ⊢
  by_cases e : tid t%256 = 0
  · rw [ite_eq_left e] at cont ⊢
    refine Go.past h.text rfl rfl (w:=ind (tid t%256 ≠ 0)) rfl (by simp [ind,e]) ?_
    exact Go.sel (b':=r2740 D t i) (by trivial) (s2743 h cont)
  rw [ite_eq_right e] at cont ⊢
  refine Go.taken h.text rfl rfl (w:=ind (tid t%256 ≠ 0)) rfl (by simp [ind,e]) ?_
  exact Go.sel (b':=rest D t i) (by trivial) ((cont [] rfl trivial).mono (by omega))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s2740
