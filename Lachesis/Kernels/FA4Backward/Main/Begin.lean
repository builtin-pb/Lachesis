import Kernels.FA4Backward.Main.Maps
import Kernels.FA4Backward.Main.Election

/-! # The main launch through the loader's tensor map prefetch

Every warp broadcasts the window-relative base and its warp number.
Only the chosen lane of warp 13 does the seven prefetches. The first
barrier preparation then starts with the same registers for all roles,
and one extra rendezvous for the loader. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {n : Nat} {f : List Act}
    {endLog : List Record → Prop} {l : List Record}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def round (k : Nat) (s : State) := s.clu = k

def headerActs (t : S.Thread) : List Act :=
  [.localStep (· = Entry.start),.broadcast 25 (block t%2*PTX.ctaSharedWindow+1024),
    .broadcast 28 (warp t),.broadcast 29 (warp t)]

def startRegs (D : Setup S) (t : S.Thread) : Regs :=
  [(43,ind (warp t ≠ 13)),(42,2-block t%2),(41,block t%2),(38,warp t),(36,warp t),(34,tid t),
   (32,block t%2*PTX.ctaSharedWindow+1024),(30,5505024),(29,5242880),
   (28,4980736),(27,4718592),(26,4456448),(25,4194304),(24,3932160)] ++
    Entry.mainRegs D.c t

def loader (t : S.Thread) := if warp t = 13 then [elect t 35] else []

def firstSlot (t : S.Thread) := if warp t = 13 then 4 else 3

private theorem choose (h : Active D t)
    (cont : ∀ l', (script t endLog).Walk t (round 0) n 73 (firstSlot t) (startRegs D t) f l') :
    (script t endLog).Walk t (round 0) (n+39) 34 3 (startRegs D t) (loader t ++ f) l := by
  have tx := h.text
  by_cases load : warp t = 13
  · rw [loader,ite_eq_left load,List.singleton_append]
    refine Go.past tx rfl rfl (w:=ind (warp t ≠ 13)) rfl (ind_zero (by simp [load])) ?_
    refine election (n:=n+37) h rfl rfl ?_
    intro u
    refine Go.alu tx rfl rfl rfl rfl rfl ind_not ?_
    have next := cont (sync t 3 35 0 false u [] :: l)
    rw [firstSlot,ite_eq_left load] at next
    have clean : (script t endLog).Walk t (round 0) n 73 4
        ((46,ind (¬lane t = leader D t))::(45,ind (lane t = leader D t))::(44,leader D t)::
          startRegs D t) f (sync t 3 35 0 false u [] :: l) := by
      apply Go.sel _ next
      unfold startRegs Entry.mainRegs Entry.buf Entry.pair
      trivial
    by_cases elected : lane t = leader D t
    · refine Go.past tx rfl rfl (w:=ind (¬lane t = leader D t)) rfl (ind_zero (by simp [elected])) ?_
      refine prefetch D h.launch ?_ rfl clean
      intro j hj
      interval_cases j <;> rfl
    refine Go.taken tx rfl rfl (w:=ind (¬lane t = leader D t)) rfl
      (by rw [ind_one elected]; decide) ?_
    exact clean.mono (by omega)
  rw [loader,ite_eq_right load,List.nil_append]
  refine Go.taken tx rfl rfl (w:=ind (warp t ≠ 13)) rfl (by rw [ind_one load]; decide) ?_
  have next := cont l
  rw [firstSlot,ite_eq_right load] at next
  exact next.mono (by omega)

/-- The open suffix sees the shared base at r32 and the rank at r41. -/
theorem begin_main (h : Active D t)
    (cont : ∀ log, (script t endLog).Walk t (round 0) n 73 (firstSlot t) (startRegs D t) f log) :
    Sim (S.prog.env t) (fun _ _ => True) ((script t endLog).plan t) (n+75)
      (S.prog.env t).start (headerActs t ++ (loader t ++ f),[]) := by
  let p := script t endLog
  have tx := h.text
  have hw : warp t < 2^32 := by
    have i := (D.main_bounds t h.launch).1
    unfold warp
    omega
  have small : block t%2*PTX.ctaSharedWindow+1024 < 2^32 := by
    unfold PTX.ctaSharedWindow
    omega
  refine Entry.main (n:=n+56) (K:=round 0)
    (q:=((headerActs t).tail ++ (loader t ++ f),[Entry.start])) D h.launch
    (accepts p t) rfl ⟨some (.localStep (· = Entry.start)),rfl,rfl,rfl,⟨rfl,?_⟩,?_,rfl⟩ ?_
  · intro l o ins meet
    obtain ⟨s,hs,he⟩ := meet.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  · intro _ he
    cases he
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=3932160) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=4194304) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=4456448) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=4718592) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=4980736) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=5242880) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=5505024) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=block t%2*PTX.ctaSharedWindow+1024) rfl ?_
  refine announce (n:=n+47) h rfl rfl rfl small ?_
  intro u
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  have shift : AluOp.apply (.shr 32 false) [tid t,5] = warp t := by
    have i := (D.main_bounds t h.launch).1
    rw [a_shr_div (P:=32) (by decide),Nat.mod_eq_of_lt (by omega : tid t < 2^32)]
  refine Go.alu tx rfl rfl rfl rfl rfl shift ?_
  refine announce (n:=n+44) h rfl rfl rfl hw ?_
  intro v
  refine announce (n:=n+43) h rfl rfl rfl hw ?_
  intro w
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=block t%(2*D.c.pairs)) rfl ?_
  have rank : AluOp.apply (.and 32) [block t%(2*D.c.pairs),1] = block t%2 := by
    have mask : block t%(2*D.c.pairs) &&& 1 = block t%2 := by
      rw [show (1:Nat) = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)
    rw [a_and (by rw [mask]; omega),mask]
  refine Go.alu tx rfl rfl rfl rfl rfl rank ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (a_sub_nat (show block t%2 ≤ 2 by omega) (by decide)) ?_
  have cmp : AluOp.apply (.setp .ne 32 false) [warp t,13] = ind (warp t ≠ 13) := by
    rw [a_ne,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by decide : 13 < 2^32)]
  refine Go.alu tx rfl rfl rfl rfl rfl cmp ?_
  refine Go.sel (b':=startRegs D t) ?_ (choose h cont)
  unfold startRegs Entry.mainRegs Entry.buf Entry.pair
  trivial

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.begin_main
