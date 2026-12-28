import Kernels.FA4Backward.Main.RelayRun

/-! # Register allocation and the branch tree

Exactly one setmaxnreg is issued before any role-specific action.
Which one depends only on the warpgroup. The four warps in the last
group are the multiply issuer, loader, dS relay and spare warp. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m pc : Nat} {f : List Act} {done : List Record → Prop} {log : List Record} {b : Regs}

def rolePC (w : Nat) :=
  if w < 4 then 2880 else if w < 12 then 1614 else if w = 12 then 759
  else if w = 13 then 194 else if w = 14 then 139 else 1610

def firstAction (t : S.Thread) :=
  let pc := regPC (tid t/128)
  together t pc false (regJoin t pc)

def Body (D : Setup S) (t : S.Thread) (n : Nat) (pc : Nat) (f : List Act)
    (done : List Record → Prop) :=
  ∀ l, (script t done).Walk t (round 2) n pc (roleSlot t+1) (Init.ready D t) f l

theorem Active.warps (h : Active D t) : warp t < 16 := by
  have hi := (D.main_bounds t h.launch).1
  unfold warp
  omega

theorem last (h : Active D t) {k : Nat} (endOK : done (exitRecord::log)) :
    (script t done).Walk t (round k) 2 3162 m b [fixed exitRecord] log := by
  refine Script.exit h.text rfl rfl rfl ⟨rfl,?_⟩ ?_ endOK
  · intro l o ins a
    obtain ⟨s,hs,he⟩ := a.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  intro _ h
  cases h

theorem leave (h : Active D t) (ge : 12 ≤ warp t) (endOK : done (exitRecord::log)) :
    (script t done).Walk t (round 2) 7 1610 m (Init.ready D t) [fixed exitRecord] log := by
  have c : regPC (warp t/4) = 133 := by
    have hi := h.warps
    rw [show warp t/4 = 3 by omega]
    rfl
  obtain ⟨_,test,next⟩ := reg_guards _ h.warps
  rw [c] at test next
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl test ?_
  refine Go.taken h.text rfl rfl (w:=ind (133 ≠ 1613)) rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl next ?_
  refine Go.taken h.text rfl rfl (w:=ind (133 ≠ 2879)) rfl (by decide) ?_
  exact last h endOK

/-- The relay and spare warp share the same exit. -/
theorem relay (h : Active D t) (hw : warp t = 14) :
    Body D t (7+22*work D t+31) 139 (Relay.program D t ++ [fixed exitRecord]) (fun _ => True) := by
  intro l
  refine Relay.walk h ?_
  intro j l
  exact leave h (by omega) trivial

theorem spare (h : Active D t) (hw : warp t = 15) :
    Body D t 7 1610 [fixed exitRecord] (fun _ => True) := fun _ => leave h (by omega) trivial

private theorem service (h : Active D t) (ge : 12 ≤ warp t)
    (body : Body D t n (rolePC (warp t)) f done) :
    (script t done).Walk t (round 2) (n+8) 134 (roleSlot t+1) (Init.ready D t) f log := by
  have hi := h.warps
  have cmp : AluOp.apply (.setp .eq 32 false) [warp t,14] = ind (warp t = 14) := by
    rw [a_eq,Nat.mod_eq_of_lt (by omega : warp t < 2^32),Nat.mod_eq_of_lt (by decide : 14 < 2^32)]
  refine Go.alu h.text rfl rfl rfl rfl rfl cmp ?_
  have go := body log
  by_cases r : warp t = 14
  · rw [r] at go
    refine Go.taken h.text rfl rfl (w:=ind (warp t = 14)) rfl (by simp [ind,r]) ?_
    exact Go.sel (by trivial) (go.mono (by omega))
  refine Go.past h.text rfl rfl (w:=ind (warp t = 14)) rfl (ind_zero r) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=15) (by decide)) ?_
  by_cases s : warp t = 15
  · rw [s] at go
    refine Go.past h.text rfl rfl (w:=ind (warp t ≠ 15)) rfl (by simp [ind,s]) ?_
    refine Go.jump h.text rfl rfl ?_
    exact Go.sel (by trivial) (go.mono (by omega))
  refine Go.taken h.text rfl rfl (w:=ind (warp t ≠ 15)) rfl (by simp [ind,s]) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=13) (by decide)) ?_
  by_cases u : warp t = 13
  · rw [u] at go
    refine Go.past h.text rfl rfl (w:=ind (warp t ≠ 13)) rfl (by simp [ind,u]) ?_
    exact Go.sel (by trivial) (go.mono (by omega))
  have a : warp t = 12 := by omega
  rw [a] at go
  refine Go.taken h.text rfl rfl (w:=ind (warp t ≠ 13)) rfl (by simp [ind,u]) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=12) (by decide)) ?_
  refine Go.past h.text rfl rfl (w:=ind (warp t ≠ 12)) rfl (by simp [ind,a]) ?_
  exact Go.sel (by trivial) go

private theorem clear0 {x76 : Nat} :
    Keeps ((103,x76)::Init.ready D t) (Init.ready D t) := by trivial

private theorem clear1 {x739 x237 x202 x201 x76 : Nat} :
    Keeps ((651,x739)::(142,x237)::(105,x202)::(104,x201)::(103,x76)::Init.ready D t) (Init.ready D t) := by trivial

private theorem clear2 {x2717 x1231 x1230 : Nat} :
    Keeps ((2683,x2717)::(1195,x1231)::(1194,x1230)::Init.ready D t) (Init.ready D t) := by trivial

private theorem clear3 {x1231 x1230 : Nat} :
    Keeps ((1195,x1231)::(1194,x1230)::Init.ready D t) (Init.ready D t) := by trivial

theorem dispatch (h : Active D t) (body : Body D t n (rolePC (warp t)) f done) :
    Sim (S.prog.env t) (fun _ _ => True) ((script t done).plan t) (n+151)
      (S.prog.env t).start (prologue D t ++ firstAction t::f,[]) := by
  refine opened (n:=n+18) h ?_
  intro l
  have hi := h.warps
  obtain ⟨c,a,b⟩ := reg_guards _ hi
  have groupEq : tid t / 128 = warp t / 4 := by unfold warp; omega
  unfold firstAction
  rw [groupEq]
  refine Go.alu h.text rfl rfl rfl rfl rfl c ?_
  by_cases ge : 12 ≤ warp t
  · have group : regPC (warp t/4) = 133 := by
      rw [show warp t/4 = 3 by omega]
      rfl
    rw [group]
    refine Go.past h.text rfl rfl (w:=0) rfl rfl ?_
    refine registers h rfl rfl ?_
    intro u
    exact Go.sel clear0 ((service h ge body).mono (by omega))
  have pc : regPC (warp t/4) ≠ 133 := by unfold regPC; split_ifs <;> omega
  refine Go.taken h.text rfl rfl (w:=ind (regPC (warp t/4) ≠ 133)) rfl (by simp [pc,ind]) ?_
  have eq : AluOp.apply (.setp .eq 32 false) [warp t,14] = 0 := by
    rw [a_eq,Nat.mod_eq_of_lt (by omega : warp t < 2^32),Nat.mod_eq_of_lt (by decide : 14 < 2^32)]
    exact ind_zero (by omega)
  refine Go.alu h.text rfl rfl rfl rfl rfl eq ?_
  refine Go.past h.text rfl rfl (w:=0) rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=15) (by decide)) ?_
  refine Go.taken h.text rfl rfl (w:=ind (warp t ≠ 15)) rfl (by rw [ind_one (by omega)]; decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=13) (by decide)) ?_
  refine Go.taken h.text rfl rfl (w:=ind (warp t ≠ 13)) rfl (by rw [ind_one (by omega)]; decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=12) (by decide)) ?_
  refine Go.taken h.text rfl rfl (w:=ind (warp t ≠ 12)) rfl (by rw [ind_one (by omega)]; decide) ?_
  refine Go.sel (b':=Init.ready D t) clear1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl a ?_
  by_cases q : warp t < 4
  · have g : regPC (warp t/4) = 2879 := by rw [show warp t/4 = 0 by omega]; rfl
    refine Go.taken h.text rfl rfl (w:=ind (regPC (warp t/4) ≠ 1613)) rfl (by rw [g]; decide) ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl b ?_
    refine Go.past h.text rfl rfl (w:=ind (regPC (warp t/4) ≠ 2879)) rfl (by rw [g]; decide) ?_
    rw [g]
    refine registers h rfl rfl ?_
    intro u
    rw [rolePC,ite_eq_left q] at body
    exact Go.sel clear2 ((body _).mono (by omega))
  have g : regPC (warp t/4) = 1613 := by unfold regPC; split_ifs <;> omega
  refine Go.past h.text rfl rfl (w:=ind (regPC (warp t/4) ≠ 1613)) rfl (by rw [g]; decide) ?_
  rw [g]
  refine registers h rfl rfl ?_
  intro u
  rw [rolePC,ite_eq_right q,ite_eq_left (Nat.lt_of_not_ge ge)] at body
  exact Go.sel clear3 ((body _).mono (by omega))

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.dispatch
