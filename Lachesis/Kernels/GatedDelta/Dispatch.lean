import Kernels.GatedDelta.Roles
import Kernels.GatedDelta.HostArith

/-! # Dispatch to the six role bodies

Warps 8–11 give up registers, then separate at the four tests
after the branch around the state body. The comparisons need no
hypothesis about the data. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {q : Tree}

def Tree.dispatch (t : Thread k) (q : Tree) : Tree :=
  if wp t < 8 then q else regs t 359 q

namespace Walk

private theorem dropNew {base b : Regs} {pc : Nat} (cnt bound : Nat)
    (cont : Walk (env k d t) n pc m base q)
    (low : base.all (fun z => z.1 < bound) = true)
    (high : (b.take cnt).all (fun z => bound ≤ z.1) = true)
    (rest : b.drop cnt = base) : Walk (env k d t) n pc m b q :=
  select (keep := []) cnt bound cont low high rest trivial

set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 250

/-- The four service warps have the same registers at the split. -/
private theorem service (h : Setup k d) (hw : 8 ≤ wp t)
    (path : Role.Path d t (role (wp t)) q) :
    Walk (env k d t) (budget k t.1 + 8) 3892 m (Role.first.regs t) q := by
  have ht := h.ofText t
  have w := h.wp_lt t
  have run := path.walk m
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  by_cases a : wp t = 8
  · rw [show role (wp t) = .first by rw [a]; rfl] at run
    refine Go.past ht rfl rfl rfl (by rw [a_ne,ind_eq]; omega) ?_
    exact Go.mono (dropNew 1 4915 run rfl rfl rfl) (by omega)
  refine Go.taken ht rfl rfl rfl (by rw [a_ne,ind_ne]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  by_cases l : wp t = 9
  · rw [show role (wp t) = .loader by rw [l]; rfl] at run
    refine Go.taken ht rfl rfl rfl (by rw [a_eq,ind_ne]; omega) ?_
    exact Go.mono (dropNew 2 4915 run rfl rfl rfl) (by omega)
  refine Go.past ht rfl rfl rfl (by rw [a_eq,ind_eq]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  by_cases e : wp t = 11
  · rw [show role (wp t) = .output by rw [e]; rfl] at run
    refine Go.taken ht rfl rfl rfl (by rw [a_eq,ind_ne]; omega) ?_
    exact Go.mono (dropNew 3 4915 run rfl rfl rfl) (by omega)
  have b : wp t = 10 := by omega
  rw [show role (wp t) = .second by rw [b]; rfl] at run
  refine Go.past ht rfl rfl rfl (by rw [a_eq,ind_eq]; omega) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.past ht rfl rfl rfl (by rw [a_ne,ind_eq]; omega) ?_
  exact dropNew 4 4915 run rfl rfl rfl

private theorem workspace (h : Setup k d) (t : Thread k) :
    AluOp.apply (.add 64) [Arr.work.addr k, t.1.val * 512] = work k t.1 0 := by
  have hb := h.below .work
  have hm := (h.work_bounds t.1.isLt (show 0 < 4 by decide)).2.1
  rw [work] at hm ⊢
  rw [a_add, Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem stateOrService (h : Setup k d) (hw : 4 ≤ wp t)
    (path : Role.Path d t (role (wp t)) q) :
    Walk (env k d t) (budget k t.1 + 18) 2131 m (Role.inverse.regs t) q := by
  have ht := h.ofText t
  have w := h.wp_lt t
  have c := h.cta t
  have cta : AluOp.apply (.madLo 32) [0,k.nctas,t.1] = t.1 := by
    rw [a_mad,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  have mask : AluOp.apply (.and 32) [wp t,4294967292] = wp t / 4 * 4 :=
    mask_down (p := 2) (by omega) (by decide)
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl cta ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (mulWide32 true (by omega) (by decide)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (workspace h t) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl mask ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  by_cases hs : wp t < 8
  · have hr : role (wp t) = .state := by simp [role,show ¬wp t < 4 by omega,hs]
    have run := path.walk m
    rw [hr] at run
    refine Go.past ht rfl rfl rfl (by rw [a_ne,ind_eq]; omega) ?_
    refine Go.mono (n := budget k t.1) ?_ (by omega)
    exact select (keep := [(2304,adr 560),(2303,work k t.1 0)]) (base := Role.inverse.regs t)
      9 2298 run rfl rfl rfl ⟨rfl,rfl,trivial⟩
  refine Go.taken ht rfl rfl rfl (by rw [a_ne,ind_ne]; omega) ?_
  exact select (keep := [(2304,adr 560),(2303,work k t.1 0)]) (base := Role.inverse.regs t)
    9 2298 (service h (by omega) path) rfl rfl rfl ⟨rfl,rfl,trivial⟩

private theorem choose (h : Setup k d) (path : Role.Path d t (role (wp t)) q) :
    Walk (env k d t) (budget k t.1 + 22) 360 m (ready t) q := by
  have ht := h.ofText t
  have w := h.wp_lt t
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  by_cases hi : wp t < 4
  · have run := path.walk m
    rw [show role (wp t) = .inverse by simp [role,hi]] at run
    refine Go.past ht rfl rfl rfl (by rw [a_gtu,ind_eq]; omega) ?_
    refine Go.mono (n := budget k t.1) ?_ (by omega)
    exact select (keep := [(294,0),(293,0)]) (base := ready t) 3 292 run rfl rfl rfl ⟨rfl,rfl,trivial⟩
  refine Go.taken ht rfl rfl rfl (by rw [a_gtu,ind_ne]; omega) ?_
  exact select (keep := [(294,0),(293,0)]) (base := ready t) 3 292
    (stateOrService h (by omega) path) rfl rfl rfl ⟨rfl,rfl,trivial⟩

theorem dispatch (h : Setup k d) (path : Role.Path d t (role (wp t)) q) :
    Walk (env k d t) (budget k t.1 + 25) 357 m (ready t) (Tree.dispatch t q) := by
  have ht := h.ofText t
  have w := h.wp_lt t
  have e : AluOp.apply (.setp .lt 32 true) [wp t,8] = ind (wp t < 8) := by
    rw [a_lts, signed_nat (by omega), signed_nat (by decide)]
    simp only [ind,Int.ofNat_lt]
  refine Go.alu ht rfl rfl rfl rfl rfl e ?_
  unfold Tree.dispatch
  split
  · next hlt =>
    refine Go.taken ht rfl rfl rfl (ind_ne.mpr hlt) ?_
    refine Go.mono (n := budget k t.1 + 22) ?_ (by omega)
    exact dropNew 1 291 (choose h path) rfl rfl rfl
  · next hge =>
    refine Go.past ht rfl rfl rfl (ind_eq.mpr hge) ?_
    refine Walk.regs h rfl rfl ?_
    exact dropNew 1 291 (choose h path) rfl rfl rfl

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.dispatch
