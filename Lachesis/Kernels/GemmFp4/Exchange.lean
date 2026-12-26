import Kernels.GemmFp4.Window
import Proofs.Kit.Warp.Participants

/-! # Full-warp shuffles and elections on a prefix -/
namespace Lachesis.GemmFp4
open Front Warp
open Flow (State Took)
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {i bound : Nat}

/-- Each offer visible within the prefix agrees on the site and the operand. -/
def Agreed (issued : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) (n : Nat) : Prop :=
  ∀ i < n, ∀ k j l o ins, ownAt issued t i k j = some (.meet l o ins) →
    ∀ q y, ins q = some y → o.site = y.site ∧ o.arg = y.arg

private theorem warp_fit (h : Contract ℓ d) (t : Thread ℓ) :
    t.2.val / 32 * 32 + 32 ≤ ℓ.nthreads := by
  have len : ℓ.nthreads = 192 := by rw [KLaunch.nthreads,h.block]; rfl
  have := t.2.isLt
  omega

/-- Site agreement removes the failure before the wait. That wait forces a contribution
from lane zero, including when the missing contribution would itself fail the step. -/
private theorem supplier (hd : d = text.program) (h : Contract ℓ d) (hi : (ℓ.prog d).Issued issued)
    {stop : Thread ℓ → Nat} (hx : Window ℓ d issued X stop) (ha : X.Admitted) (le : bound ≤ stop t)
    (same : Agreed issued t bound) (lt : i < bound) (read : (issued t)[i]? = some r)
    {op : Instr Reg} {v : Nat} {told : Told} {pick : Pick} {u : Option State}
    (mask : op.mask = some (.imm full))
    (step : meetStep ((ℓ.prog d).env t) s op v false told pick [] u = some (r,z)) :
    MeetOk s told.ins = true ∧ ∃ y, told.ins 0 = some y ∧ v = y.arg := by
  let env := ((ℓ.prog d).env t)
  obtain ⟨_,eq,_⟩ := meetStep_read step
  rw [maskAt_full mask] at eq
  have met : ownAt issued t i 0 0 = some (meetEv env s full v told.ins) := by
    rw [ownAt, read, Option.bind_some, ← eq]
    cases MeetOk s told.ins <;> cases u <;> rfl
  have agree := same _ lt 0 0 _ _ _ met
  have ok : MeetOk s told.ins = true := by
    simp only [MeetOk,Offers.all,List.all_eq_true,List.mem_finRange,true_implies]
    intro q
    cases e : told.ins q with
    | none => rfl
    | some y => simpa using (agree q y e).1.symm
  have wait : ownAt issued t i 1 0 = some (.acc ⟨[env.meet full s.meets],
      .read .weak (.wait (.reached (env.peers full))) (told.own 1)⟩) := by
    rw [ownAt,read,Option.bind_some,← eq,ok]
    cases u <;> rfl
  obtain ⟨b,event⟩ := hx.done (lt.trans_le le) wait
  have launch : env.lanes.testBit (0 : Fin 32).val := (lane_launched _).2 (by
    have := warp_fit h t
    change t.2.val / 32 * 32 + 0 < ℓ.nthreads
    omega)
  obtain ⟨y,present⟩ := Option.isSome_iff_exists.mp
    (instance_full (meet_apart hd) hi.1 hi.2.1 hx.events hx.covered ha met event 0 launch (full_names 0))
  exact ⟨ok,y,present,(agree 0 y present).2⟩

def elected (ℓ : KLaunch) (t : Thread ℓ) : Fin 32 :=
  Fin.ofNat 32 (ℓ.leader t.1 (t.2.val / 32) full)

def wins (ℓ : KLaunch) (t : Thread ℓ) : Bool := decide (elected ℓ t = t.2.val % 32)

theorem can {env : Env Reg Loc} {op : Instr Reg}
    (yes : (Instr.step env s .all (.all 0) op).isSome = true) :
    ∃ r z, Took env s op r z := by
  obtain ⟨⟨r,z⟩,eq⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨r,z,.all,.all 0,eq⟩

theorem elect_can (h : Contract ℓ d) {a p : Nat} :
    ∃ r z, Took ((ℓ.prog d).env t) s (.elect a p (.imm full)) r z := by
  have leader : ((ℓ.prog d).env t).elected full = some (elected ℓ t) :=
    ℓ.env_elected d t.1 (warp_fit h t)
  apply can
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,show full % 2^32 = full by rfl,
    leader,meetStep,Instr.mask,full_names,guard,ite_true,Option.pure_def,Option.isSome_some]

theorem shuffle_can {a p v : Nat} :
    ∃ r z, Took ((ℓ.prog d).env t) s (.shfl .idx a p (.imm v) (.imm 0) (.imm 31) (.imm full)) r z := by
  apply can
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,show full % 2^32 = full by rfl,
    meetStep,Instr.mask,full_names,guard,ite_true,Option.pure_def,Option.isSome_some]

theorem elect_step (hd : d = text.program) (h : Contract ℓ d) (hi : (ℓ.prog d).Issued issued)
    {stop : Thread ℓ → Nat} (hx : Window ℓ d issued X stop) (ha : X.Admitted) (le : bound ≤ stop t)
    (same : Agreed issued t bound) (lt : i < bound) (read : (issued t)[i]? = some r)
    {a p : Nat} (step : Took ((ℓ.prog d).env t) s (.elect a p (.imm full)) r z) :
    r.fails = false ∧ z.regs = ((s.set a (elected ℓ t)).set p (wins ℓ t).toNat).regs := by
  obtain ⟨told,pick,step⟩ := step
  have leader : ((ℓ.prog d).env t).elected full = some (elected ℓ t) :=
    ℓ.env_elected d t.1 (warp_fit h t)
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,show full % 2^32 = full by rfl,leader] at step
  obtain ⟨ok,_⟩ := supplier hd h hi hx ha le same lt read rfl step
  obtain ⟨_,er,ez⟩ := meetStep_read step
  rw [ok] at er ez
  rw [← er,← ez]
  refine ⟨rfl,?_⟩
  change ((s.set a (elected ℓ t)).set p (if elected ℓ t = ((ℓ.prog d).env t).lane then 1 else 0)).regs = _
  simp only [wins,Env.lane,Fin.ext_iff,show ((ℓ.prog d).env t).tid = t.2.val by rfl]
  by_cases e : (elected ℓ t).val = t.2.val % 32 <;> simp [e]

theorem shuffle_step (hd : d = text.program) (h : Contract ℓ d) (hi : (ℓ.prog d).Issued issued)
    {stop : Thread ℓ → Nat} (hx : Window ℓ d issued X stop) (ha : X.Admitted) (le : bound ≤ stop t)
    (same : Agreed issued t bound) (lt : i < bound) (read : (issued t)[i]? = some r)
    {a p v : Nat}
    (step : Took ((ℓ.prog d).env t) s (.shfl .idx a p (.imm v) (.imm 0) (.imm 31) (.imm full)) r z) :
    r.fails = false ∧ z.regs = ((s.set a (v % 2^32)).set p 1).regs := by
  obtain ⟨told,pick,step⟩ := step
  have idx : shflSrc .idx ((ℓ.prog d).env t).lane 0 31 = (0,true) := by simp [shflSrc]
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,idx,ite_true] at step
  obtain ⟨ok,y,present,eq⟩ := supplier hd h hi hx ha le same lt read rfl step
  have arg : v % 2^32 = y.arg := eq
  obtain ⟨_,er,ez⟩ := meetStep_read step
  change told.ins ⟨0 % 32, _⟩ = some y at present
  rw [ok,present] at er ez
  rw [← er,← ez,arg]
  exact ⟨rfl,rfl⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.shuffle_step
#print axioms Lachesis.GemmFp4.elect_step
