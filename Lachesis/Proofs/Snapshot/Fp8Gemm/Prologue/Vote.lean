import Proofs.Snapshot.Fp8Gemm.Prologue.Sites
import Proofs.Snapshot.Shared.Project.Recall

/-! # The first elected lane also initializes the peer handover word -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G}
  {e : E} {m p q r₀ w off : Nat}
  {win : Nat → Nat → Fin 32}

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

theorem once5 : Interval.check ⟨0,5,[]⟩ program.body := by by_reduction
theorem once10 : Interval.check ⟨0,10,[]⟩ program.body := by by_reduction
theorem elected19 : Interval.check ⟨11,241,[19]⟩ program.body := by by_reduction
theorem mark19 : program.body[10]? = some (some (22,true),.alu .mov 19 [.imm 1]) := by by_reduction
theorem once246 : Interval.check ⟨0,248,[]⟩ program.body := by by_reduction
theorem directly : gap 240 244 program.body := by by_reduction

theorem firstWarp (v : View h runs G) (t : Thread ℓ) (lt : i < (runs t).length)
    (lo : 5 < ((v.run t).st i).pc) (hi : ((v.run t).st i).pc ≤ 714) :
    ((v.run t).st i).regs 16 = some (t.2.val/32) := by
  have first : Together v.run t.1 (t.2.val/32) 0 0 0 := Together.first v.start
  have all := first.skip gap5
  obtain ⟨j,f⟩ := all t rfl rfl
  obtain ⟨next,reg⟩ := send5.fetch all rfl rfl f
  exact f.retains next (by rw [v.start]; rfl) once5 warp_saved lt (by omega) (by omega) reg

theorem firstVote (v : View h runs G) (elections : Warp.Elections ℓ program runs (won win))
    (t : Thread ℓ) (lt : i < (runs t).length) (lo : 10 < ((v.run t).st i).pc) (hi : ((v.run t).st i).pc ≤ 241) :
    ((v.run t).st i).regs 19 = some (if won win t then 1 else 0) := by
  have first : Together v.run t.1 (t.2.val/32) 0 0 0 := Together.first v.start
  have all := send5.pass (first.skip gap5)
  obtain ⟨j,f⟩ := all t rfl rfl
  obtain ⟨atSet,flags⟩ := elect9.offers all elections rfl rfl f
  have test (live : j+4 < (runs t).length) :
      Guard.eval ((ℓ.prog program).env t) ((v.run t).st (j+4)) (some (22,true)) =
        some (won win t) := by
    have lead : ((v.run t).st (j+4)).regs 22 =
        some (if won win t then 1 else 0) := (flags live).1
    cases h : won win t <;> simp [Guard.eval,TState.val,lead,h]
  obtain ⟨next,changes⟩ := atSet.alu (vs := [1]) mark19 test (fun _ => rfl)
  refine atSet.retains next (by rw [v.start]; rfl) once10 elected19 lt (by omega) (by omega) ?_
  intro live
  have z : ((v.run t).st (j+4)).regs 19 = some 0 := (flags (by omega)).2.1
  rw [changes (by omega)]
  cases won win t <;> simp [z,AluOp.apply]

theorem save184 : Interval.check ⟨241,243,[186]⟩ program.body := by by_reduction
theorem save185 : Interval.check ⟨242,243,[187]⟩ program.body := by by_reduction
theorem save186 : Interval.check ⟨244,244,[188]⟩ program.body := by by_reduction
theorem warps : program.body[240]? =
    some (none,.alu (.setp .ne 32 false) 186 [.reg 16,.imm 0]) := by by_reduction
theorem votes : program.body[241]? =
    some (none,.alu (.setp .eq 32 false) 187 [.reg 19,.imm 0]) := by by_reduction
theorem tested : program.body[243]? =
    some (none,.alu (.or 1) 188 [.reg 186,.reg 187]) := by by_reduction
theorem bypass : program.body[244]? = some (some (188,true),.bra 249) := by by_reduction

def voted (w : Nat) (b : Bool) := AluOp.apply (.or 1)
  [AluOp.apply (.setp .ne 32 false) [w,0],
    AluOp.apply (.setp .eq 32 false) [if b then 1 else 0,0]]

theorem selectPeer (elections : Warp.Elections ℓ program runs (won win))
    (f : Frontier (v.run t) i 244 m 0) (lt : i < (runs t).length) :
    ((v.run t).st i).regs 188 = some (voted (t.2.val/32) (won win t)) := by
  have pc := (f.active lt).1
  apply (v.run t).calculate (v.start t) rfl lt.le save186 tested (by omega) (by omega)
  intro j hj atJ
  have left := (v.run t).calculate (xs := [t.2.val/32,0]) (v.start t) rfl
    (j := j) (by omega) save184 warps (by omega) (by omega) (fun k hk pos => by
      simp [TState.val,firstWarp v t (i := k) (by omega) (by omega) (by omega)])
  have right := (v.run t).calculate (xs := [if won win t then 1 else 0,0]) (v.start t) rfl
    (j := j) (by omega) save185 votes (by omega) (by omega) (fun k hk pos => by
      simp [TState.val,firstVote v elections t (i := k) (by omega) (by omega) (by omega)])
  simp [TState.val,left,right]

theorem peer (elections : Warp.Elections ℓ program runs (won win))
    (f : Frontier (v.run t) i 244 m 0) :
    Through (v.run t) 245 249 (t.2.val/32 = 0 ∧ won win t) := by
  have law : voted (t.2.val/32) (won win t) = 0 ↔ t.2.val/32 = 0 ∧ won win t := by
    have h₀ := Nat.lt_of_lt_of_eq t.2.isLt (threads h)
    generalize hx : t.2.val/32 = w
    have : w < 8 := by omega
    have all : ∀ i : Fin 8, ∀ b, voted i b = 0 ↔ i.val = 0 ∧ b = true := by decide
    exact all ⟨_,this⟩ _
  have next := f.jump (v.start t) bypass (selectPeer elections f) (by decide)
  refine ⟨fun yes => ⟨_,_,by rw [ite_eq_left (law.mpr yes)] at next; exact next⟩,?_⟩
  intro j live lo hi
  by_contra miss
  rw [ite_eq_right (mt law.mp miss)] at next
  exact hi.not_ge (next.beyond once246 (f.passed live.le lo) live)

end Lachesis.Gemm.Prologue
