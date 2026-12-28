import Kernels.FA4SplitContext.InputMailProtectPacket
import Kernels.FA4SplitContext.InputMailProtectState
import Kernels.FA4SplitContext.InputMailProtectSteps

/-! # The scheduler mailbox in every execution
The first sixteen bytes carry the two synchronization words. The
next sixteen carry the packet. The last thirty-two are padding. -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec Tile
open Corr.Fix.Output (atByte)
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {w : H.E}
  (V : Verification H)
include V

private theorem padding (lo : 2400≤j) (hi : j<2432) (ni : ¬H.X.IsInit w)
    (mem : H.X.IsMemOp w) (hit : H.X.In w (atByte x j)) : False := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  cases ev : H.X.ev w with
  | init => exact ni ⟨_,_,ev⟩
  | unit z b =>
    have wr : H.X.Writes w := by
      by_contra nw
      have := Input.high V.F V.D V.G V.R V.U ev hit nw
      omega
    obtain ⟨t,ht,who⟩ := Input.from_shared ev hit
    obtain ⟨i,y,r,mark,hr,busy⟩ := Input.Async.issued ev who
    obtain ⟨_,_,_,pc,kn,run,next⟩ := inspect V.F ht mark hr (fun q => busy q.1)
    obtain ⟨_,us,hu,a,ha,eq,yes⟩ := Input.Async.raw ev mark hr
    rw [In,fp_unit ev,eq] at hit
    simp only [Writes,acc?,ev,Option.any_some,yes] at wr
    exact ((Input.Padding.criterion H ht).route ht pc kn run next).unit us hu a ha
      wr lo hi (lone.mem.mp hit)
  | own t q k y =>
    have ht := (Option.some.inj (H.owner ev hit)).symm
    obtain ⟨i,m,rfl,raw⟩ := H.own ev
    obtain ⟨r,hr,idx⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨b,rfl⟩ : ∃ b, y=.acc b := by
      cases y <;> simp [Exec.IsMemOp,Exec.Reads,Writes,acc?,ev] at mem ⊢
    rw [In,fp_own ev] at hit
    have use : atByte x j ∈ b.fp := lone.mem.mp hit
    obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp idx
    have hs' := List.mem_of_getElem? hs
    have hb' := List.mem_of_getElem? hb
    have noisy : ¬Seed.Quiet r := by
      intro quiet
      rcases quiet.2 _ hs' _ hb' _ use with ⟨_,_,h⟩|⟨_,_,_,_,h⟩ <;> cases h
    obtain ⟨_,_,_,pc,kn,run,next⟩ := inspect V.F ht ev hr noisy
    exact ((Input.Padding.criterion H ht).route ht pc kn run next).own st hs' b hb' lo hi use

private theorem mailbox (lo : 2368≤j) (hi : j<2432) :
    H.X.Protected (atByte x j) (S.prog.Complete H.runs) ∧
      ∀ w, H.X.In w (atByte x j) → H.X.mbUpdate w → (H.X.rv w).phase=0 := by
  by_cases active : ∃ w, ¬H.X.IsInit w ∧ H.X.IsMemOp w ∧ H.X.In w (atByte x j)
  · obtain ⟨w,ni,mem,hit⟩ := active
    have small : j<2400 := lt_of_not_ge (fun big => padding V big hi ni mem hit)
    have hx := (Mail.resident V lo small ni mem hit).1
    rcases lt_or_ge j 2384 with state|payload
    · exact Mail.state V lo state hx
    exact Mail.packet V hx (Mail.inside payload small)
  refine ⟨Mail.vacant (fun e ni mem hit => active ⟨e,ni,mem,hit⟩),?_⟩
  intro e hit upd
  obtain ⟨ni,mem⟩ := Mail.update upd
  exact (active ⟨e,ni,mem,hit⟩).elim

theorem mail (lo : 2368≤j) (hi : j<2432) :
    H.X.Protected (atByte x j) (S.prog.Complete H.runs) :=
  (mailbox V lo hi).1

theorem mail_phase (lo : 2368≤j) (hi : j<2432) (hit : H.X.In w (atByte x j))
    (upd : H.X.mbUpdate w) : (H.X.rv w).phase=0 :=
  (mailbox V lo hi).2 w hit upd

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.mail
#print axioms Lachesis.FA4SplitContext.Verification.mail_phase
