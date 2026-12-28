import Kernels.FA4SplitContext.W15ElectionEnter

/-! # The exit from the scheduler has no later meeting

At PC 537 a lane takes an arbitrary division result through a select.
Only a lane continuing at PC 540 can make another offer. Its result at
PC 537 must therefore be the new request, whatever the divisors were. -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Combine.Control
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m i k j n pc d v : Nat} {o : Offer}
  {s z : State} {b : Regs} {r : Dispatch.Record}

theorem Journey.bound (P : Journey H t m i o j s) : s.pc < 5311 := by
  obtain ⟨_,_,_,step,_⟩ := P.one
  exact (Tile.decoded_step H P.ht step).1

namespace Enter
private theorem halt : Continue False H t m i o 5307 n b := by
  intro j s P hs
  have line : (S.prog.env t).code[s.pc]? = some (none,.exit) := by
    rw [hs.pc]; exact (Tile.text H P.ht).code rfl
  obtain ⟨r,z,_,h,⟨_,bad,_⟩|rest⟩ := P.one
  · rw [(Tile.line_of H P.ht line).2] at bad; contradiction
  have can : Can (S.prog.env t) s .exit := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,st⟩ := took line rfl (real h (can.valid line rfl))
  cases st
  have no := rest.bound
  change (S.prog.env t).code.length < 5311 at no
  rw [(Tile.code H P.ht).1,forward.body] at no
  simp at no

private theorem jump (bound : Nat.blt pc 5309) (code : forward.line pc = (none,.bra d))
    (next : Continue False H t m i o d n b) : Continue False H t m i o pc n b := by
  intro j s P hs
  have line := hs.fetch (Tile.text H P.ht) bound code
  obtain ⟨r,z,_,h,⟨_,bad,_⟩|rest⟩ := P.one
  · rw [(Tile.line_of H P.ht line).2] at bad; contradiction
  have can : Can (S.prog.env t) s (.bra d) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,st⟩ := took line rfl (real h (can.valid line rfl))
  cases st
  exact next rest ⟨rfl,hs.mt,hs.kn,trivial⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
private theorem tail : Continue False H t m i o 743 n [(43,15)] := by
  refine jump rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu (v:=12) rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl halt

theorem drain (P : Journey H t m i o j s) (hs : s.pc=742)
    (warp : s.regs 43 = some 15) : False := by
  obtain ⟨r,z,_,h,⟨_,bad,_⟩|rest⟩ := P.one
  · rw [hs] at bad; contradiction
  obtain ⟨_,_,step,keep⟩ := Tile.decoded_step H P.ht h
  rw [hs] at step keep
  change z.pc ∈ [743,5311] at step
  rcases List.mem_cons.mp step with hz|hz
  · have v : z.regs 43 = some 15 := (keep _ (by decide +kernel)).trans warp
    refine tail (n:=z.meets) rest ⟨hz,rfl,?_,trivial⟩
    intro d w hv
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    have mem : (d,w) ∈ [(43,15)] := by rw [eq]; simp
    simp at mem
    rw [mem.1,mem.2,v]
  simp at hz
  exact rest.bound.ne hz

private theorem quit : Continue False H t m i o 538 n [(423,0),(43,15)] := by
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  intro j s P hs
  exact drain P hs.pc (hs.kn rfl)

theorem reuse (P : Journey H t m i o j s) (hs : s.pc=537)
    (warp : s.regs 43 = some 15) (chosen : s.regs 465 = some v)
    (step : Next (S.prog.env t) s r z)
    (rest : Journey H t m i o (j+1) z) : z.regs 369 = some v := by
  have need := (P.rtc.defined P.ht).1
  rw [Check.Defined,hs] at need
  obtain ⟨p',hp⟩ := need 423 (by decide +kernel)
  obtain ⟨b,hb⟩ := need 311 (by decide +kernel)
  let rs : Regs := [(423,p'),(311,b),(465,v),(43,15)]
  have at_ : At (fun _ => True) s 537 s.meets rs := by
    refine ⟨hs,rfl,?_,trivial⟩
    intro d w hv
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
    have mem : (d,w) ∈ rs := by rw [eq]; simp
    simp only [rs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have text := Tile.text H P.ht
  have line : (S.prog.env t).code[s.pc]? =
      some (none,.alu .selp 369 [.reg 465,.reg 311,.reg 423]) := at_.fetch text rfl rfl
  have valid := real step ((alu_can text at_ rfl rfl ((gives_apply rfl).2 rfl)).valid line rfl)
  obtain ⟨_,w,hw,after⟩ := alu_did text at_ rfl rfl (took line rfl valid)
  have keep : z.regs 369 = some w := after.kn rfl
  by_cases zero : p'=0
  · subst p'
    exact (quit (n:=s.meets) rest
      ⟨after.pc,after.mt,fun _ _ hv => after.kn (Keeps.lookup (by
        repeat' first | exact True.intro | refine And.intro rfl ?_) hv),trivial⟩).elim
  have val := (gives_apply rfl).1 hw
  simp [AluOp.apply,zero] at val
  rwa [val] at keep

end Enter
end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.Enter.reuse
