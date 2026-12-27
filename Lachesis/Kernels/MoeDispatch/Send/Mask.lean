import Kernels.MoeDispatch.Send.Identify
import Kernels.MoeDispatch.Ballot
import Kernels.MoeDispatch.Vote

/-! # One ballot per rank bit

Start with all active lanes. On each pass retain just the lanes whose
next bit agrees with ours. The mask is still computed in inactive lanes,
which never allocate a ticket. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

abbrev aliveVote := 54
abbrev digitVote := 62

def mask (v : Told) := voteOf .ballot v.ins

def digit (q step : Nat) := step &&& q
def keep (q step prior : Nat) (v : Told) :=
  (mask v ^^^ (if digit q step = 0 then invalid else 0)) &&& prior

structure Ballots where
  alive : Told
  low : Told
  mid : Told
  high : Told

def Ballots.same (bs : Ballots) (q : Nat) :=
  keep q 4 (keep q 2 (keep q 1 (mask bs.alive) bs.low) bs.mid) bs.high

def bitOffer (q step : Nat) := ind (digit q step ≠ 0)

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i x j r n m z u prior step l : Nat}

def sampleBit (t : S.Thread) (i l q step : Nat) (v : Told) : Actions :=
  [(i+4,ballot (S := S) t l digitVote (bitOffer q step) v)]

def ballots (t : S.Thread) (i x : Nat) (v : Ballots) : Actions :=
  [(i+1,ballot (S := S) t 0 aliveVote (ind (active x)) v.alive)] ++
  sampleBit (S := S) t (i+5) 1 (rank x) 1 v.low ++
  sampleBit (S := S) t (i+16) 2 (rank x) 2 v.mid ++
  sampleBit (S := S) t (i+27) 3 (rank x) 4 v.high

def bitRegs (x m n r u z prior step : Nat) : Regs :=
  (40,prior)::(42,step)::labelled x m n r u z

theorem norm_indicator (a : Prop) [Decidable a] : (if ind a = 0 then 0 else 1) = ind a := by
  by_cases h : a <;> simp [ind,h]

theorem mask_lt (v : Told) : mask v < 2^32 := (ballot_bits _).1

theorem keep_lt {q step prior : Nat} {v : Told} (h : prior < 2^32) :
    keep q step prior v < 2^32 := Nat.lt_of_le_of_lt Nat.and_le_right h

private theorem eqZero {x : Nat} (h : x < 2^32) :
    AluOp.apply (.setp .eq 32 true) [x,0] = ind (x = 0) := by
  have e : toInt 32 x = 0 ↔ x = 0 := by
    unfold toInt
    split <;> omega
  simp [AluOp.apply,Cmp.on,Cmp.test,show toInt 32 0 = 0 by decide,ind,e]

set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

theorem narrow (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0)
    (ha : AllowsMeet allow) (hm : prior < 2^32) (hs : step ≤ 4)
    (p : T.Walk i i 58 l (bitRegs x m n r u z prior step) []) :
    ∃ v, T.Walk i (i+11) (if step < 4 then 58 else 69) (l+1)
      (bitRegs x m n r u z (keep (rank x) step prior v) (step*2))
      (sampleBit (S := S) t i l (rank x) step v) := by
  let q := rank x
  let y := digit q step
  have small : y < 2^31 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  have p := p.alu (ns := [step,q]) (w := y) h rfl rfl rfl rfl rfl
    (a_and (show y < 2^32 by omega))
  have p := p.alu (ns := [y,0]) (w := ind (y = 0)) h rfl rfl rfl rfl rfl (eqZero (by omega))
  have p := p.alu (ns := [y,0]) (w := ind (y ≠ 0)) h rfl rfl rfl rfl rfl (test_nonzero small)
  have p := p.alu (ns := [invalid]) (w := invalid) h rfl rfl rfl rfl rfl rfl
  obtain ⟨v,p⟩ := p.vote (pc := digitVote) (x := ind (y ≠ 0)) h rfl rfl ha rfl rfl
  rw [norm_indicator] at p
  let flip := if y = 0 then invalid else 0
  have hf : flip < 2^32 := by dsimp [flip]; split <;> decide
  have p := p.alu (ns := [invalid,0,ind (y = 0)]) (w := flip) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have p := p.alu (ns := [mask v,flip]) (w := mask v ^^^ flip) h rfl rfl rfl rfl rfl
    (a_xor (mask_lt v) hf)
  have p := p.alu (ns := [mask v ^^^ flip,prior]) (w := keep q step prior v)
    h rfl rfl rfl rfl rfl (a_and (keep_lt hm))
  have p := p.alu (ns := [step,1]) (w := step*2) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 2) rfl,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [step*2,8]) (w := ind (step < 4)) h rfl rfl rfl rfl rfl
    (by rw [a_lts,positive32 (by omega : step*2 < 2^31),positive32 (by decide)]; unfold ind; split_ifs <;> omega)
  have p := p.branch (w := ind (step < 4)) h rfl rfl rfl
  rw [show (if ind (step < 4) = 0 then 68+1 else 58) = (if step < 4 then 58 else 69)
    by simp [ind_eq]; split_ifs <;> omega] at p
  exact ⟨v,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem select (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0)
    (ha : AllowsMeet allow) (p : T.Walk i i 53 0 (labelled x m n r u z) []) :
    ∃ v : Ballots, T.Walk i (i+38) 69 4
      (bitRegs x m n r u z (v.same (rank x)) 8)
      (ballots (S := S) t i x v) := by
  have p := p.alu (ns := [invalid]) (w := invalid) h rfl rfl rfl rfl rfl rfl
  obtain ⟨a,p⟩ := p.vote (pc := aliveVote) (x := ind (active x)) h rfl rfl ha rfl rfl
  rw [norm_indicator] at p
  have p := p.alu (ns := [8,2]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.keep (bitRegs x m n r u z (mask a) 1)
    (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  obtain ⟨b,r₁⟩ := narrow h ha (mask_lt a) (by decide) p.resume
  obtain ⟨c,r₂⟩ := narrow h ha (keep_lt (mask_lt a)) (by decide) r₁.resume
  obtain ⟨d,r₃⟩ := narrow h ha (keep_lt (keep_lt (mask_lt a))) (by decide) r₂.resume
  exact ⟨⟨a,b,c,d⟩,((p.join r₁).join r₂).join r₃⟩

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.select
