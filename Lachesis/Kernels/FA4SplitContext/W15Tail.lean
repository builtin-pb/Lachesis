import Kernels.FA4SplitContext.W15Toggle

/-! # The last return of the scheduler's mailbox

At F867 the two successors coincide. Whatever the reply, the lane
drains its last credit before leaving. -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n pc x : Nat} {b : Regs} (ht : t.1.val = 1)
include ht

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem done : Proof H t n 0 m 742 (drain n) := by
  refine empty ht rfl rfl rfl rfl ?_
  refine jump ht rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht (v:=12) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  exact branch ht (v:=1) rfl rfl rfl (fun _ => halt ht) (by omega)

theorem drain_edge :
    Proof H t n 0 m 741 (cycle n) := by
  intro s eq kn j Q i r k le path
  have line : (S.prog.env t).code[s.pc]? = some (some (644,true),.bra 742) := by
    rw [eq]; exact (Tile.text H ht).code rfl
  cases path with
  | here _ h => exact .other (clear rfl line h)
  | @more _ _ y l _ _ h hr _ rest =>
    have q := silent_step Q hr (clear rfl line h)
    obtain ⟨jump,keep⟩ := Tile.edge H ht line h
    rw [eq] at jump
    change y.pc ∈ [742,742,5311] at jump
    simp only [List.mem_cons,List.not_mem_nil,or_false,← or_assoc,or_self] at jump
    have data : Knows y (cycle n) := by
      intro d w hh
      rw [keep d (by simp [Instr.dsts])]
      exact kn hh
    rcases jump with past|end_
    · refine done ht past ?_ q le_rfl rest
      intro d v hv
      apply data
      refine Keeps.lookup ?_ hv
      repeat' first | exact True.intro | refine And.intro rfl ?_
    exact (end_code ht end_ rest).elim

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16384 in
theorem consume :
    Proof H t n 3 m 734 (cycle n) := by
  refine alu ht (v:=(n+2)%2) rfl rfl rfl rfl rfl (toggle (n+1)) ?_
  refine select ?_ (full_wait ht (load_batch ht ?_))
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine skip ht (j:=738) (ds:=[466,469,130,137,37,43]) rfl (by decide +kernel) ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine signal ht (tx:=0) (n':=n+1) (h':=0) rfl rfl rfl (Tile.mail H ht).empty
    rfl rfl (by decide) (fun q => .give q) ?_ (by simp [half,fixed]) ?_
  · rintro i r Q ⟨v,rfl⟩ hr _
    exact Q.ret rfl (phase Q.start hr)
  refine alu ht (v:=(n+1)%2) rfl rfl rfl rfl rfl (toggle n) ?_
  refine select ?_ (drain_edge ht)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.consume
