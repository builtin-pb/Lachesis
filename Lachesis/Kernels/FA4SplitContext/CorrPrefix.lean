import Kernels.FA4SplitContext.CorrAddress

/-! # Arbitrary query replies at F4220 and F4223

Even a bad address, producing a failed load and an arbitrary register
contents, suffices to continue the confinement proof. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow
open Combine.Control (targets assigned)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {n pc x : Nat} {b : Regs} {d : Src Reg}

namespace Rows
def registers (r : Rows c) (tid : Nat) : Regs :=
  (3175,r.split)::(3157,r.prefixQ)::(3161,r.extent)::entry c tid r.job r.par

def ids := [3175,3157,3161,3152,3101,3102,3044,3146,0,17,18,19,20,22,23,24,25,27,28,29,37,2983]
end Rows

variable (ht : t.1.val = 1)
include ht

theorem any_read {addr : Nat}
    (hp : Nat.blt pc 5309)
    (code : forward.line pc = (none,.ld .weak (.sp .global) 4 [x] d))
    (value : opd 0 b d = some addr)
    (next : ∀ v, Proof H t n (pc+1) ((x,v)::b)) : Proof H t n pc b := by
  intro s eq kn i m z le path
  have line := (Tile.text H ht).code (pc:=pc) hp
  rw [code,← eq] at line
  cases path with
  | done => exact clean_fits line rfl
  | @step _ _ _ _ y _ h _ rest =>
    obtain ⟨jump,keep⟩ := Tile.edge H ht line h
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at jump
    rcases jump with go|end_
    · have init : ∀ a ∈ [d], ∃ v, s.val (S.prog.env t) a = some v := by
        intro a ha
        rw [List.mem_singleton.mp ha]
        exact ⟨_,kn.opd (Tile.text H ht) value⟩
      obtain ⟨v,hv⟩ := assigned rfl init line h x (.head _)
      refine next v (s:=y) (by omega) ?_ (Nat.le_of_succ_le le) rest
      intro a w ha
      rw [List.lookup_cons] at ha
      split at ha
      · rename_i he
        cases ha
        rwa [beq_iff_eq.mp he]
      rename_i he
      rw [keep _ (by simp [Instr.dsts,beq_eq_false_iff_ne.mp he])]
      exact kn ha
    exact end_code ht end_ rest

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 16384 in
theorem enter
    (next : ∀ r : Rows c, Proof H t n 3548 (r.registers t.2.2.val)) :
    Visits H t n := by
  intro j par
  let off := wide j.b 4
  let addr := (c.base .cuQ + off) % 2^64
  refine alu ht (v:=off) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=addr) rfl rfl rfl rfl rfl rfl ?_
  refine any_read ht (addr:=ofInt 64 ((addr : Int)+0)) rfl rfl rfl fun u => ?_
  refine skip ht (j:=3517)
    (ds:=[3157,3156,3155,3152,3101,3102,3044,3146,0,17,18,19,20,22,23,24,25,27,28,29,37,2983])
    rfl (by decide +kernel) ?_
  refine any_read ht (addr:=ofInt 64 ((addr : Int)+4)) rfl rfl rfl fun v => ?_
  let len := ofInt 32 ((v:Int)-u)
  let r : Rows c := ⟨j,par,u,len⟩
  refine alu ht (v:=len) rfl rfl rfl rfl rfl rfl ?_
  refine sel (b':=(3157,u)::(3161,len)::entry c t.2.2.val j par) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine skip ht (j:=3532)
    (ds:=[3157,3161,3152,3101,3102,3044,3146,0,17,18,19,20,22,23,24,25,27,28,29,37,2983])
    rfl (by decide +kernel) ?_
  refine alu ht (v:=r.split) rfl rfl rfl rfl rfl (a_low (k:=16) rfl (by decide)) ?_
  exact skip ht (ds:=Rows.ids) rfl (by decide +kernel) (next r)

end Lachesis.FA4SplitContext.Corr
