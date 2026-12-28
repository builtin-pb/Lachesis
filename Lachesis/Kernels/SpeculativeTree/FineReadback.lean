import Kernels.SpeculativeTree.FineCandidate

/-! # PC 661–668. Read out the result of atomic minimum, or the fallback. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (row)
open FinalShared (dynName read)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j m : Nat} {x : Batch}

structure ExitReads (x : Batch) (t : S.Thread) (m : Nat) (allow : Record → Prop) : Prop where
  sync : BarAt (S:=S) t m 661 allow
  idx : IndexWord (S:=S) x t allow
  last : index x t.2.1.val = x.vocab → ∀ v,
    allow (read (S:=S) t dynName 2052 v) ↔ v = .num (fallback x t.2.1.val)
  params : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v))

def readSteps (x : Batch) (b : Nat) := if index x b = x.vocab then 8 else 4

def finalReads (x : Batch) (t : S.Thread) (j m : Nat) (d : Told) :=
  [(j,Dispatch.barrier (S:=S) t m 661 d),indexRead x t (j+1)] ++
  if index x t.2.1.val = x.vocab then
    [(j+4,read (S:=S) t dynName 2052 (.num (fallback x t.2.1.val)))]
  else []

def at669 (x : Batch) (t : S.Thread) : Regs := (614,result x t.2.1.val)::lastRegs x t

include H
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem readback (ht : t.1.val%3 = 2) (hv : 0 < x.vocab) (hv' : x.vocab ≤ 2097152)
    (ok : ExitReads (S:=S) x t m allow)
    (p : T.Walk j j 661 m (lastRegs x t) []) :
    ∃ d, T.Walk j (j+readSteps x t.2.1.val) 669 (m+1) (at669 x t) (finalReads x t j m d) := by
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  obtain ⟨d,q⟩ := barrier p h rfl rfl ok.sync
  have hi : index x b < 2^32 := (index_le x b).trans_lt (by omega)
  have q := FinalShared.load q h rfl rfl rfl
    (FinalShared.dynamic H ht (o:=2048) (k:=4) (u:=1) (by decide) (by decide) rfl rfl) hi ok.idx
  have q := q.alu (ns:=[index x b,x.vocab]) (w:=ind (index x b ≠ x.vocab)) h rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show x.vocab < 2^32 by omega)])
  have q := q.branch (w:=ind (index x b ≠ x.vocab)) h rfl rfl rfl
  simp only [ind_eq,not_not] at q
  refine ⟨d,?_⟩
  unfold at669 result readSteps finalReads
  by_cases he : index x t.2.1.val = x.vocab
  · simp only [ite_eq_left he]
    rw [ite_eq_left he] at q
    have hf : fallback x b < 2^32 := by
      have hf : fallback x b = 2^32-1 ∨ fallback x b < x.vocab := best_cases ..
      omega
    have q := FinalShared.load q h rfl rfl rfl
      (FinalShared.dynamic H ht (o:=2052) (k:=4) (u:=1) (by decide) (by decide) rfl rfl)
      hf (ok.last he)
    have q := q.alu (ns:=[fallback x b,4294967295]) (w:=ind (fallback x b = 2^32-1))
      h rfl rfl rfl rfl rfl (by rw [a_eq,Nat.mod_eq_of_lt hf]; rfl)
    have q := q.alu (ns:=[x.vocab,4294967295]) (w:=x.vocab-1) h rfl rfl rfl rfl rfl
      (by rw [a_add];omega)
    have q := q.alu (ns:=[x.vocab-1,fallback x b,ind (fallback x b = 2^32-1)]) h rfl rfl rfl rfl rfl
      (a_sel_ind ..)
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  · simp only [ite_eq_right he]
    rw [ite_eq_right he] at q
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
