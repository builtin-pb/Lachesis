import Kernels.SpeculativeTree.FineLatest
import Kernels.SpeculativeTree.FineRedux
import Kernels.SpeculativeTree.FineTests

/-! # PC 595–615. Only the no-hit case reduces fallback candidates. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow Lachesis.Float
open Chunk (weights base)
open FinalShared (dynName read write)
open CoarseStage (scaled pref crossing best)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

def IndexWord (x : Batch) (t : S.Thread) (allow : Record → Prop) : Prop :=
  ∀ v, allow (read (S:=S) t dynName 2048 v) ↔ v = .num (index x t.2.1.val)

def indexRead (x : Batch) (t : S.Thread) (j : Nat) :=
  (j,read (S:=S) t dynName 2048 (.num (index x t.2.1.val)))

def hitEvents (x : Batch) (t : S.Thread) (j : Nat) (d : Told) :=
  [indexRead x t (j+4),(j+7,Dispatch.barrier (S:=S) t (warpMeets t+3) 660 d)]

structure CandidateReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop where
  idx : IndexWord (S:=S) x t allow
  sent : OffersAt (S:=S) t (warpMeets t+3) 611 (proposes x t.2.1.val c (t.2.2.val/32)) allow
  sync : BarAt (S:=S) t (warpMeets t+4) 615 allow

structure Candidate where
  sent : Told
  sync : Told

def candidateSteps (t : S.Thread) := 15 + Chunk.leaderCost t.2.2.val

def Candidate.events (d : Candidate) (x : Batch) (t : S.Thread) (c j : Nat) :=
  let u := t.2.2.val
  [indexRead x t (j+4),
   (j+11,Dispatch.ballot (S:=S) t (warpMeets t+3) 611 (recent x t.2.1.val c u) d.sent)] ++
  publishWarp t (j+13) (warpLatest x t.2.1.val c (u/32)) ++
  [(j+14+Chunk.leaderCost u,Dispatch.barrier (S:=S) t (warpMeets t+4) 615 d.sync)]

def at616 (x : Batch) (t : S.Thread) (c : Nat) : Regs :=
  [(550,warpLatest x t.2.1.val c (t.2.2.val/32)),(551,ind (t.2.2.val ≠ 0))] ++ lastRegs x t

def at602 (x : Batch) (t : S.Thread) (c y : Nat) :=
  (540,recent x t.2.1.val c t.2.2.val)::at595 x t c y

include H
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem choose (ht : t.1.val%3 = 2) (hv : x.vocab ≤ 2097152)
    (ok : IndexWord (S:=S) x t allow)
    (p : T.Walk j j 595 (warpMeets t+3) (at595 x t c y) []) :
    T.Walk j (j+7) (if index x t.2.1.val = x.vocab then 602 else 660) (warpMeets t+3)
      (at602 x t c y) [indexRead x t (j+4)] := by
  let b := t.2.1.val
  let z := base c t.2.2.val
  have h := H.final_text (t:=t) ht
  have q := p
  have q := q.alu (ns:=[z+0,latest x b c z 0,ind (below 0 (weights x b (z+0)))])
    h rfl rfl rfl rfl rfl (latest_succ x b c z 0)
  have q := q.alu (ns:=[z+1,latest x b c z 1,ind (below 0 (weights x b (z+1)))])
    h rfl rfl rfl rfl rfl (latest_succ x b c z 1)
  have q := q.alu (ns:=[z+2,latest x b c z 2,ind (below 0 (weights x b (z+2)))])
    h rfl rfl rfl rfl rfl (latest_succ x b c z 2)
  have q := q.alu (ns:=[z+3,latest x b c z 3,ind (below 0 (weights x b (z+3)))])
    h rfl rfl rfl rfl rfl (latest_succ x b c z 3)
  have hi : index x b < 2^32 := (index_le x b).trans_lt (by omega)
  have q := FinalShared.load q h rfl rfl rfl
    (FinalShared.dynamic H ht (o:=2048) (k:=4) (u:=1) (by decide) (by decide) rfl rfl) hi ok
  have q := q.alu (ns:=[index x b,x.vocab]) (w:=ind (index x b ≠ x.vocab)) h rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show x.vocab < 2^32 by omega)])
  have q := q.branch (w:=ind (index x b ≠ x.vocab)) h rfl rfl rfl
  simp only [ind_eq,not_not] at q
  exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem found (ht : t.1.val%3 = 2) (hv : x.vocab ≤ 2097152)
    (hi : index x t.2.1.val ≠ x.vocab)
    (ok : IndexWord (S:=S) x t allow)
    (sync : BarAt (S:=S) t (warpMeets t+3) 660 allow)
    (p : T.Walk j j 595 (warpMeets t+3) (at595 x t c y) []) :
    ∃ d, T.Walk j (j+8) 661 (warpMeets t+4) (lastRegs x t) (hitEvents x t j d) := by
  have h := H.final_text (t:=t) ht
  have q := choose H ht hv ok p
  rw [ite_eq_right hi] at q
  obtain ⟨d,q⟩ := barrier q h rfl rfl sync
  exact ⟨d,q.keep _ ⟨rfl,rfl,rfl,rfl,trivial⟩⟩

theorem candidates (ht : t.1.val%3 = 2) (hv : x.vocab ≤ 2097152)
    (hc : crossing x t.2.1.val = some c) (hc' : c < 512)
    (hy : f32.ex false y = f32.ex false (scaled x t.2.1.val))
    (hi : index x t.2.1.val = x.vocab)
    (ok : CandidateReads (S:=S) x t c allow)
    (p : T.Walk j j 595 (warpMeets t+3) (at595 x t c y) []) :
    ∃ d : Candidate, T.Walk j (j+candidateSteps t) 616 (warpMeets t+5) (at616 x t c)
      (d.events x t c j) := by
  let u := t.2.2.val
  let b := t.2.1.val
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hw : u/32 < 32 := by omega
  have h := H.final_text (t:=t) ht
  have q := choose H ht hv ok.idx p
  rw [ite_eq_left hi] at q
  have yes := CoarseStage.threshold hy c
  rw [ite_eq_left (List.find?_some hc)] at yes
  have q := q.alu (ns:=[pref x b (c+1),y]) h rfl rfl rfl rfl rfl yes
  have q := q.branch (w:=1) h rfl rfl rfl
  rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at q
  have q := q.alu (ns:=[u%32,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero (u:=u%32) (by omega))
  have q := q.alu (ns:=[4294967295]) h rfl rfl rfl rfl rfl (a_mov _)
  have bound : recent x b c u < 2^32 :=
    latest_small x b (by unfold base;omega) (by unfold base;omega)
  obtain ⟨d,q⟩ := redux q h rfl rfl rfl rfl bound ok.sent (warp_redux x b hc' hw)
  have q := publish H ht q rfl rfl rfl rfl rfl (fun _ => rfl) ((latest_fit x b hc').bound _ hw)
  have q := q.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero hu)
  obtain ⟨bar,q⟩ := barrier q h rfl rfl ok.sync
  rw [show j+7+1+1+1+1+1+1+Chunk.leaderCost u+1+1 = j+candidateSteps t by
        unfold candidateSteps u;omega,
      show j+7+1+1+1+1+1+1+Chunk.leaderCost u+1 = j+14+Chunk.leaderCost u by omega] at q
  exact ⟨⟨d,bar⟩,q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end Lachesis.SpeculativeTree.Fine
