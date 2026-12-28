import Kernels.SpeculativeTree.Sites
import Kernels.SpeculativeTree.BufferElements
import Proofs.Kit.Flow.Arith

/-! # Enter each grid after the stream prologue

The three decodes number their special registers independently. Chunk
uses a two-dimensional grid. Its request is the y coordinate, its
chunk the x coordinate. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}

def walkInit (t : S.Thread) : Regs :=
  [(0,t.2.1.val),(1,32),(2,t.2.2.val)]

def chunkInit (t : S.Thread) (x : Batch) : Regs :=
  [(0,t.2.1.val % x.chunks),(1,t.2.1.val / x.chunks),(2,t.2.2.val),
   (3,t.2.2.val%32),(4,x.chunks)]

def finalInit (t : S.Thread) : Regs :=
  [(0,t.2.1.val),(1,t.2.2.val),(2,t.2.2.val%32)]

private theorem sreg_init {b : Regs} (t : S.Thread) {regs : List PTX.SReg}
    (h : S.launches[t.1].d.sregs = regs)
    (correct : ∀ x y, (x,y) ∈ b → regs[x]?.map
      (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) = some y) :
    Knows (S.prog.env t).start b := by
  have init (r : Nat) : (S.prog.env t).start.regs r = S.launches[t.1].d.sregs[r]?.map
      (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  intro x y hv
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hv
  rw [init,h]
  exact correct _ _ (by rw [eq]; simp)

variable (H : History S programs n calls)
include H

theorem walk_regs (ht : t.1.val%3 = 0) : Knows (S.prog.env t).start (walkInit t) := by
  refine sreg_init t (regs:=[.ctaid .x,.ntid .x,.tid .x]) (by rw [H.walk_program ht]; rfl) ?_
  intro x y mem
  obtain ⟨hc,hu⟩ := (H.thread_lt t).1 ht
  simp only [walkInit,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change some (t.2.1.val % S.launches[t.1].ℓ.grid.1) = _
    rw [(H.walk_shape ht).1,Nat.mod_eq_of_lt hc]
  · change some S.launches[t.1].ℓ.block.1 = _
    rw [(H.walk_shape ht).2.1]
  · change some (t.2.2.val % S.launches[t.1].ℓ.block.1) = _
    rw [(H.walk_shape ht).2.1,Nat.mod_eq_of_lt hu]

theorem chunk_regs (ht : t.1.val%3 = 1) :
    Knows (S.prog.env t).start (chunkInit t (calls (t.1.val/3))) := by
  refine sreg_init t (regs:=[.ctaid .x,.ctaid .y,.tid .x,.laneid,.nctaid .x])
    (by rw [H.chunk_program ht]; rfl) ?_
  intro x y mem
  obtain ⟨hc,hu⟩ := (H.thread_lt t).2.1 ht
  simp only [chunkInit,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change some (t.2.1.val % S.launches[t.1].ℓ.grid.1) = _
    rw [(H.chunk_shape ht).1]
  · change some (t.2.1.val / S.launches[t.1].ℓ.grid.1 % S.launches[t.1].ℓ.grid.2.1) = _
    have pos := (H.inputs t.1).chunks.1
    rw [(H.chunk_shape ht).1,Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rwa [Nat.mul_comm]))]
  · change some (t.2.2.val % S.launches[t.1].ℓ.block.1) = _
    rw [(H.chunk_shape ht).2.1,Nat.mod_eq_of_lt hu]
  · rfl
  · change some S.launches[t.1].ℓ.grid.1 = _
    rw [(H.chunk_shape ht).1]

theorem final_regs (ht : t.1.val%3 = 2) : Knows (S.prog.env t).start (finalInit t) := by
  refine sreg_init t (regs:=[.ctaid .x,.tid .x,.laneid]) (by rw [H.final_program ht]; rfl) ?_
  intro x y mem
  obtain ⟨hc,hu⟩ := (H.thread_lt t).2.2 ht
  simp only [finalInit,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change some (t.2.1.val % S.launches[t.1].ℓ.grid.1) = _
    rw [(H.final_shape ht).1,Nat.mod_eq_of_lt hc]
  · change some (t.2.2.val % S.launches[t.1].ℓ.block.1) = _
    rw [(H.final_shape ht).2.1,Nat.mod_eq_of_lt hu]
  · rfl

def entryStep (t : S.Thread) := if t.1.val = 0 then 0 else 2

def entryEvents (t : S.Thread) (a l : Nat) :=
  (if t.1.val = 0 then [] else [(0,startWait)]) ++
    argEvents (S:=S) t.1 a (entryStep (S:=S) t) l

def walkLoaded (t : S.Thread) (x : Batch) : Regs :=
  let k := { S.launches[t.1].ℓ with args := x.walkArgs }
  argRegs k 5 6 (argRegs k 3 5 (argRegs k 0 3 (walkInit t) 2) 1) 12

def walkEvents (t : S.Thread) :=
  entryEvents t 0 2 ++ argEvents (S:=S) t.1 3 (entryStep t+2) 1 ++
    argEvents (S:=S) t.1 5 (entryStep t+3) 12

def chunkLoaded (t : S.Thread) (x : Batch) : Regs :=
  argRegs { S.launches[t.1].ℓ with args := x.chunkArgs } 0 5 (chunkInit t x) 8

def finalLoaded (t : S.Thread) (x : Batch) : Regs :=
  argRegs { S.launches[t.1].ℓ with args := x.finalArgs } 4 3 (finalInit t) 8

variable {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  (start : T.state 0 = (S.prog.env t).start)
  (ok : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v)))
include start ok

theorem walk_entry (ht : t.1.val%3 = 0) :
    T.Walk 0 (entryStep t + 15) 15 0 (walkLoaded t (calls (t.1.val/3))) (walkEvents t) := by
  have p := H.beginAt (t:=t) (T:=T) start (H.walk_regs ht)
  have q := H.args p (H.walk_text ht) (a:=0) (r:=3) (l:=2) (by decide)
    (by rw [H.walk_program ht]; exact walkText.at0) ok
  have q := H.args q (H.walk_text ht) (a:=3) (r:=5) (l:=1) (by decide)
    (by rw [H.walk_program ht]; exact walkText.at2) ok
  have q := H.args q (H.walk_text ht) (a:=5) (r:=6) (l:=12) (by decide)
    (by rw [H.walk_program ht]; exact walkText.at3) ok
  simp only [argRegs,KLaunch.arg,(H.walk_shape ht).2.2.2] at q
  exact q

theorem chunk_entry (ht : t.1.val%3 = 1) :
    T.Walk 0 (entryStep t + 8) 8 0 (chunkLoaded t (calls (t.1.val/3))) (entryEvents t 0 8) := by
  have p := H.beginAt (t:=t) (T:=T) start (H.chunk_regs ht)
  have q := H.args p (H.chunk_text ht) (a:=0) (r:=5) (l:=8) (by decide)
    (by rw [H.chunk_program ht]; exact chunkText.at0) ok
  simp only [argRegs,KLaunch.arg,(H.chunk_shape ht).2.2.2] at q
  exact q

theorem final_entry (ht : t.1.val%3 = 2) :
    T.Walk 0 (entryStep t + 8) 8 0 (finalLoaded t (calls (t.1.val/3))) (entryEvents t 4 8) := by
  have p := H.beginAt (t:=t) (T:=T) start (H.final_regs ht)
  have q := H.args p (H.final_text ht) (a:=4) (r:=3) (l:=8) (by decide)
    (by rw [H.final_program ht]; exact finalText.at0) ok
  simp only [argRegs,KLaunch.arg,(H.final_shape ht).2.2.2] at q
  exact q

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.walk_entry
#print axioms Lachesis.SpeculativeTree.History.chunk_entry
#print axioms Lachesis.SpeculativeTree.History.final_entry
