import Kernels.SparseAttention.SharedOExchange
import Kernels.SparseAttention.SharedOAddress

/-! # The four batches of staged output -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y z j i w a r m p I pc : Nat} {q : Tree} {s : Frame} {b : Bool}
    {next : Told → Pick → Tree} {f : Nat → Nat}

variable {z' : Frame} {tick : Option MbOp} {R : Rec}

theorem changeFrame (quiet : Quiet t R) (pair : s.x = z'.x) (full : s.y = z'.y)
    (out : z'.clear = true → Proxy R ∨ s.clear = true ∧ ¬Chunk R)
    (send : Delivers s.sends z'.sends R) (win : Opens s z' tick R) :
    Step H t s z' tick R :=
  carry (fun _ hr h => (Named.no_turn hr (quiet _)).trans (h.trans pair))
    (fun _ hr h => (Named.no_turn hr (quiet _)).trans (h.trans full)) out send win

private theorem chunks (hw : wp t < 4) (vis : AtRow H t r p I) (hj : j < 4)
    (more : Checks H t (batch (I+tiles k r-1) p j 8 false) q) :
    Checks H t (batch (I+tiles k r-1) p j 0 true)
      (Tree.oWrite t ((I+tiles k r-1)%3) j a f q) := by
  let B := I+tiles k r-1
  refine loop (frame := fun v => batch B p j v (decide (v=0))) ?_ more
  intro v hv tail rest
  refine .ask ?_ (fun _ _ => rest)
  rintro _ _ _ _ ⟨n,_,rfl⟩
  refine ⟨⟨?_,fun _ => ⟨r,p,I,j,v,n,vis,hj,hv,⟨_,rfl⟩,rfl⟩,
    by simp [Bulk],by simp [Bell],by simp [Output.chunk]⟩,fun _ => ?_⟩
  · rintro a ⟨st,h,mem⟩ _ c o peer hit
    cases h
    cases List.mem_singleton.mp mem
    have lim := (chunk_byte hw hj hv hit).bounds
    unfold Soft.PeerByte at peer
    omega
  · apply changeFrame
    · simp [Quiet,Named.Mark]
    · rfl
    · rfl
    · simp [batch]
    · exact .inl rfl
    · exact ⟨rfl,by simp [Door],.inr ⟨8*j+v,rfl,rfl⟩⟩

private theorem sent (vis : AtRow H t r p I) (hj : j < 4)
    (more : Checks H t (batch (I+tiles k r-1) p (j+1) 0 true) q) :
    Checks H t (batch (I+tiles k r-1) p (j+1) 0 true)
      (Tree.oSend t r ((I+tiles k r-1)%3) j q) := by
  unfold Tree.oSend
  split
  · rename_i hw
    refine meeting (by simp) ?_
    intro _ _
    split
    · rename_i yes
      refine .ask ?_ (fun _ _ => more)
      rintro _ u _ _ rfl
      exact ⟨⟨by simp [Accesses,Spot,storeRec],by simp [Chunk,storeRec],
        fun _ => ⟨r,p,I,j,u.unit 0 1,vis,hj,hw,yes,rfl,rfl⟩,by simp [Bell,storeRec],by simp⟩,
        fun _ => changeFrame (by simp [Quiet,Named.Mark,storeRec]) rfl rfl
          (fun _ => .inr ⟨rfl,by simp [Chunk,storeRec]⟩) (.inl rfl)
          (nonstore _ (by simp [Door,storeRec]) rfl)⟩
    · exact more
  · exact more

private theorem flush (more : Checks H t (batch i p j 8 true) q) :
    Checks H t (batch i p j 8 false) (Tree.fence (.proxy (.sp .shared)) q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨⟨by simp [Accesses,Spot],by simp [Chunk],by simp [Bulk],
    by simp [Bell],by simp⟩,fun _ => ?_⟩
  apply changeFrame
  · simp [Quiet,Named.Mark]
  · rfl
  · rfl
  · exact fun _ => .inl rfl
  · exact .inl rfl
  · exact ⟨rfl,by simp [Door],.inr ⟨8*j+8,rfl,rfl⟩⟩

private theorem boundary (vis : AtRow H t r p I) (hj : j < 4)
    (more : Checks H t (batch (I+tiles k r-1) p (j+1) 0 true) q) :
    Checks H t (batch (I+tiles k r-1) p j 8 false) (Tree.oBarrier t j q) := by
  let B := I+tiles k r-1
  have stop : Checks H t (batch B p j 8 true) (Tree.bar t (Output.syncPC j) .all q) := by
    refine bar (z := batch B p (j+1) 0 true)
      (by simp [batch,(separate (wp t)).symm]) rfl rfl ?_ rfl ?_ more
    · simp [batch,Nat.mul_add]
    · exact fun _ => .inr ⟨r,p,I,vis,by simp [batch,B,tiles]; omega,
        by simp [batch,B,tiles]; omega⟩
  refine flush ?_
  split
  · exact fence stop
  · exact stop

theorem unitBatch (hw : wp t < 4) (vis : AtRow H t r p I) (hj : j < 4)
    (more : Checks H t (batch (I+tiles k r-1) p (j+1) 0 true) q) :
    Checks H t (batch (I+tiles k r-1) p j 0 true)
      (Tree.oBatch t r ((I+tiles k r-1)%3) j b a q) := by
  have ending := boundary vis hj (sent vis hj more)
  cases b with
  | false =>
    simp only [Tree.oBatch,Bool.false_eq_true,↓reduceIte]
    exact chunks hw vis hj ending
  | true =>
    simp only [Tree.oBatch,↓reduceIte]
    exact load (fun _ _ => complete (chunks hw vis hj ending))

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.unitBatch
