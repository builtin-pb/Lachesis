import Kernels.FA4Backward.Main.HandleTailStep
import Kernels.FA4Backward.Main.HandleTailExit

/-! # The real deallocation with an arbitrary base

An invalid base can fail in the performing lane. In every lane, the
only possible accesses are to this warp slot, its pair's allocator
and the CTA's Tensor Memory. In particular the pair's hand-over byte
is used by allocation only. -/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {s z : State} {r : Record}
    {c x : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

private theorem notWord : ¬Protected (Alloc.word c) := by
  rintro ⟨d,hd|hd|hd⟩
  · obtain ⟨j,_,eq⟩ := mem_sharedBytes.mp hd
    simp [FA4Causal.sm_eq,Alloc.word] at eq
  · simp [Alloc.word,Alloc.hand] at hd
  · simp [Alloc.word,gate] at hd

private theorem noCell : ∀ a b, (a,b) ∈ Alloc.cells c → ¬Protected (a,b) := by
  intro a b hl
  obtain ⟨i,_,j,_,eq⟩ := Alloc.mem_cells.mp hl
  rw [eq]
  exact cell_outside

private theorem atWord : ∀ a b, (a,b) = Alloc.word c → ¬Protected (a,b) := by
  intro a b eq
  rw [eq]
  exact notWord

private def free (t : S.Thread) (x : Nat) (u : Told) (v : Pick) : List (List (Ev Place)) :=
  let l := Alloc.word (block t)
  let q := block t%2
  (if lane t = 0 then
     [[.acc ⟨[l],.rmw .weak (.dealloc q x 16) none (u.own 2)⟩,
       .acc ⟨Alloc.cells (block t),.rmw .weak (.dealloc q x 16) none (u.own 3)⟩]]
   else []) ++
    (if v.num 0 != 0 then [[.acc ⟨[l],.read .weak (.wait (.freed (1-q) x 16)) (u.own 4)⟩]] else [])

private theorem during (t : S.Thread) (x : Nat) (u : Told) (v : Pick) :
    ∀ st ∈ free t x u v, ∀ e ∈ st, ∀ l ∈ e.fp, ¬Protected l := by
  unfold free
  dsimp only
  split_ifs <;> simp [Ev.fp] <;>
    repeat' first | exact atWord | exact noCell | constructor

theorem relinquish : Outside t (.relinquish t) := by
  rintro m r ⟨⟨u,v,_,rfl⟩,_⟩
  refine sync_avoid ?_
  unfold Alloc.giveUp
  dsimp only
  split_ifs <;> simp [Ev.fp] <;>
    exact atWord

theorem dealloc : Outside t (.dealloc t) := by
  rintro m r ⟨⟨u,v,_,rfl⟩,_⟩
  exact sync_avoid (during t 0 u v)

private def instr : Instr Reg := .dealloc (.reg 654) (.reg 1193)

private theorem free_step (h : Active D t) (ha : s.regs 654 = some x)
    (hb : s.regs 1193 = some 512) (u : Told) (v : Pick) :
    Instr.step (S.prog.env t) s u v instr =
      if lane t = 0 ∧ x%2^32 ≠ 0 then none else
      meetStep (S.prog.env t) s instr (Nat.pair 512 x) false u v (free t x u v)
        (some s) (ArgOk (Nat.pair 512 x) u.ins) := by
  obtain ⟨p,hp,_⟩ := h.alloc_pair
  by_cases lead : lane t = 0 <;> by_cases zero : x%4294967296 = 0 <;>
    simp [instr,Instr.step,TState.val,ha,hb,show nUnits 512 = some 16 from rfl,
      show unitCols * 16 = 512 from rfl,show tmemLanes = 128 from rfl,h.alloc_span,h.allocator,
      h.alloc_side,tcStep,h.leads,Env.peerWait,hp,lead,zero,free]

theorem free_next (h : Active D t) (path : Range s) (pos : s.pc = 1609)
    (step : Next (S.prog.env t) s r z) :
    Avoid r ∧ z.pc = 1610 ∧ z.regs 38 = some 12 := by
  have line : (S.prog.env t).code[s.pc]? = some (none,instr) := by
    rw [pos,h.text.code rfl]
    rfl
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp path.set
  have hc := path.count pos
  rcases step with actual|fault
  · obtain ⟨u,v,did⟩ := took line rfl actual
    rw [free_step h hx hc] at did
    split at did
    · cases did
    obtain ⟨_,recEq,next⟩ := meetStep_read did
    have record : r = sync t s.meets 1609 (Nat.pair 512 x) false u (free t x u v)
        (ArgOk (Nat.pair 512 x) u.ins) := by
      rw [← recEq]
      simp only [maskAt_full (show instr.mask = some (.imm full) from rfl),MeetOk,sync,
        syncEvs,meetEv,pos]
      split <;> rename_i cond <;> simp only [cond,↓reduceIte] <;> rfl
    rw [record,← next]
    refine ⟨sync_avoid (during t x u v),?_⟩
    split <;> exact ⟨congrArg (·+1) pos,path.role⟩
  have out := fault.of_set line (by
    intro a ha
    simp [Guard.srcs,instr,Instr.srcs] at ha
    rcases ha with rfl|rfl <;> simp [TState.val,hx,hc])
  rw [out.1,out.2.1]
  have keep : z.regs 38 = s.regs 38 := out.2.2 38
  exact ⟨by simp [Avoid,Ev.fp],congrArg (·+1) pos,
    keep.trans path.role⟩

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.free_next
