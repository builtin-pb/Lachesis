import Kernels.FA4Backward.Main.ForwardStatAt
import Kernels.FA4Backward.Main.LoadReadIssue

/-! # The eight CTA-local releases of each statistics buffer -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Main.Compute Load.Feed

private theorem freeLog (hi : i < work D t) (l : lane t = 0) :
    (statEnd D true i t)[Load.Feed.log.sendBack D t i]? =
      some (.signal (sharedBytes (block t) 40 8) .cta .release 0) := by
  rw [statEnd,ite_eq_right hi.ne,ite_eq_left rfl,sendBack,probabilities,notify,
    ← List.append_assoc,releaseRow,gate,ite_eq_left l]
  have last (g : List Act) (a : Act) : (g ++ [a])[(g ++ [a]).length-1]? = some a := by
    rw [List.length_append,List.length_singleton,Nat.add_sub_cancel]
    exact first_get
  exact last _ _

private theorem freeDot (hi : i < work D t) (l : lane t = 0) :
    (statEnd D false i t)[Load.Feed.dot.sendBack D t i]? =
      some (.signal (sharedBytes (block t) 56 8) .cta .release 0) := by
  rw [statEnd,ite_eq_right hi.ne,ite_eq_right (by decide),sendBack,Compute.iteration]
  simp only [← List.length_append]
  apply follow_get
  simp only [Compute.send,a2735,releaseRow,gate,l,↓reduceIte]
  rfl


theorem Clock.returnStats {z : Load.Feed} (h : Active D t)
    (hi : i < work D t) (stat : z.localWord = true)
    (ctx : Clock σ D pos (due (z.ready+8) i (block t))) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) (z.ready+8)) i := by
  have kind : z = .log ∨ z = .dot := by cases z <;> first | contradiction | simp
  intro k hk
  have lim : k < 8 := by rcases kind with rfl|rfl <;> exact hk
  obtain ⟨u,hu,c,w,l,eq⟩ := member_at (c:=block t) h rfl (show 4+k < 16 by omega)
    (show 0 < 32 by decide)
  have live := hi.trans_eq eq.symm
  have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
  let front := decide (z = .log)
  have time : due (z.ready+8) i (block t) = 8*i+(if front then 3 else 6) := by
    rcases kind with rfl|rfl <;> rfl
  have atR : (statEnd D front i u)[z.sendBack D u i]? =
      some (.signal (sharedBytes (block u) (z.ready+8) 8) .cta .release 0) := by
    rcases kind with rfl|rfl
    · exact freeLog live l
    exact freeDot live l
  have place : z.sendAt false D u i (warp u-4) = (statBook D u).baseAt i + z.sendBack D u i := by
    rcases kind with rfl|rfl <;> rfl
  rw [time] at ctx
  obtain ⟨atJ,paid⟩ := slice (stat_path D ⟨hw,live.le⟩ front)
    (ctx.stat (b:=front) hu hw live.le) atR place
  obtain ⟨_,a,hr,ev⟩ := fired (crossed ctx.before ctx.emb hu paid) atJ
  have tick := release_ticket hu hw l live stat
  rw [← c,show k = warp u-4 by omega]
  exact ⟨a,.inl (tick.release stat rfl hr ev)⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.returnStats
