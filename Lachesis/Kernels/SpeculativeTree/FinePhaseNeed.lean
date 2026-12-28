import Kernels.SpeculativeTree.FinePhaseInput

/-! # Reading records, and eliminating records with no returned data -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open FinalShared (read write)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {x : Batch} {t : S.Thread}
  {y m i j k pc v : Nat} {r : Record} {a : Access Location Empty .thread}
  {u : Told} {f : Nat → Nat} {test : Record → Prop} {early : Prop}

theorem Needed.barrier (h : Needed a)
    (ha : Ev.acc a ∈ (Dispatch.barrier (S:=S) t m pc u).own.flatten) : False := by
  simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>
    simp [Needed,Op.reads,Op.writes,Chunk.LocalByte,History.bar,History.meet] at h

theorem Needed.ballot (h : Needed a)
    (ha : Ev.acc a ∈ (Dispatch.ballot (S:=S) t m pc v u).own.flatten) : False := by
  simp [Dispatch.ballot,Dispatch.rendezvous] at ha
  rcases ha with rfl|rfl <;>
    simp [Needed,Op.reads,Op.writes,Chunk.LocalByte,History.meet] at h

theorem Needed.write {name : String} (h : Needed a)
    (ha : Ev.acc a ∈ (FinalShared.write (S:=S) t name i v).own.flatten) : False := by
  simp [FinalShared.write] at ha
  subst a
  exact Bool.false_ne_true h.1

theorem Needed.vec {ls sem vs} (h : Needed a)
    (ha : Ev.acc a ∈ (writeVec ls sem k vs).own.flatten) : False := by
  simp only [writeVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
  obtain ⟨⟨_,_⟩,_,e⟩ := ha
  cases e
  exact Bool.false_ne_true h.1

theorem Needed.publish (h : Needed a) (hr : (i,r) ∈ publishWarp t j v)
    (ha : Ev.acc a ∈ r.own.flatten) : False := by
  unfold publishWarp at hr
  split at hr
  · cases List.mem_singleton.mp hr; exact h.write ha
  cases hr

theorem Input.single {fp : List Location}
    (h : Ev.acc a ∈ (Dispatch.oneRead fp (.num v)).own.flatten)
    (before : early) (ok : test (Dispatch.oneRead fp (.num v)))
    (value : Answer x t y m fp v) :
    Input x t y m test (Dispatch.oneRead fp (.num v)) a early := by
  cases List.mem_singleton.mp h
  exact ⟨before,ok,v,rfl,value⟩

theorem Input.args {b : Nat}
    (h : (i,r) ∈ argEvents (S:=S) t.1 k j b)
    (ha : Ev.acc a ∈ r.own.flatten) (H : History S programs n calls)
    (ht : t.1.val%3 = 2) (bound : k+b ≤ 12)
    (before : ∀ w < b, i = j+w → early)
    (ok : ∀ p v, test (argumentRead (S:=S) t.1 p 0 p.size (.num v))) :
    Input x t y m test r a early := by
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
  have hw := List.mem_range.mp hw
  have lt : k+w < S.launches[t.1].d.params.length := by
    rw [H.final_program ht]
    change k+w < 12
    omega
  obtain ⟨p,hp⟩ : ∃ p, S.launches[t.1].d.params[k+w]? = some p :=
    ⟨_,List.getElem?_eq_getElem lt⟩
  simp only [hp,Option.getD_some,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact Input.single ha (before w hw rfl) (ok _ _) (.argument hp)

end Lachesis.SpeculativeTree.Fine
