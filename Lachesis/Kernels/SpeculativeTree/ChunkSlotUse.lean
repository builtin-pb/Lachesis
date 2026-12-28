import Kernels.SpeculativeTree.ChunkSlotTimes

/-! # An actual store must be one of the scheduled publications -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open FinalShared (dynName)
open CoarseStage (crossing)
variable {S : Launches} {t : S.Thread} {p : Plan} {x : Batch} {a : Access Location Empty .thread}
    {r : Record} {s m pc v i j k c y : Nat} {rs : List (Nat × Record)}
    {ok : Record → Prop} {u : Told}

structure Sends (r : Record) (a : Access Location Empty .thread) : Prop where
  mem : Ev.acc a ∈ r.own.flatten
  writes : a.op.writes
  shared : Chunk.LocalByte a

namespace Sends
theorem touch (h : Sends r a) : Chunk.Touch r := by
  obtain ⟨st,hs,ha⟩ := List.mem_flatten.mp h.mem
  exact ⟨st,hs,a,ha,h.shared⟩

theorem one {b} (h : Sends ⟨[[.acc b]],[]⟩ a) : a = b := by
  simpa using h.mem

theorem barrier (h : Sends (Dispatch.barrier (S:=S) t m pc u) a) : False := by
  have ht := h.touch
  simp [Chunk.Touch,Dispatch.barrier,Dispatch.rendezvous,barEvs,Chunk.LocalByte,
    Dispatch.History.bar,Dispatch.History.meet] at ht

theorem ballot (h : Sends (Dispatch.ballot (S:=S) t m pc v u) a) : False := by
  have ht := h.touch
  simp [Chunk.Touch,Dispatch.ballot,Dispatch.rendezvous,Chunk.LocalByte,Dispatch.History.meet] at ht

theorem read {ls val} (h : Sends (Dispatch.oneRead ls val) a) : False := by
  have hw := h.writes
  rw [h.one] at hw
  contradiction

theorem vector {ls sem} (h : Sends (readVec ls sem u) a) : False := by
  have mem := h.mem
  simp only [readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at mem
  obtain ⟨⟨_,_⟩,_,eq⟩ := mem
  cases eq
  exact Bool.false_ne_true h.writes

theorem arguments {κ : Fin S.launches.length} {n b : Nat}
    (hr : (i,r) ∈ argEvents (S:=S) κ b j n) (h : Sends r a) : False := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
  cases eq
  exact read h

theorem gather {f : Nat → Nat} (hr : (i,r) ∈ gatherEvents t f j) (h : Sends r a) : False := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
  cases eq
  exact vector h

theorem series {stride : Nat} {f d}
    (hr : (i,r) ∈ Fine.series t j m pc stride f d) (h : Sends r a) : False := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
  cases eq
  exact ballot h

theorem publish (hr : (i,r) ∈ publishWarp t j v) (h : Sends r a) :
    i = j ∧ a = ⟨FinalShared.bytes t dynName (32+4*(t.2.2.val/32)),.write .weak v⟩ := by
  unfold publishWarp at hr
  split at hr
  · cases List.mem_singleton.mp hr
    exact ⟨rfl,h.one⟩
  cases hr

end Sends

/-- Both the write's value and the information needed for same-phase conflicts. -/
inductive Out (x : Batch) (t : S.Thread) (y : Nat) : Nat → Cell → Op Empty .thread → Prop
  | plain {p : Nat} {d : Cell} {v : Nat} (h : Put x t.2.1.val y p d v)
      (owns : p = 5 → d = .word (4*t.2.2.val)) : Out x t y p d (.write .weak v)
  | minimum {z : Nat} {old : Val} (cross : ∃ c, crossing x t.2.1.val = some c) :
      Out x t y 8 (.word 2048) (.rmw (.strong (.relaxed,.relaxed) .gpu)
        (.atom (.alu (.min 32 true)) [z] 4) (some .ret) old)

theorem Out.valid {d op} (h : Out x t y s d op) : d.Valid := by
  cases h with
  | plain h _ => exact h.valid
  | minimum => simp [Cell.Valid]

def Stamped (x : Batch) (t : S.Thread) (y : Nat) (p : Plan) (i : Nat)
    (a : Access Location Empty .thread) :=
  ∃ s d op, Window x t p s i ∧ a = ⟨Cell.fp t d,op⟩ ∧ Out x t y s d op

theorem Stamped.earlier (h : Stamped x t y p i a) :
    Stamped x t y (p.add k ok rs) i a := by
  obtain ⟨s,d,op,w,rfl,z⟩ := h
  exact ⟨s,d,op,w.earlier,rfl,z⟩

theorem Stamped.plain {d : Cell} (w : Window x t p s i) (h : Put x t.2.1.val y s d v)
    (ha : a = ⟨d.fp t,.write .weak v⟩)
    (owns : s = 5 → d = .word (4*t.2.2.val) := by intro; contradiction) :
    Stamped x t y p i a :=
  ⟨_,_,_,w,ha,.plain h owns⟩

end Lachesis.SpeculativeTree.Fine
