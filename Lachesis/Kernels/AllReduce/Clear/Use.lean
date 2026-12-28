import Kernels.AllReduce.Clear.Part
import Kernels.AllReduce.CountApart

/-! # Before the turn words are known

The size and alignment guards may rule out a whole batch or a single
minimum. Every minimum that does execute is in the local buffer.
-/

namespace Lachesis.AllReduce.Clear
open Front

variable {κ i : Nat} {L : Lane} {p : Bool} {rs : Actions} {r : Record}

theorem batch_mem {a b o c j : Nat} {v : Nat → Val} :
    (i,r) ∈ batch κ a b o c j v ↔
      ∃ d < 4, i = j+tick d ∧ r = atomic κ a b (o+4*(d*c)) (v d) := by
  constructor
  · intro h
    simp only [batch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
  · rintro ⟨d,hd,rfl,rfl⟩
    interval_cases d <;> simp [batch,tick]

namespace Lane.Swept

theorem action (h : L.Swept κ p rs) (hm : (i,r) ∈ rs) :
    r = .fail ⟨[],[]⟩ ∨ ∃ b v, r = erase κ L.r b v := by
  unfold Swept at h
  generalize L.first = idx at h
  induction h with
  | done => contradiction
  | step lt v tail ih =>
    rcases List.mem_append.mp hm with mem|rest
    · unfold access at mem
      split at mem
      next =>
        obtain ⟨d,hd,_,rfl⟩ := batch_mem.mp mem
        unfold atomic
        split
        · exact .inr ⟨_,_,rfl⟩
        · exact .inl rfl
      next => contradiction
    · exact ih rest

theorem quiet (h : L.Swept κ p rs) (hm : (i,r) ∈ rs) :
    r.unit = [] ∧ ∀ st ∈ r.own, ∀ x ∈ st, x = .fail ∨ ∃ b v,
      x = .acc ⟨heapBytes κ L.r b 4, .rmw (.strong (.relaxed,.relaxed) .sys)
        (.atom (.alu (.min 32 true)) [2^31] 4) (some .ret) v⟩ := by
  rcases h.action hm with rfl | ⟨b,v,rfl⟩
  · simp [StepOut.fail]
  · exact ⟨rfl,fun _ hs x hx => by
      obtain rfl := List.mem_singleton.mp hs
      exact .inr ⟨b,v,List.mem_singleton.mp hx⟩⟩

theorem apart (h : L.Swept κ p rs) (hr : L.r < 8) (hm : (i,r) ∈ rs) :
    apartWords κ true r := by
  rcases h.action hm with rfl|⟨b,v,rfl⟩
  · exact apartWords.fail
  refine ⟨?_,by simp [erase]⟩
  intro st hs a ha _
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := Ev.acc.inj (List.mem_singleton.mp ha)
  exact offWords.heapBytes (by omega) (by omega)

end Lane.Swept
end Lachesis.AllReduce.Clear
