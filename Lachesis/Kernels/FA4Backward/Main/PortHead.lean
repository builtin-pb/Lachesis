import Kernels.FA4Backward.Main.Port
import Kernels.FA4Backward.Main.Seeded
import Kernels.FA4Backward.Main.LoadReadBook

/-! # Only initializations reach the header in the common prefix -/

namespace Lachesis.Backward.Main.Port
open Front Setup Script

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record}
  {m j : Nat} {a : Act}

inductive Head (t : S.Thread) : Act → Prop where
  | start : Head t (fixed Entry.start)
  | elect {pc} : Head t (Main.elect t pc)
  | broadcast {pc x} : Head t (.broadcast pc x)
  | fence {f} : Head t (fixed ⟨[[.fence f]],[]⟩)
  | send {pc k o} : Head t (together t pc false (Main.send t k o))
  | recv {pc k} : Head t (together t pc false (Main.recv t k))
  | first : Head t (firstAction t)

theorem Head.clean (act : Active D t) (hd : Head t a) (hs : shape t a m r) :
    Good (fun _ => False) 1024 r := by
  cases hd with
  | start | fence =>
    obtain ⟨rfl,_⟩ := hs
    simp [Good,Entry.start,Ev.fp,own,check]
  | elect =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact synced (by simp [Ev.fp,own,check])
  | broadcast =>
    obtain ⟨_,rfl⟩ := hs
    exact shuffled
  | send | recv =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    apply synced
    simp [Main.send,Main.recv,Ev.fp,Cluster.round_word act,Cluster.word,own,tag,check,clear]
  | first =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact synced (by simp [regJoin,Ev.fp,own,tag,check,clear])

def earlyOK (t : S.Thread) (l : List Act) :=
  ∀ a ∈ l, Head t a ∨ ∃ p b, a = fixed (seed t p b)

theorem join {f g : List Act} (hl : earlyOK t f) (hr : earlyOK t g) : earlyOK t (f++g) :=
  fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a)

theorem addOne {f : List Act} (h : Head t a ∨ ∃ p b, a = fixed (seed t p b))
    (tail : earlyOK t f) : earlyOK t (a::f) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact h
  exact tail b hb

theorem optional {f : List Act} {q : Prop} [Decidable q] (h : earlyOK t f) : earlyOK t (gate q f) := by
  unfold gate
  split
  · exact h
  simp [earlyOK]

theorem chosen {pc : Nat} {f : List Act} (h : earlyOK t f) : earlyOK t (picked D t pc f) :=
  addOne (.inl .elect) (optional h)

theorem early (D : Setup S) (t : S.Thread) : earlyOK t (Init.init D t) := by
  have nil : earlyOK t [] := by simp [earlyOK]
  unfold Init.init Init.seeds
  repeat' first
    | refine join ?_ ?_
    | refine optional ?_
    | refine chosen ?_
    | refine addOne ?_ ?_
    | exact nil
    | exact Or.inl Head.fence
    | exact Or.inl Head.send
    | exact Or.inl Head.recv
    | exact Or.inr ⟨_,_,rfl⟩

theorem header (hj : (Load.lead D t)[j]? = some a) :
    Head t a ∨ ∃ i p b, j = (headerActs t ++ loader t).length + i ∧
      (Init.init D t)[i]? = some (fixed (seed t p b)) ∧ a = fixed (seed t p b) := by
  rw [Load.lead,Init.divided,List.append_assoc,List.append_assoc] at hj
  by_cases left : j < (headerActs t ++ loader t).length
  · rw [List.getElem?_append_left left] at hj
    left
    rcases List.mem_append.mp (List.mem_of_getElem? hj) with hdr|first
    · change a ∈ [_,_,_,_] at hdr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
      rcases hdr with rfl|rfl|rfl|rfl
      · exact .start
      all_goals exact .broadcast
    unfold loader at first
    split at first
    · obtain rfl := List.mem_singleton.mp first
      exact .elect
    simp at first
  rw [List.getElem?_append_right (by omega)] at hj
  by_cases mid : j - (headerActs t ++ loader t).length < (Init.init D t).length
  · rw [List.getElem?_append_left mid] at hj
    rcases early D t _ (List.mem_of_getElem? hj) with hd|⟨p,b,rfl⟩
    · exact .inl hd
    exact .inr ⟨_,p,b,(Nat.add_sub_of_le (Nat.le_of_not_lt left)).symm,hj,rfl⟩
  rw [List.getElem?_append_right (by omega)] at hj
  have rest := List.mem_of_getElem? hj
  simp only [Init.meeting,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at rest
  left
  rcases rest with rfl|rfl|rfl|rfl
  · exact .fence
  · exact .send
  · exact .recv
  exact .first

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.header
