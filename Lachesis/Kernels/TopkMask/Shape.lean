import Kernels.TopkMask.LaneAccess
import Kernels.TopkMask.LaneWord
import Kernels.TopkMask.Decision
import Kernels.TopkMask.FirstTape

/-! # The places and operations in the script

The only objects are the two kinds of rendezvous. The remaining
accesses are ordinary loads and stores, the adds on shared and
global words, and the two stages of a poll. The type of a place
includes the issuing block in the shared case. -/

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {t : S.Thread}
  {ls : List (Option Nat × Loc)} {z : Record} {xs ys : Actions}
  {i j pc : Nat} {a : Access (Option Nat × Loc) Empty .thread}

inductive Window (t : S.Thread) : List (Option Nat × Loc) → Prop where
  | heap (a o : Nat) : Window t ((List.range 4).map fun b => (some t.1.val,.heap a (o+b)))
  | shared (o : Nat) : Window t (Lane.sharedWord t o)
  | flag : Window t (Reset.flag t)
  | param {p : Var} {j : Nat} (arg : text.program.params[j]? = some p) :
      Window t ((List.range p.size).map fun b => (some t.1.val,.byte p.name none b))

inductive Scalar : Op Empty .thread → Prop where
  | load (v : Val) : Scalar (.read .weak .ret v)
  | store (s : Strength Wr) (n : Nat) : Scalar (.write s n)
  | add (n : Nat) (r : Option (Use .thread)) (v : Val) :
      Scalar (.rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) r v)
  | test (n : Nat) (v : Val) :
      Scalar (.read (.strong .acquire .gpu) (.test (.cmp .lt 32 true n true)) v)
  | wait (n : Nat) (v : Val) :
      Scalar (.read (.strong .acquire .gpu) (.wait (.cmp .lt 32 true n true)) v)

def Shape (t : S.Thread) (z : Record) : Prop :=
  ∀ ⦃k j : Nat⦄ ⦃a : Access (Option Nat × Loc) Empty .thread⦄,
    (z.own[k]?).bind (·[j]?) = some (.acc a) →
    (Window t a.fp ∧ Scalar a.op ∧
      match a.op with
      | .read _ (.test _) _ => a.fp = stateWord t 3080
      | _ => True) ∨ ∃ m pc, Lane.Meeting t m pc z

def Shaped (t : S.Thread) (xs : Actions) : Prop :=
  ∀ ⦃pc z⦄, (pc,z) ∈ xs → Shape t z

namespace Shape

theorem meet {m : Nat} (h : Lane.Meeting t m pc z) : Shape t z :=
  by intro _ _ _ _; exact .inr ⟨_,_,h⟩

theorem load {v : Val} (w : Window t ls) :
    Shape t ⟨[[.acc ⟨ls,.read .weak .ret v⟩]],[]⟩ := by
  intro k j a h
  have he := Lane.mem_flat h
  simp at he
  subst a
  exact .inl ⟨w,.load _,trivial⟩

theorem writes {s : Strength Wr} {ns : List Nat} {fps} (h : ∀ fp ∈ fps, Window t fp) :
    Shape t (Action.writes s fps ns) := by
  intro k j a ha
  have mem := Lane.mem_flat ha
  simp only [Action.writes,List.flatten_cons,List.flatten_nil,List.append_nil] at mem
  obtain ⟨⟨fp,n⟩,hin,eq⟩ := List.mem_map.mp mem
  cases eq
  exact .inl ⟨h fp (List.of_mem_zip hin).1,.store _ _,trivial⟩

theorem write {s : Strength Wr} {ns : List Nat} (h : Window t ls) :
    Shape t (Action.writes s [ls] ns) := by
  apply writes
  intro fp hf
  rwa [List.mem_singleton.mp hf]

theorem add {v : Val} {ret : Bool} {n : Nat} (h : Window t ls) :
    Shape t (Action.add ls n v ret) := by
  intro k j a ha
  have mem := Lane.mem_flat ha
  simp [Action.add] at mem
  subst a
  exact .inl ⟨h,.add _ _ _,trivial⟩

theorem waiting {x y : Val} {n : Nat} (h : Window t ls) (p : ls = stateWord t 3080) :
    Shape t (Action.waiting ls n x y) := by
  intro k j a ha
  have mem := Lane.mem_flat ha
  simp [Action.waiting] at mem
  rcases mem with rfl|rfl
  · exact .inl ⟨h,.test _ _,p⟩
  · exact .inl ⟨h,.wait _ _,trivial⟩

theorem fence {f : Fence} : Shape t ⟨[[.fence f]],[]⟩ := by
  intro k j a ha
  have mem := Lane.mem_flat ha
  simp at mem

end Shape

namespace Shaped
theorem nil : Shaped t [] := by intro _ _ h; cases h
theorem append (h : Shaped t xs) (g : Shaped t ys) : Shaped t (xs ++ ys) := by
  intro pc r hr
  exact (List.mem_append.mp hr).elim (fun hm => h hm) (fun hm => g hm)
theorem bar {m : Nat} {v : Told} (line : Lane.IsBar pc) : Shaped t (Bar.item t pc m v) :=
  by intro _ _ hm; exact Shape.meet (Lane.Meeting.of_item line hm)
end Shaped

theorem Shape.cons (h : Shape t z) (g : Shaped t xs) : Shaped t ((pc,z)::xs) := by
  intro a r hr
  rcases List.mem_cons.mp hr with eq|hm
  · rw [(Prod.mk.inj eq).2]
    exact h
  · exact g hm

theorem Shape.one (h : Shape t z) : Shaped t [(pc,z)] := h.cons Shaped.nil

end Lachesis.TopkMask
