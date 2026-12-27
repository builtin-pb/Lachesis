import Kernels.GatedDelta.Rules
import Kernels.GatedDelta.HostMaps

/-! # What a sequence of field replacements publishes

All four descriptors use the same ten operations. The bounds on the
height concern this publication alone. The encoding need not be unique.
-/

namespace Lachesis.GatedDelta
open Front Flow

def changes (e : Env Nat Loc) (ls : List Loc) (fs : List (MapField × Nat)) (q : Tree) : Tree :=
  fs.foldr (fun fv rest => .ask (Walk.edit e ls fv.1 fv.2) fun _ _ => rest) q

/-- Consecutive exchanges each read the previous word. -/
inductive Exchanges (e : Env Nat Loc) (ls : List Loc) :
    List (MapField × Nat) → Nat → Nat → Prop
  | nil {b : Nat} : Exchanges e ls [] b b
  | cons {f : MapField} {v m b y : Nat} {t : Told} {p : Pick} {r : Rec} {fs : List (MapField × Nat)}
      (read : t.own 0 = .num b)
      (did : (Walk.edit e ls f v).effect m t p r)
      (rest : Exchanges e ls fs (p.num 0) y) : Exchanges e ls ((f,v)::fs) b y

variable {k : KLaunch} {d : KDecoded} {u : Thread k} {j : Fin 4}
    {old n b y : Nat} {ls : List Loc}

theorem Exchanges.finalMap (h : Setup k d)
    (hn : 0 < n) (ht : n ≤ T k) (ho : 0 < old) (hu : old ≤ T k)
    (initial : k.mapOf b = some (view k j old))
    (chain : Exchanges (env k d u) ls (fields k j n) b y) :
    k.mapOf y = some (view k j n) := by
  suffices aux : ∀ fs : List (MapField × Nat), fs ⊆ fields k j n →
      ∀ {x y r}, Exchanges (env k d u) ls fs x y → 0 < r → r ≤ T k →
      k.mapOf x = some (view k j r) →
      k.mapOf y = some (view k j (if (.dim 1,n) ∈ fs then n else r)) by
    have hf : (MapField.dim 1,n) ∈ fields k j n := by simp [fields]
    simpa only [if_pos hf] using aux _ (List.Subset.refl _) chain ho hu initial
  intro fs sub x y r seq
  induction seq generalizing r with
  | nil =>
    intro _ _ init
    simpa using init
  | @cons f v m b y t p out fs read did rest ih =>
    intro hr hb init
    have mem := sub (List.mem_cons_self ..)
    have size : n < 2 ^ 32 := by have := h.total_le; omega
    have post := did.2.2 b (view k j r) _ read init (view_set mem size)
    have hr' : 0 < (if f = .dim 1 then n else r) := by split <;> assumption
    have hb' : (if f = .dim 1 then n else r) ≤ T k := by split <;> assumption
    have enc := post (h.view_reads u j hr' hb')
    have fin := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm)) hr' hb' enc
    by_cases eq : f = .dim 1
    · subst f
      have : v = n := by simpa [fields] using mem
      subst v
      simpa using fin
    · have ne : (MapField.dim 1, n) ≠ (f,v) := fun he => eq (congrArg Prod.fst he.symm)
      simpa only [List.mem_cons, ne, false_or, if_neg eq] using fin

/-- The output's height is clamped before setting dimension one. -/
def clipped (k : KLaunch) (endRow : Nat) :=
  AluOp.apply (.min 32 true) [AluOp.apply (.max 32 true) [endRow,1], T k]

theorem Setup.clip (h : Setup k d) (endRow : Nat) :
    0 < clipped k endRow ∧ clipped k endRow ≤ T k ∧
    (0 < endRow → endRow ≤ T k → clipped k endRow = endRow) :=
  h.clamp rfl rfl

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Exchanges.finalMap
