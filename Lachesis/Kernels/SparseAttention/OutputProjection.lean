import Kernels.SparseAttention.Soft

/-! # The list of output footprints in a softmax lane

A record of either global store contributes one footprint. Structural
induction removes silent steps, arithmetic and meetings without
requiring any assumptions on the floating-point choices. A partial
trace emits a prefix and a completed one emits the entire list. -/

namespace Lachesis.SparseAttention.Output
open Front Lachesis.SparseAttention.Tree Box

def footprint (r : Rec) : Option (List Loc) :=
  match r.own with
  | (.issue .bulkGroup :: _) :: _ => (r.unit[0]?.bind (·[1]?)).map (·.fp)
  | (.acc a :: _) :: _ =>
    match a.op with
    | .write .weak _ =>
      match a.fp with
      | .heap .. :: _ => some a.fp
      | _ => none
    | _ => none
  | _ => none

def Projects (q : Tree) (ls : List (List Loc)) : Prop :=
  ∀ (m n : Nat) (xs : List Tree.Item) last, Trace m q xs n last →
    ∃ rest, xs.filterMap (fun x => footprint x.recd) ++ rest = ls ∧ (last = .done → rest = [])

namespace Projects
variable {q : Tree} {ls : List (List Loc)} {a : Action} {next : Told → Pick → Tree}
  {e : Env Nat Loc} {m n : Nat} {rs : List Rec} {ts : List (Option Tree.Item)}

theorem prefix_list {last : Tree} (h : Projects q ls) (p : (plan e).Path m q rs ts n last) :
    ∃ rest, rs.filterMap footprint ++ rest = ls ∧ (last = .done → rest = []) := by
  suffices rs.filterMap footprint = (ts.filterMap id).filterMap (fun x => footprint x.recd) by
    rw [this]
    exact h _ _ _ _ (trace p)
  clear h
  induction p with
  | nil => rfl
  | skip bad _ _ => exact bad.elim
  | @does m q r tag u v rs ts n q' node _ ih =>
    cases tag with
    | none =>
      obtain ⟨rfl,_,_⟩ := node
      exact ih
    | some x =>
      obtain ⟨_,_,_,⟨_,_,rfl,_⟩,_⟩ := node
      simp only [List.filterMap_cons,id_eq,ih]

theorem path (h : Projects q ls) (p : (plan e).Path m q rs ts n .done) :
    rs.filterMap footprint = ls := by
  obtain ⟨_,eq,full⟩ := h.prefix_list p
  rwa [full rfl,List.append_nil] at eq

theorem done : Projects .done [] := by
  intro m n xs last tr
  cases tr
  exact ⟨[],rfl,fun _ => rfl⟩

theorem quiet (he : ∀ m u v r, a.effect m u v r → footprint r = none)
    (rest : ∀ u v, Projects (next u v) ls) : Projects (.ask a next) ls := by
  intro m n xs last tr
  cases tr with
  | nil => exact ⟨_,rfl,nofun⟩
  | cons _ effect _ tail =>
    rw [List.filterMap_cons,he _ _ _ _ effect]
    exact rest _ _ _ _ _ _ tail

theorem write {fp : List Loc} (he : ∀ m u v r, a.effect m u v r → footprint r = some fp)
    (rest : ∀ u v, Projects (next u v) ls) : Projects (.ask a next) (fp::ls) := by
  intro m n xs last tr
  cases tr with
  | nil => exact ⟨_,rfl,nofun⟩
  | cons _ effect _ tail =>
    obtain ⟨rs,eq,h⟩ := rest _ _ _ _ _ _ tail
    refine ⟨rs,?_,h⟩
    rw [List.filterMap_cons,he _ _ _ _ effect,List.cons_append,eq]

variable {k : KLaunch} {t : Thread k}

theorem meet {pc arg : Nat} {ord : Bool} {ok : Offers → Bool}
    {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (rest : ∀ u v, Projects (next u v) ls) :
    Projects (.ask (meeting t pc arg ord ok tail present check) next) ls := by
  refine quiet ?_ rest
  intro m u v r he
  change r = meetRecord t m pc arg ord (ok u.ins) (tail u v) (present u v) u at he
  rw [he,meetRecord]
  split
  · cases present u v <;> rfl
  · rfl

theorem remembered {P : (Nat → Nat) → Prop} {cont : (Nat → Nat) → Tree}
    (rest : ∀ f, Projects (cont f) ls) : Projects (remember P cont) ls :=
  by
    refine quiet ?_ (fun _ v => rest v.num)
    rintro _ _ _ _ ⟨rfl,_⟩
    rfl

theorem fold {f : Nat → Tree → Tree} (xs : List Nat)
    (step : ∀ i q, Projects q ls → Projects (f i q) ls) (rest : Projects q ls) :
    Projects (xs.foldr f q) ls := by
  induction xs with
  | nil => exact rest
  | cons i xs ih => exact step i _ ih

end Projects
end Lachesis.SparseAttention.Output
