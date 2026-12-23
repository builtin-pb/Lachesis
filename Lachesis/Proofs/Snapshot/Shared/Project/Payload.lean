import Proofs.Snapshot.Shared.Project.Delivery
import Proofs.Snapshot.Shared.Project.Flight

/-! # Which data writes belong to a retained completion -/
namespace Lachesis.Project
open Flow

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {w z f : E} {r : StepOut L} {l : L}
  {e : Env Nat L} {s : State} {x n : Nat} {cs : List (Src Nat)} {map : Tmap}
  {rm u : List (Access L Nat .unit)} {lm : List L} {loc : Nat → L}

/-- The payload is a copy, possibly followed by zero fill. A
descriptor fetch, if present, precedes both. -/
def Payload (name : E → Name Th L) (signal w : E) : Prop :=
  ∃ t i k m, name signal = .unit t i k (m+2) ∧
    (name w = .unit t i k (m+1) ∨ name w = .unit t i k (m+3))

omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
theorem Payload.atUnit {m : Nat} (a : Payload name z w) (pos : name z = .unit t i k (m+2)) :
    name w = .unit t i k (m+1) ∨ name w = .unit t i k (m+3) := by
  obtain ⟨t',i',k',m',other,inBody⟩ := a
  obtain ⟨rfl,rfl,rfl,eq⟩ := Name.unit.inj (pos.symm.trans other)
  cases Nat.add_right_cancel eq
  exact inBody

omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
theorem Payload.of_write (d : Delivery e s cs x n map [] u lm loc)
    (pay : name z = .unit t i k 2) (pos : name w = .unit t i k j)
    {a : Access L Nat .unit} (ha : u[j]? = some a) (wr : a.op.writes = true)
    (body : j ≠ 2) : Payload name z w := by
  obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := d
  have lt := (List.getElem?_eq_some_iff.mp ha).1
  have bound : j < 4 := by
    simp only [List.length_append,List.length_cons,List.length_nil] at lt
    split at lt <;> simp at lt <;> omega
  refine ⟨t,i,k,0,pay,?_⟩
  interval_cases j
  · cases Option.some.inj ha; cases wr
  · exact .inl pos
  · contradiction
  exact .inr pos

theorem Index.unitPayload (idx : Index P rs G name)
    (row : (rs t)[i]? = some r) (unit : r.unit[k]? = some u)
    (flight : Flight G name t i k .bulkMb u)
    (pos : name z = .unit t i k (rm.length+2))
    (d : Delivery e s cs x n map rm u lm loc)
    (part : Payload name z w) :
    ∃ f fp, name f = .own t i 0 k ∧ G.ev f = .own t (t,i) 0 (.issue .bulkMb) ∧
      ((∃ y, G.ev w = .unit f ⟨fp,.copy y⟩) ∨ G.ev w = .unit f ⟨fp,.write .weak 0⟩) ∧
      (∀ l ∈ fp, ∃ j < n, loc j = l) := by
  obtain ⟨f,ix,mark,issue,events⟩ := flight
  obtain ⟨_,ls,ld,lf,v,b,_,rfl,perm,_⟩ := d
  have inside (l : L) (mem : l ∈ ld ++ lf) : ∃ j < n, loc j = l := by
    obtain ⟨j,lt,eq⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    exact ⟨j,List.mem_range.mp lt,eq⟩
  rcases part.atUnit pos with cp|zero
  · obtain ⟨atW,ev⟩ := events (rm.length+1) ⟨ld,.copy rm.length⟩
      (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; rfl)
    rw [idx.inj (atW.trans cp.symm)] at ev
    exact ⟨f,ld,mark,issue,.inl ⟨ix rm.length,ev⟩,fun _ h => inside _ (List.mem_append_left _ h)⟩
  obtain ⟨rest,a,atK,atJ,_⟩ := idx.unitAt zero row
  cases Option.some.inj (atK.symm.trans unit)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at atJ
  split at atJ
  · contradiction
  rename_i nonempty
  cases Option.some.inj atJ
  obtain ⟨atW,ev⟩ := events (rm.length+3) ⟨lf,.write .weak 0⟩
    (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,ite_eq_right nonempty]; exact atJ)
  rw [idx.inj (atW.trans zero.symm)] at ev
  exact ⟨f,lf,mark,issue,.inr ev,fun _ h => inside _ (List.mem_append_right _ h)⟩

end Lachesis.Project
