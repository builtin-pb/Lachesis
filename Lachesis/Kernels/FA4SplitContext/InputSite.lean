import Kernels.FA4SplitContext.SoftFeed
import Kernels.FA4SplitContext.CopyTransfers

/-! # Forward reads in the thread stages of a script

The location of an input word is needed even when it is the last
read of an issued prefix. The shape suffices without assuming a
particular returned value. Unit payloads are handled separately. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}

inductive Source (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :
    Access Location Empty .thread → Prop
  | argument {index offset width value} (fit : index<26) :
      Source c p t ⟨field t index offset width,.read .weak .ret value⟩
  | header {buf idx value} (kind : buf ∈ [Buffer.cuQ,.cuK,.counts])
      (fit : 4*idx+4≤c.bytes buf) :
      Source c p t ⟨words c p.ℓ buf idx,.read .weak .ret value⟩
  | sharedWord {off width value} :
      Source c p t ⟨shared t.2.1.val off width,.read .weak .ret value⟩
  | mapEdit {y value} :
      Source c p t ⟨workspace c p.ℓ t.2.1.val 0 128,
        .rmw .weak (.atom .exch [y] 128) none value⟩
  | control {bytes op} (obj : (op : Op Empty .thread).obj)
      (local_ : ∀ q ∈ (bytes : List Location), ∀ a d, q.2≠Loc.heap a d) : Source c p t ⟨bytes,op⟩

def Loads (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) (x : Entry Location) :=
  ∀ ⦃m r⦄, x.shape m r → ∀ a, Ev.acc a ∈ r.own.flatten → a.op.reads → Source c p t a

def Range (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) (xs : List (Entry Location)) :=
  ∀ x ∈ xs, Loads c p t x

theorem append : Range c p t (xs++ys) ↔ Range c p t xs ∧ Range c p t ys :=
  List.forall_mem_append

theorem cons : Range c p t (x::xs) ↔ Loads c p t x ∧ Range c p t xs :=
  List.forall_mem_cons

theorem nil : Range c p t [] := by simp [Range]

theorem argument {k w} (fit : j<26) :
    Loads c p t (read pc (field t j o k) w) := by
  rintro _ _ ⟨v,rfl⟩ a h _
  simp at h
  subst a
  exact .argument fit

theorem par {w} (H : History c S p f a) (ht : t.1.val=1) (fit : j<26) :
    Loads c p t (read pc (params t j) w) := by
  have eq : params t j = field t j 0 4 := by
    unfold params field
    rw [second H ht,kernel H]
  rw [eq]
  exact argument fit

theorem pair {w z k} (fit : j<26) :
    Loads c p t (twins pc (field t j i k) (field t j o k) w z) := by
  rintro _ _ ⟨_,_,rfl⟩ a h _
  simp at h
  rcases h with rfl|rfl <;> exact .argument fit

theorem header {w y} (kind : y ∈ [Buffer.cuQ,.cuK,.counts]) (fit : 4*b+4≤c.bytes y) :
    Loads c p t (read pc (words c p.ℓ y b) w) := by
  rintro _ _ ⟨_,rfl⟩ a h _
  simp at h
  subst a
  exact .header kind fit

theorem smem {w} : Loads c p t (read pc (shared t.2.1.val o n) w) := by
  rintro _ _ ⟨_,rfl⟩ a h _
  simp at h
  subst a
  exact .sharedWord

end Lachesis.FA4SplitContext.Tile.Input
