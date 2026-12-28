import Kernels.FA4SplitContext.CopyClassWriter

/-! # Which reads can occur in an issued TMA unit
A Q or K copy has one source. A V copy also reads the tensor map
at the selected CTA's own address. The completion and the optional
padding both write, so neither can supply a read-only access. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Async
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Strip (indirectRec sources)

inductive Source (c : FA4SplitContext.Call) (p : Launched) (cta : Nat) {E : Type} :
    Access Location E .unit → Prop where
  | data {x n col row h off v} (box : Strip.Region c x n col row h off) :
      Source c p cta ⟨sources c p.ℓ x n col row h,.read .weak (.feed .src) v⟩
  | descriptor {v} :
      Source c p cta ⟨workspace c p.ℓ cta 0 128,
        .read .weak (.feed (.map (c.base .maps+128*cta))) v⟩


variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {z e : H.E}
  {i n col row h off amt : Nat} {x : Buffer} {v y w : Val}
  {b : Access Location H.E .unit} {dst sig tail : List Location}
private theorem padding {m : Nat} {us : List (Access Location Nat .unit)}
    (ix : Nat → H.E) (act : ∀ j d, (us ++ if tail.isEmpty then [] else ([⟨tail,.write .weak 0⟩] : List (Access Location Nat .unit)))[j]? =
      some d → H.X.ev (ix j) = .unit z ⟨d.fp,d.op.mapR ix⟩)
    (lt : m < (us ++ if tail.isEmpty then [] else ([⟨tail,.write .weak 0⟩] : List (Access Location Nat .unit))).length)
    (len : m = us.length) : H.X.Writes (ix m) := by
  have notEmpty : tail.isEmpty = false := by
    cases h : tail.isEmpty
    · rfl
    simp [h,len] at lt
  rw [Writes,acc?,act m ⟨tail,.write .weak 0⟩ (by simp [len,notEmpty])]
  rfl

theorem direct (U : H.Units) (box : Strip.Region c x n col row h off)
    (hr : (H.runs t)[i]? = some (tileRec (sources c p.ℓ x n col row h) dst sig tail amt y w))
    (mark : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb)) (ev : H.X.ev e=.unit z b)
    (no : ¬H.X.Writes e) : Source c p t.2.1.val b := by
  obtain ⟨ix,act,all⟩ := U hr mark
  obtain ⟨m,lt,rfl⟩ := all _ _ ev
  have small : m<4 := by split at lt <;> simp at lt <;> omega
  interval_cases m
  · cases ev.symm.trans (act 0 ⟨_,.read .weak (.feed .src) y⟩ rfl)
    exact .data box
  · exact (no (by rw [Writes,acc?,act 1 ⟨dst,.copy 0⟩ rfl];rfl)).elim
  · exact (no (by rw [Writes,acc?,act 2 (.signal sig (.mb 0 (-amt)) w) rfl];rfl)).elim
  exact (no (padding ix act lt rfl)).elim

theorem indirect (U : H.Units) (box : Strip.Region c x n col row h off)
    (hr : (H.runs t)[i]? = some (indirectRec (c.base .maps+128*t.2.1.val)
      (workspace c p.ℓ t.2.1.val 0 128) (sources c p.ℓ x n col row h) dst sig tail amt v y w))
    (mark : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb)) (ev : H.X.ev e=.unit z b)
    (no : ¬H.X.Writes e) : Source c p t.2.1.val b := by
  obtain ⟨ix,act,all⟩ := U hr mark
  obtain ⟨m,lt,rfl⟩ := all _ _ ev
  have small : m<5 := by split at lt <;> simp at lt <;> omega
  interval_cases m
  · cases ev.symm.trans (act 0 ⟨_,.read .weak (.feed (.map _)) v⟩ rfl)
    exact .descriptor
  · cases ev.symm.trans (act 1 ⟨_,.read .weak (.feed .src) y⟩ rfl)
    exact .data box
  · exact (no (by rw [Writes,acc?,act 2 ⟨dst,.copy 1⟩ rfl];rfl)).elim
  · exact (no (by rw [Writes,acc?,act 3 (.signal sig (.mb 0 (-amt)) w) rfl];rfl)).elim
  exact (no (padding ix act lt rfl)).elim

end Lachesis.FA4SplitContext.Tile.Input.Async
#print axioms Lachesis.FA4SplitContext.Tile.Input.Async.indirect
