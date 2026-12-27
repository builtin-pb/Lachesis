import Kernels.GatedDelta.MeetHistory
import Kernels.GatedDelta.MeetMatrix
import Proofs.Kit.Rename

/-! # Supplier lanes of shared matrices

A row of eight 16-bit elements occupies 16 aligned bytes. For one,
two or four matrices the low 8, 16 or 32 lanes supply these rows.
Transposition exchanges row and column indices, both below eight.
-/

namespace Lachesis.GatedDelta
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i m pc a n : Nat}
    {u : Told} {v : Pick} {r : Rec} {tr : Bool} {P : Fin 32 → Offer → Prop}

/-- The launch need only justify rows that actually supply data. -/
def RowOffers (n : Nat) (P : Fin 32 → Offer → Prop) : Prop :=
  ∀ q o, P q o → q.val < 8*n → ∃ x, o.arg = adr x ∧ x % 16 = 0 ∧ x+16 ≤ smBytes

theorem RowOffers.ok (rows : RowOffers n P) (h : Setup k d) {ins : Offers}
    (heard : ∀ q o, ins q = some o → P q o) : (env k d t).matrixOk n ins := by
  apply List.all_eq_true.mpr
  intro q _
  by_cases hi : 8*n ≤ q.val
  · simp [hi]
  simp only [hi,decide_false,Bool.false_or]
  cases hq : ins q with
  | none => rfl
  | some o =>
    obtain ⟨x,e,al,room⟩ := rows q _ (heard q o hq) (by omega)
    change ((env k d t).bytes (.sp .shared) 16 16 o.arg).isSome = true
    rw [e,h.bytesOwn t (.inl rfl) room (by decide) al (by decide)]
    rfl

theorem RowOffers.present (rows : RowOffers n P) (h : Setup k d) {ins : Offers}
    (hn : n ≤ 4) (heard : ∀ q, ∃ o, ins q = some o ∧ P q o) :
    ((env k d t).matrixCells 2 tr n ins).isSome := by
  rw [Env.matrixCells,Rename.flatMapM_eq,Option.isSome_map]
  apply mapM_isSome
  intro b hb
  apply mapM_isSome
  intro j hj
  rw [List.mem_range] at hb hj
  let lane := (env k d t).lane
  have hcoord : (matrixCoord lane 2 tr b j).1 < 8*n ∧
      (matrixCoord lane 2 tr b j).2 < 16 ∧ (matrixCoord lane 2 tr b j).2 % 2 = 0 := by
    have hl := lane.isLt
    cases tr <;> simp only [matrixCoord,Bool.false_eq_true,↓reduceIte] <;> omega
  generalize eq : matrixCoord (env k d t).lane 2 tr b j = pair
  change matrixCoord lane 2 tr b j = pair at eq
  rw [eq] at hcoord
  obtain ⟨q,off⟩ := pair
  obtain ⟨hq,ho,even⟩ : q < 8*n ∧ off < 16 ∧ off % 2 = 0 := hcoord
  have h32 : q < 32 := by omega
  obtain ⟨o,e,hoffer⟩ := heard ⟨q,h32⟩
  obtain ⟨x,addr,al,room⟩ := rows _ _ hoffer hq
  have loc := h.bytesOwn t (n := 2) (al := 2) (o := x+off) (.inl rfl)
    (by omega) (by decide) (by omega) (by decide)
  simp only [dite_eq_left h32,e,Option.bind_some,addr,adr_add,loc,Option.isSome_some]

namespace History

theorem matrix_good (H : History k d)
    {access : Told → List (List Loc) → List (Ev Loc)} {check : Told → Pick → Prop}
    (at_ : (H.runs t)[i]? = some r)
    (act : (Tree.matrix (env k d t) t pc a tr n access check).effect m u v r)
    (reach : H.Reaches t i m) (off : H.OffersAt t m P)
    (site : ∀ q o, P q o → o.site = pc) (hn : n ≤ 4) (rows : RowOffers n P)
    (ready : (∀ q, ∃ o, u.ins q = some o ∧ P q o) → check u v)
    (safe : ∀ ls, (⟨[access u ls],[]⟩ : Rec).fails = false) :
    r.fails = false ∧ check u v ∧ ∀ q, ∃ o, u.ins q = some o ∧ P q o := by
  unfold Tree.matrix at act
  refine (H.meeting_good at_ act reach off site (rows.ok H.setup) (fun all_ =>
    ⟨rows.present H.setup hn all_,ready all_⟩) ?_).2
  cases (env k d t).matrixCells 2 tr n u.ins with
  | none => rfl
  | some ls => exact safe ls

end History
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.History.matrix_good
