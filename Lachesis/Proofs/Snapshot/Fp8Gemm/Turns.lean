import Proofs.Kit.Matrix.Handoff
import Mathlib.Order.WithBot

/-! # Turns at a location

Number the accesses of a cell by turns, so that a write and an access of another turn are ordered as their turns are,
however far apart. Then only one turn's own accesses remain to compare. Turn `⊤` is the last, when the memory is given
back. Two turns are ordered at a gate, an event that the first reaches and the second starts from. -/
namespace Lachesis.Exec
variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {x y : E}

/-- The turns of one Tensor Memory cell. -/
structure Turns (G : Exec I E) (l : I.Loc) (Acc : WithTop Nat → E → Prop) : Prop where
  cell : G.space l = .tmem
  inside : ∀ {n e}, Acc n e → G.In e l ∧ ¬G.IsInit e ∧ ¬G.IsNc e ∧ ∀ a ok, G.operand? e ≠ some (.map a ok)
  cover : ∀ {e}, G.In e l → G.IsMemOp e → ¬G.IsInit e → ∃ n, Acc n e
  order : ∀ {n m x y}, n < m → Acc n x → Acc m y → G.Writes x ∨ G.Writes y → G.BaseCause x y
  /-- A write and another access of one turn. -/
  peer : ∀ {n x y}, Acc n x → Acc n y → x ≠ y → G.Writes x → G.SameUnit x y ∨ G.AtomicWith x y ∨ G.BaseCause x y ∨ G.BaseCause y x
  /-- A turn that reads has first filled the cell. -/
  fill : ∀ {n e}, Acc n e → G.Reads e → G.obj e = false → 0 < n ∧ n ≠ ⊤ ∧
    ∃ m w, 0 < m ∧ Acc m w ∧ G.Writes w ∧ G.wv w ≠ .leftover ∧ w ≠ e ∧ G.BaseCause w e
  hollow : ∀ {n e}, Acc n e → G.Writes e → G.wv e = .leftover → n = 0 ∨ n = ⊤

namespace Turns
variable {l : I.Loc} {Acc : WithTop Nat → E → Prop} {n m : WithTop Nat} (T : G.Turns l Acc) (ad : G.Admitted)
include T

theorem before (lt : n < m) (a : Acc n x) (b : Acc m y) (wr : G.Writes x ∨ G.Writes y) (ne : x ≠ y) : G.Cause x y := by
  obtain ⟨inX,_,_,px⟩ := T.inside a
  obtain ⟨inY,_,_,py⟩ := T.inside b
  exact (T.order lt a b wr).on_cell inX inY T.cell ne px py

theorem race : ¬G.RaceAt l := by
  rintro ⟨x,y,wr,mem,ix,iy,inX,inY,unit,atom,xy,yx,_⟩
  have ne : x ≠ y := ne_of_conflict ix unit atom
  obtain ⟨n,a⟩ := T.cover inX (.inr wr) ix
  obtain ⟨m,b⟩ := T.cover inY mem iy
  rcases lt_trichotomy n m with lt|rfl|gt
  · exact xy (T.before lt a b (.inl wr) ne)
  · obtain ⟨_,_,_,px⟩ := T.inside a
    obtain ⟨_,_,_,py⟩ := T.inside b
    rcases T.peer a b ne wr with h|h|h|h
    · exact unit h
    · exact atom h
    · exact xy (h.on_cell inX inY T.cell ne px py)
    exact yx (h.on_cell inY inX T.cell ne.symm py px)
  exact yx (T.before gt b a (.inr wr) ne.symm)

include ad in
theorem fed {w r : E} (rf : G.rf w l r) (data : G.obj r = false) : G.wv w ≠ .leftover := by
  intro left
  obtain ⟨wr,rd,inW,inR⟩ := ad.wf.rf_wf _ _ _ rf
  obtain ⟨n,a⟩ := T.cover inR (.inl rd) (Reads.not_init rd)
  obtain ⟨_,ir,nc,pr⟩ := T.inside a
  obtain ⟨_,top,m,z,pos,b,wz,real,ne,go⟩ := T.fill a rd data
  obtain ⟨inZ,iz,_,pz⟩ := T.inside b
  have cause := go.on_cell inZ inR T.cell ne pz pr
  by_cases init : G.IsInit w
  · exact ad.no_read_init rf nc init wz inZ iz ne cause
  obtain ⟨k,c⟩ := T.cover inW (.inr wr) init
  rcases T.hollow c wr left with rfl|rfl
  · have wz' : w ≠ z := by
      rintro rfl
      exact real left
    exact ad.no_read_overwritten rf nc wz inZ wz'.symm ne cause
      (ad.co_of_cause wr wz ⟨l,inW,inZ⟩ wz' (T.before pos c b (.inl wr) wz'))
  have ne' : r ≠ w := by
    rintro rfl
    exact ad.rf_self rf ir
  exact ad.not_cause_rf rf nc (T.before (lt_top_iff_ne_top.mpr top) a c (.inr wr) ne')

end Turns
end Lachesis.Exec
