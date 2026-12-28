import Kernels.FA4SplitContext.MapEditAt
import Kernels.FA4SplitContext.MapAddress

/-! # Reads by the editor see exactly the preceding stores -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

theorem SeedAt.before (hx : t.2.1.val < c.slots) (bands : Bands c p f t b i j)
    (seed : SeedAt P i w) (next : EditAt P j n r) : w≠r ∧ H.X.Cause w r := by
  obtain ⟨s,hs,_,left,_,k,hk,ev⟩ := seed
  obtain ⟨_,_,_,right,hr,_⟩ := next
  have gap := bands.gap
  have lt := (left.order right).mpr (by unfold placeOf; split <;> omega)
  have po := H.po ev hr (.inl lt)
  refine ⟨H.ok.po_ne po,H.ok.po_acc_cause po ev hr (by rw [proxy,ev];rfl)
    (by rw [proxy,hr]; rfl) ?_⟩
  rw [address,ev,address,hr]
  exact slot_alias H hx (show 8*(4*s+k) < 128 by omega) (by decide)

theorem EditAt.before (first : EditAt P j m e) (next : EditAt P j n r)
    (lt : m < n) : e≠r ∧ H.X.Cause e r := by
  obtain ⟨_,_,_,left,ev,_⟩ := first
  obtain ⟨_,_,_,right,hr,_⟩ := next
  have po := H.po ev hr (.inl ((left.order right).mpr (by omega)))
  exact ⟨H.ok.po_ne po,H.ok.po_acc_cause po ev hr (by rw [proxy,ev];rfl)
    (by rw [proxy,hr]; rfl) (by rw [address,ev,address,hr]; rfl)⟩

theorem EditAt.rf_earlier (read : EditAt P j n r) (source : EditAt P j m w)
    (rf : H.X.rf w l r) : m < n := by
  rcases lt_trichotomy m n with h|rfl|h
  · exact h
  · obtain rfl := source.unique read
    exact (H.ok.noThinAir w (.single (.inr (.inr ⟨l,rf⟩)))).elim
  exact (H.ok.cohCause w r (.inl ⟨l,rf⟩) (read.before source h).2).elim

theorem EditAt.slot (hx : t.2.1.val < c.slots) (h : EditAt P j n w) :
    H.X.fp w = Loader.slot c p.ℓ t.2.1.val 0 128 := by
  obtain ⟨_,_,_,_,ev,_⟩ := h
  rw [fp_own ev]
  exact on_slot H hx (by decide)

theorem SeedAt.latest (L : Lane H t b) (ok : Combine.Checked P (active c p f t b).length)
    (bands : Bands c p f t b i j) (source : SeedAt P i w) (first : EditAt P j 0 r) :
    Latest H w r := by
  obtain ⟨ne,before⟩ := source.before L.small bands first
  refine ⟨ne,before,?_⟩
  intro e l rf he
  by_cases init : H.X.IsInit e
  · exact .inl init
  obtain ⟨wr,_,hit,mem⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,first.slot L.small] at mem
  rcases L.writes ok bands (by decide) mem wr init hit with seed|⟨_,_,edit⟩
  · exact .inr (.inl (SeedAt.unique L.small seed source hit he))
  exact (Nat.not_lt_zero _ (first.rf_earlier edit rf)).elim

theorem EditAt.latest (L : Lane H t b) (ok : Combine.Checked P (active c p f t b).length)
    (bands : Bands c p f t b i j) (source : EditAt P j n w)
    (prior : w ≠ r ∧ H.X.Cause w r)
    (bound : ∀ ⦃e l⦄, H.X.rf e l r → ∀ ⦃m⦄, m < 10 → EditAt P j m e → m ≤ n) :
    Latest H w r := by
  refine ⟨prior.1,prior.2,?_⟩
  intro e l rf he
  by_cases init : H.X.IsInit e
  · exact .inl init
  obtain ⟨wr,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,source.slot L.small] at he
  rcases L.writes ok bands (by decide) he wr init hit with seed|⟨m,lt,edit⟩
  · exact .inr (.inr (seed.before L.small bands source).2)
  rcases (bound rf lt edit).eq_or_lt with rfl|smaller
  · exact .inr (.inl (edit.unique source))
  exact .inr (.inr (edit.before source smaller).2)

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.EditAt.latest
