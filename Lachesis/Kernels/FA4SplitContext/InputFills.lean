import Kernels.FA4SplitContext.InputDelivered
import Kernels.FA4SplitContext.CorrQueryFill

/-! # Overlapping copies are one Q strip or ordered uses of a K/V slot -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j o k pc : Nat}
  {r : Record} {q e z : H.E} {l : Location} {b : Access Location H.E .unit}
  {y : Access Location Empty .thread}
  (F : Frame H) (D : Domains H) (G : Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
local notation "byte" => Corr.Fix.Output.atByte
open Corr.Fix Loader
variable (K : Certified H) {w d h : H.E} {b' : Access Location H.E .unit}

include U in
private theorem lower {B : Block c} (A : Runner H B t)
    (lo : 2432≤j) (ev : H.X.ev w=.unit z b)
    (hit : H.X.In w (byte t.2.1.val j)) (wr : H.X.Writes w) : 3072≤j := by
  rcases A.writer U lo ev hit wr with
    ⟨s,hs,i,hi,g⟩|⟨a,ha,i,hi,g⟩|⟨a,ha,i,hi,g⟩
  · obtain ⟨_,eq,low,_⟩ := (g.query_area U hs hi).inside _ hit
    simp [Corr.Fix.Output.atByte] at eq
    unfold Loader.query at low
    omega
  · obtain ⟨_,eq,low,_⟩ := (g.key_area U ha hi).inside _ hit
    simp [Corr.Fix.Output.atByte] at eq
    unfold slice at low
    omega
  obtain ⟨_,eq,low,_⟩ := (g.value_area U ha hi).inside _ hit
  simp [Corr.Fix.Output.atByte] at eq
  unfold slice at low
  omega

include U in
private theorem q_strip {B : Block c} (A : Runner H B t)
    (lo : 3072≤j) (hi : j<134144) (ev : H.X.ev w=.unit z b)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (byte t.2.1.val j)) :
    ∃ s<2, ∃ i<3, A.StripWrite (Index.query s+(5+2*i)) w ∧
      Loader.query s i≤j ∧ j<Loader.query s i+16384 := by
  apply (KV.query_writer A U lo hi wr ni hit).resolve_left
  rintro ⟨_,_,_,_,own⟩
  cases ev.symm.trans own

include F D G R U K in
theorem fills_order (lo : 2432≤j)
    (ev : H.X.ev w=.unit z b) (ev' : H.X.ev d=.unit h b')
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (byte x j))
    (wd : H.X.Writes d) (nd : ¬H.X.IsInit d) (there : H.X.In d (byte x j)) :
    w=d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  by_cases same : w=d
  · exact .inl same
  obtain ⟨t,i,y,mk,eq⟩ := Overlay.Query.from_unit F ev wr hit (.inr lo)
  obtain rfl := eq lo
  have who : H.X.thOf w=some t := by simp [thOf,ev,mk.ev]
  obtain ⟨B,⟨A⟩⟩ := Async.elected F D G R mk.ht mk.warp (Async.issued ev who)
  have floor := lower U A lo ev hit wr
  have ov : H.X.Overlap w d := ⟨_,hit,there⟩
  rcases lt_or_ge j 134144 with small|large
  · obtain ⟨s,hs,i,hi,L,l1,h1⟩ := q_strip U A floor small ev wr ni hit
    obtain ⟨s',hs',i',hi',L',l2,h2⟩ := q_strip U A floor small ev' wd nd there
    unfold Loader.query at l1 h1 l2 h2
    obtain rfl : s=s' := by omega
    obtain rfl : i=i' := by omega
    exact .inl ((L.query_area U hs hi).unique L' ov)
  obtain ⟨a,i,Y,_⟩ := KV.writer A K U large wr ni hit
  obtain ⟨a',i',Y',_⟩ := KV.writer A K U large wd nd there
  obtain ⟨u,_,⟨M⟩⟩ := Matrix.reader (B:=B) F D G R mk.ht A.owner
  have law := KV.exchange A M U
  rcases lt_trichotomy a a' with lt|rfl|gt
  · exact .inr (.inl (KV.fill_order law U Y Y' lt ov same))
  · obtain rfl := (Y.same Y' U ov).2
    exact .inl ((Y.area U).unique Y'.at_ ov)
  exact .inr (.inr (KV.fill_order law U Y' Y gt ⟨_,there,hit⟩ (Ne.symm same)))

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.fills_order
