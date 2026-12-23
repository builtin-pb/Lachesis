import Proofs.Snapshot.Shared.Project.Access

/-! # A shared byte can be accessed only within its cluster

It suffices to prove locality for address lookup. A dedicated counter,
a peer Tensor Memory cell and the allocation handoff cannot manufacture
an ordinary byte, even in records with several units.
-/

namespace Lachesis.Project
open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {t c home k a off : Nat} {name : String}
  {s z : State} {r : StepOut Loc} {wr : Bool}

private theorem variable_home {V : Vars} {sp : Space}
    (hit : V.locate c t sp k a = some (.byte name (some (home,none)) off)) :
    home = c := by
  obtain ⟨v,_,val⟩ := List.exists_of_findSome?_eq_some hit
  split at val <;> try contradiction
  cases h : v.space <;> simp [h] at val
  exact val.2.1.symm

theorem cluster_byte (tiles : ℓ.clusters.Tiles) (live : c < ℓ.nctas) {w : Win}
    (hit : (ℓ.env d c t).locate w k a = some (.byte name (some (home,none)) off)) :
    ℓ.clusters.clu home = ℓ.clusters.clu c := by
  have localMem (n) (small : n / PTX.ctaSharedWindow < PTX.vol ℓ.clusters.shape)
      (h : (d.vars ℓ.dyn).locate (ℓ.clusters.cta c (n/PTX.ctaSharedWindow)) t .shared k
        (n%PTX.ctaSharedWindow) = some (.byte name (some (home,none)) off)) :
      ℓ.clusters.clu home = ℓ.clusters.clu c := by
    rw [variable_home h]
    exact (Clusters.cta_spec tiles live small).2.2
  cases w with
  | sp sp =>
    by_cases yes : sp = .shared
    · subst sp
      change (d.vars ℓ.dyn).locateIn ℓ.clusters c t (.sp .shared) k a = _ at hit
      simp only [Vars.locateIn] at hit
      split at hit <;> first | contradiction | rw [variable_home hit]
    exact (Warp.not_shared yes hit).elim
  | cluster =>
    change (d.vars ℓ.dyn).locateIn ℓ.clusters c t .cluster k a = _ at hit
    simp only [Vars.locateIn] at hit
    split at hit
    · exact localMem a (by assumption) hit
    contradiction
  | generic =>
    change ℓ.locate d c t .generic k a = _ at hit
    simp only [KLaunch.locate,Vars.locateIn_generic] at hit
    split at hit
    · rename_i l present
      cases hit
      split_ifs at present
      · rename_i within
        apply localMem _ _ present
        apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
        exact within.2
      all_goals rw [variable_home present]
    obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte hit
    cases eq

theorem Touch.locality (tiles : ℓ.clusters.Tiles) (live : c < ℓ.nctas)
    (step : Issued (ℓ.env d c t) s r z)
    (hit : Touch r (.byte name (some (home,none)) off) wr) :
    ℓ.clusters.clu home = ℓ.clusters.clu c := by
  by_contra wrong
  obtain ⟨_,_,_,_,choice,effect⟩ := hit.issued step
  let e := ℓ.env d c t
  have id : Warp.hideShared e e.locate = e := by
    have same : (Warp.hideShared e e.locate).locate = e.locate := by
      funext w
      cases w with
      | sp sp => cases sp <;> rfl
      | cluster | generic => rfl
    unfold Warp.hideShared
    change { e with locate := (Warp.hideShared e e.locate).locate } = e
    rw [same]
  have no := Warp.noShared (ℓ := ℓ) (d := d) (c := c) (t := t)
    (name := name) (home := home) (byte := off) (lookup := e.locate)
    (s := s) (s' := z) (r := r) (x := choice) (by rw [id]; exact effect)
    (fun _ _ _ h => wrong (cluster_byte tiles live h))
  cases hit with
  | own hs ha mem _ => exact no.1 _ hs _ ha mem
  | unit hs ha mem _ => exact no.2 _ hs _ ha mem

end Lachesis.Project
