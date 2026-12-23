import Proofs.Kit.Warp.Footprint
import Proofs.Kit.Launch

/-!
# Excluding all shared bytes from a step

When a step still succeeds after a shared byte is removed from
lookup, none of its events can reach that byte. The pair's handoff is a dedicated
location. Only allocator or Tensor Memory locations have a peer.
-/

namespace Lachesis.Warp

open Front

variable {ℓ : KLaunch} {d : KDecoded} {c t al a home byte : Nat}
  {name : String} {sp : Space} {s s' : TState Nat} {i : Instr Nat} {r : StepOut Loc}

private theorem off (v : Vars) (ne : sp ≠ .shared) :
    v.locate c t sp al a ≠ some (.byte name (some (home,none)) byte) := by
  intro hit
  obtain ⟨x,hx,e⟩ := List.exists_of_findSome?_eq_some hit
  have space := beq_iff_eq.mp (List.mem_filter.mp hx).2
  split at e
  · rw [space] at e
    cases sp <;> simp at e ne
  cases e

theorem not_shared (ne : sp ≠ .shared) :
    (ℓ.env d c t).locate (.sp sp) al a ≠ some (.byte name (some (home,none)) byte) := by
  intro hit
  change ℓ.locate d c t (.sp sp) al a = some (.byte name (some (home,none)) byte) at hit
  have alloc : ℓ.allocLoc al a ≠ some (.byte name (some (home,none)) byte) := by
    intro h
    obtain ⟨_, _, _, _, _, he⟩ := allocLoc_byte h
    cases he
  have miss := off (c := c) (t := t) (al := al) (a := a) (name := name) (home := home) (byte := byte) (d.vars ℓ.dyn) ne
  cases sp
  case global =>
    simp only [KLaunch.locate] at hit
    split at hit
    · cases hit; exact miss ‹_›
    exact alloc hit
  case tmem =>
    simp only [KLaunch.locate,Vars.locateIn] at hit
    split at hit <;> cases hit
  case shared => contradiction
  all_goals exact miss hit

def hideShared (e : Env Nat Loc) (locate : Win → Nat → Nat → Option Loc := fun _ _ _ => none) := { e with locate := fun w =>
    match w with
    | .sp .shared | .generic | .cluster => locate w
    | _ => e.locate w }

variable {lookup : Win → Nat → Nat → Option Loc}

theorem unplaced (removed : ∀ w al x, lookup w al x ≠ some (.byte name (some (home,none)) byte)) :
    ∀ wr, ¬Placed (hideShared (ℓ.env d c t) lookup) i wr (.byte name (some (home,none)) byte) := by
    rintro wr (⟨w,k,n,loc,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨p,peer,address⟩)
    rotate_right
    · change (if d.paired then some (pairOf ℓ.clusters c) else none) = some p at peer
      split at peer <;> cases peer
      rcases address with hand | ⟨v,hv⟩
      · cases hand
      · cases v <;> simp [pairOf] at hv
    · cases w with
      | sp sp =>
        by_cases eq : sp = .shared
        · subst sp; exact removed (.sp .shared) k n loc
        apply not_shared (ℓ := ℓ) (d := d) (c := c) (t := t) (al := k) (a := n)
          (name := name) (home := home) (byte := byte) eq
        cases sp <;> first | contradiction | exact loc
      | generic => exact removed .generic k n loc
      | cluster => exact removed .cluster k n loc
    all_goals cases he

theorem noShared {x : Lachesis.Choice i}
    (step : Instr.step (hideShared (ℓ.env d c t) lookup) s i x = some (r,s'))
    (removed : ∀ w al x, lookup w al x ≠ some (.byte name (some (home,none)) byte) := by intro _ _ _ h; cases h) :
    (∀ st ∈ r.own, ∀ b, .acc b ∈ st → .byte name (some (home,none)) byte ∉ b.fp) ∧
    ∀ u ∈ r.unit, ∀ b ∈ u, .byte name (some (home,none)) byte ∉ b.fp := by
  have fp := instr_fp step
  have miss := unplaced (ℓ := ℓ) (d := d) (c := c) (t := t) (i := i) removed
  constructor
  · intro st hs b hb hl
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt miss (k := k) (j := j) (by rw [hk]; exact hj) hl
    cases eq
  intro u hu b hb hl
  exact (miss _ (fp.1 _ hu _ hb _ hl)).elim

#print axioms noShared
end Lachesis.Warp
