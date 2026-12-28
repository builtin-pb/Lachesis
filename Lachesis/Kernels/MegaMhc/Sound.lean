import Kernels.MegaMhc.Behind
import Kernels.MegaMhc.Where

/-! # A warp's lanes offer the same

At a meeting that asks it, the lanes' numbers agree: they go by the line and by the leg, which the lanes share, and by the warp and the block's first column. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

noncomputable def Tag.keys (t : Tag) : List (Option Nat) := t.stops.map Item.key
/-- The legs of the warps whose columns go with the leg. -/
def Tag.posts : Tag → Bool | .postP .. | .postK .. | .postE .. | .drain .. => true | _ => false
set_option maxRecDepth 100000 in
private theorem keys_twin : (Tag.all.all fun t => decide (t.keys = t.twin.keys)) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem keys_line : (Tag.all.all fun t => t.posts || t.stops.all fun it => match (lines it.pc).2 with | .tcSt .. | .tcLd .. => false | .bar (.imm b) .. => decide (it.key = some b) | .bar .. => false | _ => true) = true := by decide +kernel

theorem Tag.key_at {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.stops) : t.keys[t.met it.o]? = some it.key := by
  have := (ascends_at (t.stops_eq h).2.1 it hi).1
  rw [Tag.keys, List.getElem?_map]; exact congrArg (Option.map Item.key) this

namespace Guide
variable {S : Launches} {X : Run S} {W : Guide X} {u v : Threads S}

theorem Stands.arg_alike (m : Mate u v) {i i' j j' : Nat} {x x' : Tag × Spot} {it it' : Item} (H : W.Stands u i j x it) (H' : W.Stands v i' j' x' it') (he : (W.st v i').meets = (W.st u i).meets) (hk : it.key.isSome = true) :
    it'.arg (W.val v j') = it.arg (W.val u j) := by
  have mw := W.who_mate m
  have he : (W.who u).past (j + (W.who u).skip) + x.1.met it.o = (W.who v).past (j' + (W.who v).skip) + x'.1.met it'.o := by rw [← H.meets, ← H'.meets, he]
  have hp : it.pc = it'.pc := Who.one_site mw H.tag H'.tag H.site H'.site he
  have okx := W.tag_ok u H.tag
  have okx' := W.tag_ok v H'.tag
  have hkey : it.key = it'.key := by
    have post : ∀ {w : Threads S} {j x}, W.tag w j = some x → x.1.posts = true → 4 ≤ (W.who w).w := fun {w j x} h hx => by
      have a := Who.at_of (W.fits w).w h
      obtain ⟨t, a0⟩ := x
      cases t <;> simp only [Tag.posts, reduceCtorEq, Bool.false_eq_true] at hx <;> have := a.1 <;> omega
    by_cases h4 : 4 ≤ (W.who u).w
    · have hs := Who.twin_alike mw (by omega) (j + (W.who u).skip)
      rw [show (W.who u).sched (j + (W.who u).skip) = some x from H.tag] at hs
      obtain ⟨y, hy, hs⟩ := Option.map_eq_some_iff.1 hs.symm
      rw [Who.past_alike mw (by omega)] at he
      have hl : x.1.sites = y.1.sites := by rw [x.1.sites_twin, y.1.sites_twin, hs]
      obtain ⟨h1, h2⟩ := Who.past_in hy (show (W.who v).sched _ = some x' from H'.tag) (hl ▸ (List.getElem?_eq_some_iff.1 H.site).1) (List.getElem?_eq_some_iff.1 H'.site).1 he
      rw [h1] at hy
      cases hy.symm.trans (show (W.who v).sched _ = some x' from H'.tag)
      have h3 := of_decide_eq_true (List.all_eq_true.1 keys_twin _ (Tag.mem_all _ okx))
      have h3' := of_decide_eq_true (List.all_eq_true.1 keys_twin _ (Tag.mem_all _ okx'))
      have h4 := Tag.key_at okx H.mem
      rw [h3, ← (show x'.1.twin = x.1.twin from hs), ← h3', h2, Tag.key_at okx' H'.mem] at h4
      exact (Option.some.inj h4).symm
    · have line : ∀ {x : Tag × Spot} {it : Item}, x.1.ok = true → it ∈ x.1.stops → x.1.posts = false → _ := fun {x it} h h' h2 => List.all_eq_true.1 ((Bool.or_eq_true _ _ ▸ List.all_eq_true.1 keys_line _ (Tag.mem_all _ h) : _ ∨ _).resolve_left (by rw [h2]; simp)) it h'
      have l1 := line okx H.mem (by by_contra h; exact h4 (post H.tag (by simpa using h)))
      have l2 := line okx' H'.mem (by by_contra h; exact h4 (mw.w ▸ post H'.tag (by simpa using h)))
      rw [← hp] at l2
      have hl := hp ▸ rfl (a := (lines it'.pc).2)
      generalize hl1 : (lines it.pc).2 = l at l1 l2 hl
      cases l
      case bar b _ _ => cases b <;> first | exact (of_decide_eq_true l1).trans (of_decide_eq_true l2).symm | cases l1
      case tcSt | tcLd => cases l1
      case alloc | dealloc => unfold Item.key; rw [hl1, ← hp, hl1]
      all_goals
        have : it.key = none := by unfold Item.key; rw [hl1]
        rw [this] at hk; cases hk
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hk
  have base : (W.who v).base = (W.who u).base := by
    obtain ⟨κ, t⟩ := u; obtain ⟨κ', t'⟩ := v; obtain ⟨h1, h2, -⟩ := m; dsimp only at h1; subst h1
    exact W.bases _ _ _ (Fin.ext h2)
  have h3 : ∀ {w : Threads S} {j x}, W.tag w j = some x → W.val w j 3 = (W.who w).w ∧ W.val w j 4 = (W.who w).base := fun h => ⟨W.val_low _ h rfl, W.val_low _ h rfl⟩
  have b := (h3 H.tag); have b' := (h3 H'.tag)
  have hm := (x.1.stops_eq okx).2.2 it H.mem
  have hm' := (x'.1.stops_eq okx').2.2 it' H'.mem
  rw [Item.arg_key hm hc (by rw [b.1]; exact (W.fits u).w) (by rw [b.2]; exact W.based u), Item.arg_key hm' (hkey ▸ hc) (by rw [b'.1]; exact (W.fits v).w) (by rw [b'.2]; exact W.based v), b.1, b.2, b'.1, b'.2, base, mw.w, hp]
end Guide
end Lachesis.MegaMhc
