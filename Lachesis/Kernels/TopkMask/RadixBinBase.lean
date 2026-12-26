import Kernels.TopkMask.RadixBinUses
import Kernels.TopkMask.RangeBaseline

/-! # Which zero starts a lifetime

Only the first digit of the first row can use the baseline carried
from an earlier launch. Every later lifetime starts with an actual
clear of the recycled slot. The two cases expose the same interface
for comparing writes outside this lifetime. -/

namespace Lachesis.TopkMask.Radix.Lifetime
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {F : ∀ t, (T t).Finish} {κ : Fin S.launches.length} {g u N i d a : Nat}
  {D : Schedule H.X} {R z w : H.E} {x : Ev (Option Nat × Loc)}
  {A : Team T κ g i} {l : Option Nat × Loc} {t : S.Thread}

structure Baseline (A : Team T κ g i) (d u : Nat) (R : H.E)
    (l : Option Nat × Loc) (z : H.E) : Prop where
  written : H.X.Writes z
  mem : H.X.In z l
  external : z ∉ A.sent d u
  zero : ∀ j, (H.X.fp z)[j]? = some l → (H.X.wv z).part 8 j = some 0
  first : H.X.IsInit z ∨ ∀ e, e ∈ A.sent d u ∨ e = R → H.X.Cause z e
  prior : ∀ w, H.X.Writes w → H.X.In w l → w ≠ z →
    H.X.co w z ∨ ∃ j ≥ κ.val, Store H.X j w l
  origin : 4*i+d = 0 ∨ Clear T κ g u ((4*i+d)%3) (4*i+d) z

private theorem compared (hz : H.Word z t 0 (3104*g+(4*u+1024*((4*i+d)%3))))
    (ht : t.1 = κ) (lz : H.X.In z l) (space : H.X.space l ≠ .res)
    (hw : H.X.Writes w) (lw : H.X.In w l) (ne : w ≠ z) :
    H.X.co w z ∨ ∃ j ≥ κ.val, Store H.X j w l := by
  have overlap : H.X.Overlap w z := ⟨l,lw,lz⟩
  by_cases init : H.X.IsInit w
  · exact .inl (H.ok.wf.co_init _ _ init hz.writes overlap ne)
  obtain ⟨v,_,_,_,he⟩ := H.mem init (.inr hw)
  have th : H.X.thOf w = some v := by simp [thOf,he]
  rcases lt_or_ge v.1.val κ.val with lt|later
  · exact .inl (H.ok.co_of_cause hw hz.writes overlap ne
      (H.between_data th hz.thread (.inr hz.writes) lz space (by rw [ht]; exact lt)))
  · exact .inr ⟨_,later,hw,lw,v,th,H.launch v⟩

variable (L : Lifetime A a d u R x F N D)
include L

theorem baseline (exec : S.prog.Executes H.runs H.X) (ready : ∀ j < κ.val, Ready H.X j)
    (hl : l ∈ Team.fp g i d u) : ∃ z, Baseline A d u R l z := by
  have nonres : H.X.space l ≠ .res := by
    obtain ⟨_,_,rfl⟩ := L.loc hl
    rw [H.heap_global]
    decide
  rcases Nat.eq_zero_or_pos (4*i+d) with first|pos
  · obtain ⟨z,wz,lz,out,zero,old,prior⟩ := H.state_baseline exec ready (L.loc hl)
    refine ⟨z,wz,lz,?_,zero,?_,prior,.inl first⟩
    · intro add
      obtain ⟨_,_,⟨t,ht,th⟩,_⟩ := L.touch (.inl add)
      exact out ⟨wz,lz,t,th,by rw [H.launch,ht]⟩
    · rcases old with init|⟨j,lt,store⟩
      · exact .inl init
      right
      intro e he
      obtain ⟨fp,mem,⟨t,ht,th⟩,_⟩ := L.touch he
      exact (H.ordered_store store th mem (by rwa [In,fp]) nonres (by rw [ht]; exact lt)).2
  · obtain ⟨z,clear⟩ := L.clear pos
    obtain ⟨t,ht,wz,val⟩ := clear.word
    have lz : H.X.In z l := by rw [In,wz.footprint]; exact hl
    refine ⟨z,wz.writes,lz,clear.not_sent L.plan.lane,?_,.inr ?_,?_,.inr clear⟩
    · intro j _
      rw [val]
      simp [Val.part,bits]
    · intro e he
      obtain ⟨_,_,_,_,lt,_,rank⟩ := L.touch he
      exact (L.plan.clear_rank clear).before rank H.ok lt
    · exact fun _ => compared wz ht lz nonres

end Lachesis.TopkMask.Radix.Lifetime
#print axioms Lachesis.TopkMask.Radix.Lifetime.baseline
