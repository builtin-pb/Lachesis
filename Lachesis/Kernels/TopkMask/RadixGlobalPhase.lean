import Kernels.TopkMask.RadixBinLast
import Kernels.TopkMask.RadixBinBase

/-! # The global histogram seen by an actual read

A competing write within this launch has one position in the bin's
sequence of uses. The only positions inside the closed interval are
the unique clear and the precise set of contributions. -/

namespace Lachesis.TopkMask.Radix
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {F : ∀ t, (T t).Finish} {κ : Fin S.launches.length} {g u N i d a : Nat}
  {D : Schedule H.X} {R z w : H.E} {x : Ev (Option Nat × Loc)}
  {A : Team T κ g i} {l : Option Nat × Loc}

namespace Lifetime
variable (L : Lifetime A a d u R x F N D)
include L

private theorem classify (hl : l ∈ Team.fp g i d u) (h : Store H.X κ.val w l) :
    ∃ n, BinRole T F κ g u ((4*i+d)%3) N w n := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
  have := L.plan.lane
  obtain ⟨t,ht,hg,⟨j,k,op,ev⟩,_⟩ := History.store_event h
    (List.mem_range.mp hb) (by omega) (by omega)
  exact L.plan.classify (Fin.ext ht) hg ev

theorem separate (hl : l ∈ Team.fp g i d u) (base : Baseline A d u R l z)
    (writes : H.X.Writes w) (mem : H.X.In w l) (out : w ∉ A.sent d u) (ne : w ≠ z) :
    H.X.co w z ∨ ∀ e, e ∈ A.sent d u ∨ e = R → H.X.Cause e w := by
  rcases base.prior w writes mem ne with past|⟨j,ge,store⟩
  · exact .inl past
  rcases ge.eq_or_lt with rfl|later
  · obtain ⟨n,role⟩ := L.classify hl store
    have rank := role.rank L.plan
    by_cases old : n < 3*(4*i+d)
    · have start := base.origin.resolve_left (by omega)
      exact .inl (H.ok.co_of_cause writes base.written ⟨_,mem,base.mem⟩ ne
        (rank.before (L.plan.clear_rank start) H.ok old))
    by_cases now : n ≤ 3*(4*i+d)+2
    · have clear := (role.middle A L.live L.read.hd writes (by omega) now).resolve_right out
      have := clear.positive
      exact (ne (clear.unique (base.origin.resolve_left (by omega)) rfl)).elim
    right
    intro e he
    obtain ⟨_,_,_,_,_,le,current⟩ := L.touch he
    exact current.before rank H.ok (by omega)
  · right
    intro e he
    obtain ⟨_,_,v,hv,launch⟩ := store
    obtain ⟨_,_,⟨t,ht,th⟩,_⟩ := L.touch he
    rw [H.launch] at launch
    have nonres : H.X.space l ≠ .res := by
      obtain ⟨_,_,rfl⟩ := L.loc hl
      rw [H.heap_global]
      decide
    exact H.between_data th hv (.inr writes) mem nonres (by rw [ht]; omega)

theorem phase (exec : S.prog.Executes H.runs H.X) (ready : ∀ j < κ.val, Ready H.X j) :
    Phase H.X (Team.fp g i d u) (A.sent d u) (A.count d u) R := by
  refine ⟨L.measured,fun _ h => (L.add h).before L.load H.ok (by omega),?_⟩
  intro l hl
  obtain ⟨z,base⟩ := L.baseline exec ready hl
  exact ⟨z,base.written,base.mem,base.external,base.zero,base.first,
    fun _ => L.separate hl base⟩

end Lifetime

theorem Timeline.ordered (P : Timeline T F κ g u ((4*i+d)%3) N D)
    (exec : S.prog.Executes H.runs H.X) (ready : ∀ j < κ.val, Ready H.X j)
    (A : Team T κ g i) (ha : a < 3) : A.Ordered a d u :=
  fun _ _ read => Lifetime.phase ⟨P,ha,read⟩ exec ready

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Timeline.ordered
