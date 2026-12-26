import Kernels.TopkMask.SignalTime

/-! # The bin contributions of a block at the global handoff

An event beyond the first barrier of an ordinary row witnesses the
same selection in every thread. At the signal, three completed
intervals already include every contribution of this block.
-/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
    {κ : Fin S.launches.length} {c i d : Nat}

theorem after_event (clean : ¬H.X.Failed) {t : S.Thread} {j m : Nat} {e : H.E}
    {x : Ev (Option Nat × Loc)} (he : H.X.ev e = .own t (t,j) m x)
    (live : i < (T t).seq.count) (sel : Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3) i)
    (lt : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i < H.barIndex t j) :
    Nonempty (Crew T t.1 t.2.1.val i) := by
  apply exists_of _ t.2.1.isLt
  intro v hv hc
  have here : i < (T v).seq.count := by
    rw [(T v).same_rows (T t) hv (congrArg (·/3) hc)]
    exact live
  obtain ⟨a⟩ := (T v).reached he hv hc ((same_start i hv hc).trans_lt lt)
  have lim := a.limits clean here le_rfl
  constructor
  · apply Row.exists_of _ here
    rw [((T v).value here lim).2,hc]
    rw [congrArg (fun q : Fin S.launches.length => Sites.ordinary S.launches[q].ℓ (t.2.1.val/3) i) hv]
    exact sel
  · rw [lim,assigned,hc]
    exact congrArg (fun q : Fin S.launches.length =>
      Val.num (k S.launches[q].ℓ (row S.launches[q].ℓ (t.2.1.val/3) i))) hv

theorem offered (clean : ¬H.X.Failed) (ord : Sites.ordinary S.launches[κ].ℓ (c/3) i)
    (hd : d < 4) {t : S.Thread} (hk : t.1 = κ) (hb : t.2.1.val = c)
    (live : i < (T t).seq.count) {j k : Nat} {e : H.E} {x : Ev (Option Nat × Loc)}
    (he : H.X.ev e = .own t (t,j) k x)
    (time : Sites.start S.launches[κ].ℓ (c/3) i + (7+25*d) ≤ H.barIndex t j) :
    ∃ B : Crew T κ c i, B.Ready d 3 := by
  subst κ c
  obtain ⟨B⟩ := after_event (T := T) clean he live ord (by omega)
  exact ⟨B,B.earlier clean he rfl rfl hd (by decide : 3 ≤ 25) (by omega)⟩

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.offered
