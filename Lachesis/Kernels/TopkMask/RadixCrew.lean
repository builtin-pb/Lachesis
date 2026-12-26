import Kernels.TopkMask.RadixTurn

/-! # A single CTA's traces on one selected row

A position past an answered CTA barrier gives actual events throughout
the earlier segments of every thread. An incomplete vote only needs
this property for the segments through the final scan write. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d n : Nat}

structure Crew (T : ∀ t, H.Trace t) (κ : Fin S.launches.length) (c i : Nat) where
  thread : Nat → S.Thread
  launch : ∀ j < 1024, (thread j).1 = κ
  cta : ∀ j < 1024, (thread j).2.1.val = c
  lane : ∀ j < 1024, (thread j).2.2.val = j
  body : ∀ j, Row (T (thread j)) i
  limit : ∀ j < 1024, ((T (thread j)).seq.atRow i).limit =
    .num (k S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i))

namespace Crew

theorem exists_of (T : ∀ t, H.Trace t) (hc : c < S.launches[κ].ℓ.nctas)
    (rows : ∀ t : S.Thread, t.1 = κ → t.2.1.val = c →
      Nonempty (Row (T t) i) ∧ ((T t).seq.atRow i).limit =
        .num (k S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i))) :
    Nonempty (Crew T κ c i) := by
  obtain ⟨_,call⟩ := H.call κ
  let thread : Nat → S.Thread := fun j => ⟨κ,⟨c,hc⟩,⟨j%1024,by rw [call.nthreads]; omega⟩⟩
  have h (j : Nat) := rows (thread j) rfl rfl
  exact ⟨⟨thread,fun _ _ => rfl,fun _ _ => rfl,fun _ hj => Nat.mod_eq_of_lt hj,
    fun j => Classical.choice (h j).1, fun j _ => (h j).2⟩⟩

variable (A : Crew T κ c i)

theorem member (t : S.Thread) (hk : t.1 = κ) (hc : t.2.1.val = c) :
    A.thread t.2.2.val = t :=
  History.thread_inj _ ((A.launch _ (H.tid t)).trans hk.symm)
    ((A.cta _ (H.tid t)).trans hc.symm) (A.lane _ (H.tid t))

def Ready (d n : Nat) : Prop :=
  ∀ j < 1024, ∀ b < n, ∀ {pc : Nat} {z : Record} {pos k l : Nat} {x : Ev (Option Nat × Loc)},
    ((A.body j).segment d b)[pos]? = some (pc,z) →
    (z.own[k]?).bind (·[l]?) = some x → ∃ e, Nonempty ((A.body j).At d b pc e x)

theorem ready (exec : S.prog.Executes H.runs H.X) (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (hd : d < 4) : A.Ready d 25 := by
  intro j _ b hb pc z pos k l x hit own
  exact Row.At.complete _ exec (whole _) hd hb hit own

theorem Ready.mono {A : Crew T κ c i} {m : Nat} (h : A.Ready d n) (le : m ≤ n) :
    A.Ready d m := by
  intro j hj b hb pc z pos k l x hit own
  exact h j hj b (hb.trans_le le) hit own

end Crew
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Crew.ready
