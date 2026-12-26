import Kernels.TopkMask.RadixLocalCount
import Kernels.TopkMask.RangeValue

/-! # Connecting a local histogram to the launch's actual input -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u k n p m : Nat} {A : Crew T κ c i}

theorem scalar (clean : ¬H.X.Failed) (ready : A.Ready d 2)
    (hj : j < 1024) (hk : k < Lane.countVisits (A.thread j)) :
    loaded ((A.cells d j).keys k).read 0 =
      key ((logit S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i)) (c%3 * chunk S.launches[κ].ℓ + cursor 1 j k)) := by
  have hit := Local.read_get d (A.cells d j).pivot (A.cells d j).keys hk
  obtain ⟨_,⟨load⟩⟩ := ready j hj 1 (by decide) hit (k := 0) (l := 0)
    (x := .acc ⟨Lane.keyWord (A.thread j) k,
      .read .weak .ret (((A.cells d j).keys k).read.1.own 0)⟩) rfl
  have value := load.key_value T clean hk
  unfold assigned at value
  rw [A.cta _ hj,A.lane _ hj] at value
  have eq := congrArg (fun κ : Fin S.launches.length => Val.num (key
    (logit S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i)
      (c%3 * chunk S.launches[κ].ℓ + cursor 1 j k)))) (A.launch _ hj)
  unfold loaded
  rw [value.trans eq]
  exact Nat.mod_eq_of_lt (key_lt _)

theorem local_exact (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (clean : ¬H.X.Failed) (between : A.Between) (hd : d < 4) (hu : u < 256)
    (pref : Prefix (vocab S.launches[κ].ℓ) (logit S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i)) n d p m) (start : A.pair d 0 = p) :
    loaded (A.cells d u).exchange.bin 0 = blockCount S.launches[κ].ℓ (logit S.launches[κ].ℓ (row S.launches[κ].ℓ (c/3) i)) d p u (c%3) :=
  local_count exec whole clean between hd hu pref start
    (fun _ hj _ hk => scalar clean ((A.ready exec whole hd).mono (by decide)) hj hk)

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.local_exact
