import Kernels.TopkMask.Reached
import Kernels.TopkMask.EdgeClock

/-! # Participation in a selected row on a prefix of an execution -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {t u : S.Thread}
  {i j b d pc n m : Nat} {e : H.E} {x : Ev (Option Nat × Loc)}

theorem same_start (i : Nat) (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) :
    Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i =
      Sites.start S.launches[u.1].ℓ (u.2.1.val/3) i := by
  rw [hc]
  exact congrArg (fun a : Fin S.launches.length => Sites.start S.launches[a].ℓ
    (u.2.1.val/3) i) hk

namespace Row
variable {T : H.Trace t}

theorem segment_prior (r : Row T i) (clean : ¬H.X.Failed)
    (a : T.Reached n) (hd : d < 4) (hb : b < 25)
    (time : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + (4+25*d+b) ≤ n)
    {z : Record} {k l : Nat} (hit : (r.segment d b)[j]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some x) : ∃ f, Nonempty (r.At d b pc f x) := by
  have le : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i ≤ n := by omega
  have prev := (T.counters r.live.le fun q hq => a.limits clean (hq.trans r.live)
    ((Sites.start_strict _ _ hq).le.trans le)).2
  have wd := r.width (a.limits clean r.live le)
  have lt : r.index d b j < a.j := by
    apply a.prior clean _ (r.get hd hb hit)
    · exact Lane.free (t := t) (xs := r.segment d b) (fun _ => (r.data d).segment_tagged hb)
        (List.mem_of_getElem? hit)
    · have bd : 4+25*d+b ≤ Sites.width S.launches[t.1].ℓ (t.2.1.val/3) i := by omega
      rw [index,T.work_weight r.live (List.getElem?_eq_some_iff.mp (r.work hd hb hit)).1.le,
        r.segment_weight hd hb (List.getElem?_eq_some_iff.mp hit).1.le,prev,
        Sites.sites,Sites.within bd]
      unfold Sites.elapsed
      omega
  obtain ⟨f,hf,_⟩ := T.prior a.seen a.event (.inl lt) (r.get hd hb hit) own
  exact ⟨f,⟨⟨hd,hb,j,_,_,z,hit,own,lt.trans a.seen,hf⟩⟩⟩

end Row

namespace Crew
variable {T : ∀ t, H.Trace t} {κ : Fin S.launches.length} {c : Nat}

theorem earlier (A : Crew T κ c i) (clean : ¬H.X.Failed)
    (he : H.X.ev e = .own t (t,j) m x) (hk : t.1 = κ) (hc : t.2.1.val = c)
    (hd : d < 4) (hb : b ≤ 25)
    (time : Sites.start S.launches[κ].ℓ (c/3) i + (4+25*d+b) ≤ H.barIndex t j) :
    A.Ready d b := by
  intro v hv s hs p z pos k l y hit own
  have hvk := (A.launch v hv).trans hk.symm
  have hvc := (A.cta v hv).trans hc.symm
  have lt : Sites.start S.launches[(A.thread v).1].ℓ ((A.thread v).2.1.val/3) i +
      (4+25*d+s) < H.barIndex t j := by
    rw [same_start i hvk hvc,hc]
    rw [congrArg (fun q : Fin S.launches.length => Sites.start S.launches[q].ℓ (c/3) i) hk]
    omega
  obtain ⟨a⟩ := (T (A.thread v)).reached he hvk hvc lt
  exact (A.body v).segment_prior clean a hd (hs.trans_le hb) le_rfl hit own

end Crew
end Lachesis.TopkMask.Radix
