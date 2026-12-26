import Kernels.TopkMask.RadixGlobalBin
import Kernels.TopkMask.RadixLocalBound

/-! # Bounds at the entrance to the scan

The operational bound does not require a correct prefix, valid staged
keys, or a completed launch. Only the load and the reached local
histograms of the three blocks are used. -/

namespace Lachesis.TopkMask.Radix.Team
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {g i d u a : Nat} {A : Team T κ g i}

def Ordered (A : Team T κ g i) (a d u : Nat) : Prop :=
  ∀ R x, ((A a).body u).At d 5 466 R x →
    Phase H.X (Team.fp g i d u) (A.sent d u) (A.count d u) R

theorem Ordered.seed (ordered : A.Ordered a d u) (ready : (A a).Ready d 6) (hu : u < 256) :
    ∃ R, Phase H.X (Team.fp g i d u) (A.sent d u) (A.count d u) R ∧
      H.X.rv R = ((A a).cells d u).exchange.source.1.own 0 := by
  let t := (A a).thread u
  let data := (A a).cells d u
  have hit := (data.seed_get i ((T t).seq.atRow i).phase d ((A a).active hu)).1
  obtain ⟨R,⟨h⟩⟩ := ready u (by omega) 5 (by decide) hit (k := 0) (l := 0)
    (x := .acc ⟨stateWord t (Scan.offset t ((4*i+d)%3)),
      .read .weak .ret (data.exchange.source.1.own 0)⟩) rfl
  exact ⟨R,ordered R _ h,by rw [rv,acc?,h.event]; rfl⟩

theorem seed_le (clean : ¬H.X.Failed) (between : ∀ b < 3, (A b).Between)
    (localReady : ∀ b < 3, (A b).Ready d 3)
    (ready : (A a).Ready d 6) (hu : u < 256) (ordered : A.Ordered a d u) :
    (A a).sums d 0 u ≤ maxGlobal := by
  obtain ⟨R,phase,read⟩ := ordered.seed ready hu
  refine (Nat.mod_le _ _).trans (phase.global_le H.ok
    (by rw [read]; exact Val.loads ..) (A.sender d u) (fun _ h => (sent_at h).1)
    (fun _ he _ hf => once he hf) ?_)
  intro E he
  have ha := (sent_at he).1
  exact (Nat.mod_le _ _).trans (Crew.local_le clean (between _ ha) (localReady _ ha) hu)

end Lachesis.TopkMask.Radix.Team
#print axioms Lachesis.TopkMask.Radix.Team.seed_le
