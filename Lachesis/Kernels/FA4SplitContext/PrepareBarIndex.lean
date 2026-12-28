import Kernels.FA4SplitContext.PrepareOrigin
import Kernels.FA4SplitContext.PrepareIsolation
import Kernels.MoeDispatch.Bar.Rounds
import Proofs.Kit.Phased
import Proofs.Kit.Round

/-! # The ordinal of a barrier in a thread's issued records

Count only actual arrivals at barrier zero. Its warp rendezvous,
any failed site checks and the intervening shuffles consume no
barrier phase. Only records before the event in question contribute.
-/

namespace Lachesis.FA4SplitContext.History
open Front Exec Classical
variable {S : Launches} {call : Call} {A B C : Launched} (H : History call S A B C) (t : S.Thread) {i j : Nat}

/-- Only the records of the given launch can touch its private barrier.
Other launches may use additional barriers and different protocols. -/
structure Barriers (κ : Fin S.launches.length) : Prop where
  shape : ∀ {t : S.Thread} {i : Nat} {r}, t.1.val = κ.val → (H.runs t)[i]? = some r →
    ∀ {d k y}, H.X.ev d = .own t (t,i) k y →
    Dispatch.Bar.Away ⟨r.own,[]⟩ ∨ ∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y
  units : ∀ {e : H.E} {a b c}, H.X.ev e = .unit a b → H.X.In e (some κ.val,.bar c 0) → False

def barAt (i : Nat) : Prop :=
  ∃ pc m v, (H.runs t)[i]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v)

noncomputable def barIndex (H : History call S A B C) (t : S.Thread) : Nat → Nat
  | 0 => 0
  | i+1 => barIndex H t i + if H.barAt t i then 1 else 0

noncomputable def barOrdinal (e : H.E) : Nat :=
  match H.X.ev e with
  | .own u (_,i) .. => H.barIndex u i
  | _ => 0

theorem barIndex_le (i : Nat) : H.barIndex t i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih => rw [barIndex]; split <;> omega

theorem barIndex_mono : Monotone (H.barIndex t) :=
  monotone_nat_of_le_succ (fun i => by rw [barIndex]; omega)

theorem barIndex_lt (hi : H.barAt t i) (lt : i < j) : H.barIndex t i < H.barIndex t j := by
  have h := H.barIndex_mono t (show i+1 ≤ j from lt)
  rw [barIndex,ite_eq_left hi] at h
  exact h

theorem barIndex_unique (hi : H.barAt t i) (hj : H.barAt t j)
    (eq : H.barIndex t i = H.barIndex t j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact ((H.barIndex_lt t hi lt).ne eq).elim
  · rfl
  · exact ((H.barIndex_lt t hj lt).ne eq.symm).elim

theorem barIndex_before (h : j < H.barIndex t i) :
    ∃ k < i, H.barAt t k ∧ H.barIndex t k = j := by
  induction i with
  | zero => simp [barIndex] at h
  | succ i ih =>
    by_cases lt : j < H.barIndex t i
    · obtain ⟨k,hk,yes,eq⟩ := ih lt
      exact ⟨k,by omega,yes,eq⟩
    rw [barIndex] at h
    split at h
    · exact ⟨i,by omega,by assumption,by omega⟩
    · omega

theorem cta_location : H.X.cta t = (t.1.val,t.2.1.val) := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := H.graph
  rw [hc]
  rfl

theorem bar_cta {u : S.Thread} (h : (S.prog.env u).bar 0 = (S.prog.env t).bar 0) :
    H.X.cta u = (t.1.val,t.2.1.val) := by
  rw [bar,bar] at h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  rw [H.cta_location]
  exact Prod.ext (Option.some.inj h1) (Loc.bar.inj h2).1

export Dispatch.History (cta_size bar_size)

theorem bar_weight (U : Finset S.Thread)
    (hU : ∀ u, u ∈ U ↔ H.X.cta u = (t.1.val,t.2.1.val)) :
    ∑ u ∈ U, Lachesis.weight (S.prog.env u) = (S.prog.env t).ctaSize := by
  let into := fun v : Fin S.launches[t.1].ℓ.nthreads => (⟨t.1,t.2.1,v⟩ : S.Thread)
  have inj : Function.Injective into := fun _ _ he =>
    Fin.ext (congrArg (fun u : S.Thread => u.2.2.val) he)
  have eq : U = Finset.univ.image into := by
    ext u
    simp only [hU,Finset.mem_univ,true_and,Finset.mem_image,H.cta_location]
    constructor
    · rcases u with ⟨κ,c,i⟩
      intro he
      obtain ⟨hk,hb⟩ := Prod.mk.inj he
      obtain rfl : κ = t.1 := Fin.ext hk
      obtain rfl : c = t.2.1 := Fin.ext hb
      exact ⟨i,rfl⟩
    · rintro ⟨u,rfl⟩
      rfl
  rw [eq,Finset.sum_image inj.injOn,cta_size, ← weight_sum (ℓ := S.launches[t.1].ℓ)
    (d := S.launches[t.1].d) t.2.1.val]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [into,Launches.prog]
  split <;> rfl

end Lachesis.FA4SplitContext.History
