import Kernels.TopkMask.Bar
import Proofs.Kit.Round

/-! # The ordinal of a barrier in a thread's issued records

Count only actual arrivals at barrier zero. Its warp rendezvous,
any failed site checks and the intervening shuffles consume no
barrier phase. Only records before the event in question contribute.
-/

namespace Lachesis.TopkMask.History
open Front Exec Classical
variable {S : Launches} (H : History S) (t : S.Thread) {i j : Nat}

def barAt (i : Nat) : Prop :=
  ∃ pc m v, (H.runs t)[i]? = some (Bar.arrival (S.prog.env t) pc m v)

noncomputable def barIndex (H : History S) (t : S.Thread) : Nat → Nat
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

theorem bar_weight (U : Finset S.Thread)
    (hU : ∀ u, u ∈ U ↔ H.X.cta u = (t.1.val,t.2.1.val)) :
    ∑ _u ∈ U, (1 : Nat) = 1024 := by
  obtain ⟨_,h⟩ := H.call t.1
  let into := fun v : Fin S.launches[t.1].ℓ.nthreads => (⟨t.1,t.2.1,v⟩ : S.Thread)
  have inj : Function.Injective into := fun _ _ he =>
    Fin.ext (congrArg (fun u : S.Thread => u.2.2.val) he)
  have eq : U = Finset.univ.image into := by
    ext u
    simp only [hU,Finset.mem_univ,true_and,Finset.mem_image,H.cta_location]
    constructor
    · intro he
      obtain ⟨hk,hb⟩ := Prod.mk.inj he
      let v : Fin S.launches[t.1].ℓ.nthreads := ⟨_,lt_of_lt_of_eq (H.tid u) h.nthreads.symm⟩
      exact ⟨v,thread_inj (into v) (Fin.ext hk.symm) hb.symm rfl⟩
    · rintro ⟨u,rfl⟩
      rfl
  rw [eq,Finset.sum_const,Finset.card_image_of_injective _ inj,
    Finset.card_univ,Fintype.card_fin,h.nthreads]
  rfl

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.bar_weight
