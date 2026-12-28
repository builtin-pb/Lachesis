import Kernels.FA4SplitContext.TransferWait
import Kernels.FA4SplitContext.CopyProgressBlank

/-! # Answers on the two states visible after Q completes
The state can be fresh for phase one or have an outstanding 49,152-byte
expect on that same phase. Neither can be confused with phase zero. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Exec Classical
open Corr.Fix.Overlay
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t : S.Thread} {i o : Nat} {b : σ.E}
  {A : Finset σ.H.E} {r z d : σ.H.E} {da : σ.H.E → Nat} {dt : σ.H.E → Int}

theorem immediate (blocked : σ.X.Blocked σ.D σ.G b)
    (test : Soft.Testing σ t b i (shared t.2.1.val o 8) false)
    (loc : σ.H.X.fp r=shared t.2.1.val o 8)
    (obj : σ.H.X.MbObj A r ⟨1,by decide⟩)
    (arr : ∀ a ∈ A, σ.H.X.Reads a ∧ σ.H.X.Writes a ∧ ¬σ.H.X.IsInit a ∧
      σ.H.X.SameFp a r ∧ σ.H.X.wv a =
        (Upd.mbStep (da a) (dt a) (σ.H.X.rv a)).getD (σ.H.X.rv a))
    (bytes : ∀ a ∈ A, dt a = 65536 * (da a : Int) - 16384)
    (four : A.card=4) (one : A.sum da=1) : False := by
  obtain ⟨ok,last,_⟩ := q_rules bytes four.le one.le
  have sum : A.sum dt=0 := by
    rw [Finset.sum_congr rfl fun a ha => bytes a ha,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [← Nat.cast_sum,one]
    simp [four]
  have word : TxWord σ.H.X A r ⟨1,by decide⟩ da dt (fun _ => 0) := by
    refine ⟨obj,arr,fun _ S sub => ok S (sub.trans (Finset.filter_subset _ _)),
      ?_,fun a ha u hu => (Nat.not_lt_zero u hu).elim,fun _ _ _ _ lt => (Nat.lt_irrefl 0 lt).elim⟩
    intro u S sub ha ht
    have eq := last S (sub.trans (Finset.filter_subset _ _)) ha ht
    exact Finset.eq_of_subset_of_card_le sub
      ((Finset.card_filter_le _ _).trans (le_of_eq (congrArg Finset.card eq.symm)))
  obtain ⟨_,_,ev,_⟩ := test
  let phase (_ : σ.H.E) := (0 : Nat)
  have zero : A.filter (phase · = 0)=A := by ext;simp [phase]
  have empty : A.filter (phase · = 0+1)=∅ := by ext;simp [phase]
  have counted := (congrArg (fun S => Finset.sum S da) zero).trans one
  have total := (congrArg (fun S => Finset.sum S dt) zero).trans sum
  have open_ : (A.filter (phase · = 0+1)).sum da ≠ 1 := by rw [empty,Finset.sum_empty];decide
  refine transfer_wait σ.H.ok word (u:=0) counted total
    (fun _ _ => by decide) (.inl open_) ev ?_ rfl blocked
  intro l
  change σ.X.In b l ↔ σ.H.X.In r l
  rw [In,In,loc,fp_own ev]
  simp only [Ev.fp,shared,List.map_map]
  rfl

theorem rearmed (blocked : σ.X.Blocked σ.D σ.G b)
    (test : Soft.Testing σ t b i (shared t.2.1.val o 8) false)
    (loc : σ.H.X.fp r=shared t.2.1.val o 8)
    (obj : σ.H.X.MbObj (insert z A) r ⟨1,by decide⟩)
    (arr : ∀ a ∈ insert z A, σ.H.X.Reads a ∧ σ.H.X.Writes a ∧ ¬σ.H.X.IsInit a ∧
      σ.H.X.SameFp a r ∧ σ.H.X.wv a =
        (Upd.mbStep (da a) (dt a) (σ.H.X.rv a)).getD (σ.H.X.rv a))
    (bytes : ∀ a ∈ A, dt a = 65536 * (da a : Int) - 16384)
    (bound : A.card ≤ 4) (one : A.sum da ≤ 1)
    (za : da z = 1) (zt : dt z = 49152)
    {td rd kd fd vd}
    (drain : σ.H.X.ev d = .own td rd kd (.acc ⟨fd,.read (.strong .acquire .cta)
      (.wait (.parity false)) vd⟩))
    (same : σ.H.X.SameFp d r) (po : σ.H.X.po d z) : False := by
  obtain ⟨ok,last,_⟩ := q_rules bytes bound one
  obtain ⟨fa,ft,co⟩ := before_rearm σ.H.ok obj arr ok last drain same po
  have ne : z ∉ A := fun hz => σ.ok.wf.co_irrefl z (co z hz)
  let round (a : σ.H.E) : Nat := if a=z then 1 else 0
  have earlier (a : σ.H.E) (ha : a ∈ A) : round a=0 :=
    if_neg (fun e : a=z => ne (e ▸ ha))
  have zero : (insert z A).filter (round · = 0) = A := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_insert]
    exact ⟨fun ⟨m,r⟩ => m.resolve_left (by rintro rfl; simp [round] at r),
      fun ha => ⟨.inr ha,earlier a ha⟩⟩
  have rest (u : Nat) : (insert z A).filter (round · = u+1) ⊆ {z} := by
    intro x hx
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp m with eq|hx
    · exact Finset.mem_singleton.mpr eq
    rw [earlier _ hx] at r
    omega
  have word : TxWord σ.H.X (insert z A) r ⟨1,by decide⟩ da dt round := by
    refine ⟨obj,arr,?_,?_,?_,?_⟩
    · rintro (_|u) S sub
      · rw [zero] at sub
        exact ok S sub
      · rcases Finset.subset_singleton_iff.mp (sub.trans (rest u)) with rfl|rfl <;>
          simp [za,zt,MbState.txOk]
    · rintro (_|u) S sub a h
      · rw [zero] at sub ⊢
        exact last S sub a h
      · rcases Finset.subset_singleton_iff.mp (sub.trans (rest u)) with rfl|rfl
        · simp at a
        · simp [zt] at h
    · intro a ha u hu
      have e : u=0 := by unfold round at hu;split at hu <;> omega
      rw [e,zero]
      exact ⟨fa,ft⟩
    · intro a ha b hb lt
      rcases Finset.mem_insert.mp ha with ea|ha0
      · rw [ea] at lt;simp [round] at lt;split at lt <;> omega
      rcases Finset.mem_insert.mp hb with eb|hb0
      · rw [eb];exact co _ ha0
      rw [earlier b hb0] at lt
      omega
  have latest : (insert z A).filter (round · = 0+1) = {z} :=
    Finset.Subset.antisymm (rest 0) (Finset.singleton_subset_iff.mpr (by simp [round]))
  obtain ⟨_,_,ev,_⟩ := test
  have counted := (congrArg (fun S => Finset.sum S da) zero).trans fa
  have total := (congrArg (fun S => Finset.sum S dt) zero).trans ft
  have open_ : ((insert z A).filter (round · = 0+1)).sum dt ≠ 0 := by
    rw [latest,Finset.sum_singleton,zt]; decide
  refine transfer_wait σ.H.ok word (u:=0) counted total
    (fun _ _ => by unfold round;split <;> decide)
    (.inr open_) ev ?_ rfl blocked
  intro l
  change σ.X.In b l ↔ σ.H.X.In r l
  rw [In,In,loc,fp_own ev]
  simp only [Ev.fp,shared,List.map_map]
  rfl

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.rearmed
