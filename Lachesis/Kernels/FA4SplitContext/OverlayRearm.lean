import Kernels.FA4SplitContext.OverlayDrain

/-! # F1678 cannot replace a Q fill

The last arrival joins a new phase. Hence even a consumer reading the
state it leaves sees every first-phase transfer. -/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E]
  {A : Finset E} {i q z : E} {t : I.Th} {r : I.Rec} {k : Nat}
  {fp : List I.Loc} {sq : Strength Rd} {v : Val} {da : E → Nat} {dt : E → Int}

theorem q_rearmed (h : G.Admitted)
    (obj : MbObj G (insert z A) i ⟨1, by decide⟩)
    (arr : ∀ a ∈ insert z A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i ∧
      G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
    (bytes : ∀ a ∈ A, dt a = 65536 * (da a : Int) - 16384)
    (bound : A.card ≤ 4) (one : A.sum da ≤ 1)
    (za : da z = 1) (zt : dt z = 49152)
    {d : E} {td : I.Th} {rd : I.Rec} {kd : Nat} {fd : List I.Loc} {vd : Val}
    (drain : G.ev d = .own td rd kd (.acc ⟨fd, .read (.strong .acquire .cta)
      (.wait (.parity false)) vd⟩))
    (same : G.SameFp d i) (po : G.po d z)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩))
    (loc : G.SameFp q i) :
    A.sum da = 1 ∧ A.card = 4 ∧ ∀ a ∈ A, G.Obs a q := by
  obtain ⟨ok,last,size⟩ := q_rules bytes bound one
  obtain ⟨fa,ft,co⟩ := before_rearm h obj arr ok last drain same po
  have ne : z ∉ A := fun hz => h.wf.co_irrefl z (co z hz)
  let round (a : E) : Nat := if a = z then 1 else 0
  have earlier (a : E) (ha : a ∈ A) : round a = 0 :=
    if_neg (fun e : a = z => ne (e ▸ ha))
  have zero : (insert z A).filter (round · = 0) = A := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨m,r⟩ => m.resolve_left (by rintro rfl; simp [round] at r),
      fun ha => ⟨.inr ha,earlier a ha⟩⟩
  have rest (u : Nat) : (insert z A).filter (round · = u+1) ⊆ {z} := by
    intro x hx
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp m with eq|hx
    · exact Finset.mem_singleton.mpr eq
    rw [earlier _ hx] at r
    omega
  have word : TxWord G (insert z A) i ⟨1,by decide⟩ da dt round := by
    refine ⟨obj,arr,?_,?_,?_,?_⟩
    · rintro (_|u) S sub
      · rw [zero] at sub
        exact ok S sub
      · rcases Finset.subset_singleton_iff.mp (sub.trans (rest u)) with rfl|rfl <;>
          simp [za,zt,MbState.txOk]
    · rintro (_|u) S sub a d
      · rw [zero] at sub ⊢
        exact last S sub a d
      · rcases Finset.subset_singleton_iff.mp (sub.trans (rest u)) with rfl|rfl
        · simp at a
        · simp [zt] at d
    · intro a ha u hu
      have e : u = 0 := by unfold round at hu; split at hu <;> omega
      rw [e,zero]
      exact ⟨fa,ft⟩
    · intro a ha b hb lt
      rcases Finset.mem_insert.mp ha with ea | ha0
      · rw [ea] at lt; simp [round] at lt; split at lt <;> omega
      rcases Finset.mem_insert.mp hb with eb|hb0
      · rw [eb]; exact co _ ha0
      rw [earlier b hb0] at lt
      omega
  exact ⟨fa, size fa ft, fun a ha =>
    word.wait_obs h hq loc (u := 0) rfl (Nat.zero_le _) a
      (Finset.mem_insert_of_mem ha) (earlier a ha)⟩

#print axioms q_rearmed
end Lachesis.FA4SplitContext
