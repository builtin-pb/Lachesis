import Kernels.TopkMask.RangePrior

/-! # The zero writer preceding a call

For a histogram bin a writer must be identified even without knowing
whether it supplies a read. Take the latest call to touch that byte,
or its initial write if all earlier calls skipped it. -/

namespace Lachesis.TopkMask.History
open Front Exec

variable {S : Launches} (H : History S) {w : H.E} {l : Option Nat × Loc} {n : Nat}

private theorem launch_of_write (hw : H.X.Writes w) (hl : H.X.In w l) (hi : ¬H.X.IsInit w) :
    ∃ j, Store H.X j w l := by
  obtain ⟨t,_,_,_,he⟩ := H.mem hi (.inr hw)
  exact ⟨t.1.val,hw,hl,t,by simp [thOf,he],H.launch t⟩

private theorem initial_at (exec : S.prog.Executes H.runs H.X) (l : Option Nat × Loc) :
    ∃ z, H.X.ev z = .init l (S.prog.init l) := by
  obtain ⟨name,_,cover,hn,_⟩ := exec
  obtain ⟨z,hz⟩ := cover (.init l) (by simp [Prog.evAt])
  rcases Prog.name_cases hn H.noUnits z with ⟨u,eq,h⟩|⟨_,_,_,_,_,eq,_⟩
  · obtain rfl := Name.init.inj (eq.symm.trans hz)
    exact ⟨z,h⟩
  · cases eq.symm.trans hz

theorem state_baseline (exec : S.prog.Executes H.runs H.X)
    (ready : ∀ j < n, Ready H.X j) (loc : ∃ b < 2^20, l = (none,.heap 0 b)) :
    ∃ z, H.X.Writes z ∧ H.X.In z l ∧ ¬Store H.X n z l ∧
      (∀ i, (H.X.fp z)[i]? = some l → (H.X.wv z).part 8 i = some 0) ∧
      (H.X.IsInit z ∨ ∃ j < n, Store H.X j z l) ∧
      ∀ w, H.X.Writes w → H.X.In w l → w ≠ z →
        H.X.co w z ∨ ∃ j ≥ n, Store H.X j w l := by
  classical
  let A := (Finset.range n).filter (fun j => ∃ z, Store H.X j z l)
  have member {j} : j ∈ A ↔ j < n ∧ ∃ z, Store H.X j z l := by
    simp only [A,Finset.mem_filter,Finset.mem_range]
  by_cases h : A.Nonempty
  · obtain ⟨j,hj,greatest⟩ := A.exists_max_image id h
    obtain ⟨lt,touch⟩ := member.mp hj
    obtain ⟨b,hb,rfl⟩ := loc
    obtain ⟨z,hz,last,zero⟩ := (ready j lt b hb).resolve_left (not_not.mpr touch)
    refine ⟨z,hz.1,hz.2.1,?_,zero,.inr ⟨j,lt,hz⟩,?_⟩
    · rintro ⟨_,_,u,hu,eq⟩
      obtain ⟨_,_,v,hv,eq'⟩ := hz
      obtain rfl := Option.some.inj (hu.symm.trans hv)
      exact lt.ne (eq'.symm.trans eq)
    intro w hw hl ne
    by_cases hi : H.X.IsInit w
    · exact .inl (H.ok.wf.co_init _ _ hi hz.1 ⟨_,hl,hz.2.1⟩ ne)
    obtain ⟨i,store⟩ := H.launch_of_write hw hl hi
    rcases lt_or_ge i n with before|later
    · left
      have le : i ≤ j := greatest i (member.mpr ⟨before,w,store⟩)
      rcases le.eq_or_lt with rfl|prior
      · exact (last w store).resolve_left ne
      obtain ⟨wz,lz,t,ht,launch⟩ := hz
      rw [H.launch] at launch
      have hs : H.X.space (none,.heap 0 b) ≠ .res := by rw [H.heap_global]; decide
      have order := H.ordered_store store ht (.inr wz) lz hs (prior.trans_eq launch.symm)
      exact H.ok.co_of_cause hw wz ⟨_,hl,lz⟩ ne order.2
    · exact .inr ⟨i,later,store⟩
  · obtain ⟨z,hz⟩ := H.initial_at exec l
    have wz : H.X.Writes z := by simp [Writes,hz]
    have lz : H.X.In z l := by simp [In,fp,hz]
    refine ⟨z,wz,lz,?_,?_,.inl ⟨_,_,hz⟩,?_⟩
    · rintro ⟨_,_,_,ht,_⟩
      simp [thOf,hz] at ht
    · obtain ⟨b,hb,rfl⟩ := loc
      intro i _
      rw [wv,hz,H.contract.init_state hb]
      simp [Val.part,bits]
    intro w hw hl ne
    by_cases hi : H.X.IsInit w
    · exact .inl (H.ok.wf.co_init _ _ hi wz ⟨_,hl,lz⟩ ne)
    obtain ⟨i,store⟩ := H.launch_of_write hw hl hi
    exact .inr ⟨i,le_of_not_gt (fun lt => h ⟨i,member.mpr ⟨lt,w,store⟩⟩),store⟩

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.state_baseline
