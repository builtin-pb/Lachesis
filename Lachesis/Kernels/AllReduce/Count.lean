import Kernels.AllReduce.CountTally

/-! # What a completed count means and what an outstanding one will read

The acquire fence collects all the releases. In a stall where all increments are present and the reset is absent, the last value agrees with the test that allows the loop to finish. -/

namespace Lachesis.AllReduce.History.Counter
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {r j n b : Nat}
variable (B : H.Counter r) {a p f z : H.E}

theorem complete (hp : B.poll j p) : ∀ b < C.rows.getD j 0, ∃ a, B.inc j b a := by
  have h := (B.good.told H.ok H.graph.finite_noninitial (ω := ()) (e := j) hp).1
  intro b hb
  obtain ⟨a,_,ha⟩ := h b hb
  exact ⟨a,ha⟩

theorem value (hp : B.poll j p) : H.X.rv p = .num (C.rows.getD j 0) := by
  obtain ⟨s,sub,hv,_⟩ := (B.good.seen H.ok H.graph.finite_noninitial p).2 () j (.inr (.inl hp))
  obtain ⟨full,rfl⟩ := B.tight hp sub hv
  have := (B.bounds (.inr (.inl hp))).2
  rwa [B.full_sum full (by omega)] at hv

theorem observed (hp : B.poll j p) (ha : B.inc j b a) : H.X.Obs a p := by
  have h := B.good.told H.ok H.graph.finite_noninitial (ω := ()) (e := j) hp
  exact .inr ⟨h.2 _ (B.mem_add.mpr ⟨b,ha⟩), B.strong (.inl ⟨b,ha⟩) (.inr hp)⟩

theorem add_reset (ha : B.inc j b a) (hz : B.reset j z) : H.X.Cause a z := by
  obtain ⟨p,hp⟩ := B.heard hz
  exact .inr (.inl ⟨p,B.observed hp ha,B.poll_reset hp hz⟩)

/-- The release by the element-wise operation reaches the GPU acquire of the polling thread. -/
theorem acquired {t q k} (hp : B.poll j p) (ha : B.inc j b a)
    (hf : H.X.ev f = .own t q k (.fence (.thread .acquire .gpu))) (po : H.X.po p f) :
    H.X.BaseEdge a f := by
  have eq : H.X.deviceOf p = H.X.deviceOf f := by
    obtain ⟨_,_,_,_,_,_,_,ep,ef,_⟩ := po
    rw [H.own_device ep, H.own_device ef]
  have s : H.X.scope? f = some .gpu := by rw [scope?,hf]
  have nr : ¬H.X.Reads f := by simp [Reads,acc?,hf]
  have wa := B.place (.inl ⟨b,ha⟩)
  have wp := B.place (.inr (.inl hp))
  have same := wa.device.trans (wp.device.symm.trans eq)
  obtain ⟨_,_,_,_,_,_,_,_,ea⟩ := B.adds ha
  obtain ⟨_,_,_,v,_,ep⟩ := B.polls hp
  obtain ⟨_,hw,scope,rel⟩ := B.add_mem ha
  have head : H.X.HeadsAcquire p := by
    simp only [HeadsAcquire,acc?,ep,Option.mem_def,Option.some.injEq,exists_eq_left']
    exact ⟨rfl,fun _ => rfl⟩
  have strong : H.X.MorallyStrong a f := by
    refine ⟨.inr ⟨by simpa only [ScopeIncludes,scope] using same,
      by simpa only [ScopeIncludes,s] using same.symm⟩,?_,?_⟩
    · rw [wa.generic,proxy,hf]
    · intro _ m
      rcases m with hr|hw
      · exact (nr hr).elim
      · simp [Writes,acc?,hf] at hw
  have sync : H.X.Sync a f := by
    refine ⟨.inr ⟨a,p,⟨rel,.inl rfl⟩, B.observed hp ha,head,?_,.inr ⟨?_,po,.inl nr⟩⟩,strong,?_⟩
    · rw [acq,hf]; rfl
    · rw [Exec.strong,(B.poll_mem hp).2.2.1]; rfl
    · rintro rfl; rw [hf] at ea; cases ea
  exact sync.edge (by simp [IsRestrictedFence,ea]) (by simp [IsRestrictedFence,hf])

/-- At a pending poll, the last write suffices. The pending read need not be among the admitted events. -/
theorem ready (row : C.rows[j]? = some n) (all : ∀ b < n, ∃ a, B.inc j b a)
    (pending : ¬∃ z, B.reset j z) {v : Val}
    (hv : H.X.Returns (fun w l => l ∈ globalBytes (8+r) 32 4 ∧ H.X.Writes w ∧ H.X.In w l ∧
      ∀ w', H.X.Writes w' → H.X.In w' l → ¬H.X.co w w') (globalBytes (8+r) 32 4) v) :
    v = .num n := by
  obtain ⟨lo,hi⟩ := H.contract.rows _ (List.mem_of_getElem? row)
  have size : C.rows.getD j 0 = n := by simp [row]
  obtain ⟨a,ha⟩ := all 0 (by omega)
  have ne : (B.tally.add () j).Nonempty := ⟨a,B.mem_add.mpr ⟨0,ha⟩⟩
  have full : B.full () j (B.tally.add () j) := by
    intro b hb
    obtain ⟨x,h⟩ := all b (size ▸ hb)
    exact ⟨x,B.mem_add.mpr ⟨b,h⟩,h⟩
  have latest : ∀ m x, B.tally.Use () m x → H.X.Writes x → m ≤ 2*j := by
    intro m x hx _
    obtain ⟨tx,h⟩ := B.use hx
    have : m/2 ≤ j := Nat.le_of_not_lt fun lt => pending (B.prior_reset tx lt)
    rcases h with ⟨_,_⟩ | ⟨_,hz⟩
    · omega
    · by_contra! lt
      rw [show m/2 = j by omega] at hz
      exact pending ⟨_,hz⟩
  rw [B.good.final H.ok H.graph.finite_noninitial ne latest hv, B.full_sum full (by omega), size]

end Lachesis.AllReduce.History.Counter

#print axioms Lachesis.AllReduce.History.Counter.acquired
#print axioms Lachesis.AllReduce.History.Counter.ready
