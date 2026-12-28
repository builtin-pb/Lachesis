import Kernels.FA4SplitContext.PrepareLocal
import Kernels.DeepSeekRouter.Readback

/-! # The writes of the leader form a two-element coherence chain -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j m n pc k : Nat} {d e : H.E}
  {v : Val} {z : State} {l : Option Nat × Loc}
  {x : Entry (Option Nat × Loc)} {P : OpenPath H t z}

theorem Marks.same (h : Marks P i x) (g : Marks P j x) : i = j :=
  le_antisymm (Nat.le_of_not_lt fun lt =>
    (Nat.lt_irrefl _ ((g.pc h (open_order ..)).mp lt)))
    (Nat.le_of_not_lt fun lt => (Nat.lt_irrefl _ ((h.pc g (open_order ..)).mp lt)))

private theorem two (F : Frame H) (ht : t.1.val = 0) (lead : tid t = 0)
    (P : OpenPath H t z)
    (before : Marks P j (write 22 scratch 0)) (after : Marks P i (anyTotal scratch))
    (hd : H.X.ev d = .own t (t,j) 0 (.acc ⟨scratch,.write .weak 0⟩))
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨scratch,increment n v⟩))
    {w : H.E} (hl : l ∈ scratch) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w l) : w = d ∨ w = e := by
  obtain ⟨u,hu,b,k,op,ev⟩ := writes_word F hl wr ni hit
  have own : tid u = 0 := by
    obtain ⟨_,⟨V⟩⟩ := openPath H hu
    rcases (located F hu V ev).2.2 with ⟨h,_⟩|⟨h,_⟩|⟨_,_,rfl⟩
    · exact h
    · exact h
    · simp [Writes,acc?,ev,Op.writes] at wr
  obtain rfl := single H hu ht (own.trans lead.symm)
  obtain ⟨rfl,hr,h⟩ := located F hu P ev
  rcases h with ⟨_,seen,_⟩|⟨_,seen,_⟩|⟨_,_,rfl⟩
  · obtain rfl := seen.same before
    exact .inl (H.singleton hr ev hd)
  · obtain rfl := seen.same after
    exact .inr (H.singleton hr ev he)
  · simp [Writes,acc?,ev,Op.writes] at wr

theorem prior (F : Frame H) (ht : t.1.val = 0)
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨scratch,increment n v⟩)) :
    ∃ d j, H.X.ev d = .own t (t,j) 0 (.acc ⟨scratch,.write .weak 0⟩) ∧
      d ≠ e ∧ H.X.Cause d e ∧
      ∀ w l, l ∈ scratch → H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → w = d ∨ w = e := by
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  rcases (located F ht P he).2.2 with ⟨_,_,bad⟩|⟨lead,add,_⟩|⟨_,_,bad⟩
  · cases bad
  · obtain ⟨j,lt,reset,r,_,hr,shape,_⟩ := add.prior (open_order ..)
      (from_leader c p lead).1 (by change 22 < 87; decide)
    have step : ownAt H.runs t j 0 0 = some (.acc ⟨scratch,.write .weak 0⟩) := by
      change r = ⟨[[.acc ⟨scratch,.write .weak 0⟩]],[]⟩ at shape
      rw [ownAt,hr,shape]
      rfl
    obtain ⟨d,hd⟩ := H.earlier he (.inl lt) step
    have po := H.po hd he (.inl lt)
    exact ⟨_,_,hd,H.ok.po_ne po,H.ok.po_acc_cause po hd he (by simp [proxy,hd])
      (by simp [proxy,he,increment]) (by simp [address,Ev.fp,hd,he]),
      fun _ _ => two F ht lead P reset add hd he⟩
  · cases bad

theorem scratch_bits (H : History c S p f a) (l) (hl : l ∈ scratch) :
    (H.X.space l).bits = 8 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem reset_value (F : Frame H) (ht : t.1.val = 0)
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨scratch,increment n v⟩)) :
    v = .num 0 := by
  obtain ⟨d,j,hd,ne,cause,only⟩ := prior F ht he
  have wr : H.X.Writes d := by rw [Writes,acc?,hd]; rfl
  have rd : H.X.Reads e := by rw [Reads,acc?,he]; rfl
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,he]; rfl
  rw [← rv]
  apply Router.from_words H.ok rd (scratch_fp he) (scratch_bits H) (by change 0 < 2^32; decide)
  intro w l rf
  obtain ⟨ww,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,scratch_fp he] at hr
  have hd' : H.X.In d l := by rwa [In,scratch_fp hd]
  have ni : ¬H.X.IsInit w := fun init =>
    H.ok.no_read_init rf init wr hd' (not_init_own hd) ne cause
  rcases only w l hr ww ni hw with rfl|rfl
  · exact ⟨scratch_fp hd,by rw [wv,acc?,hd]; rfl⟩
  · exact (H.ok.rf_self rf ni).elim

end Lachesis.FA4SplitContext.Prepare
