import Kernels.TopK.Cells

/-! # The memory after a phase: the bytes it did not reach, copies and mbarriers -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

section
variable {c : Fin k.nctas} {H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r} {es : Nat → List Eff} {xs : Nat → Nat → List Eff} {fin : Fp → Nat} (F : H.Whole es xs fin)
include F

theorem Hyp.Whole.none {l : Loc} (hB : IsB l) (h : ¬Wrote es l) {w : E} (h1 : G.Writes w) (h2 : G.In w l) (hw : UpTo runs G n c b σ w) : Past runs G c b σ w := by
  rcases hw with hw | hw
  · exact hw
  · obtain ⟨q, hq, i, hi, g1, g2, g3, y, hy, hh, hm⟩ := F.write hB h1 h2 hw
    exact (h ⟨q, hq, y, hy, hm.locs⟩).elim

/-- What a phase does at a byte of an mbarrier that stands begun is of that mbarrier. -/
theorem Hyp.Whole.at_mb {l : Loc} {fp : Fp} {cnt : MbCount} {w0 : E} (hb0 : Begun G (Past runs G c b σ) (Later runs G c b σ) fp cnt w0) (hl : l ∈ fp) {q : Nat} (hq : q < 1024) {y : Eff} (hy : y ∈ es q) (hh : Held M y) (hly : l ∈ y.locs) :
    ((∃ tx, y = .exp fp tx) ∨ ∃ s dst, y = .cpy s dst fp ∧ l ∉ dst) ∧ M l = .mb fp 1 := by
  obtain ⟨t0, i0, he0⟩ := hb0.ev
  have hw0 : G.Writes w0 := by simp [Exec.Writes, Exec.acc?, he0, Op.writes]
  have hl0 : G.In w0 l := by simp [Exec.In, Exec.fp, he0, Ev.fp, hl]
  have hi0 : ¬G.IsInit w0 := not_init_own he0
  have noplain (hp : (M l).plain) : False := by
    have hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l := (H.mem.clean hp).2
    have := (hC w0 hb0.past hw0 hl0).1
    simp [Exec.wv, he0, Exec.acc?, Val.obj] at this
  have same {fp' : Fp} (hM : M l = .mb fp' 1) : fp' = fp := by
    have := H.mem l; rw [hM] at this
    obtain ⟨cnt', w1, hl1, -, hb1, h⟩ := this
    rcases h l hl1 w0 hb0.past hw0 hl0 with h | rfl
    · exact (hi0 h).elim
    · obtain ⟨_, _, he1⟩ := hb1.ev; rw [he0] at he1; simp at he1; exact he1.2.2.1.symm
  cases y with
  | put fp' v => exact (noplain ((F.good.plain q hq fp' v hy).1 l hly)).elim
  | tick fp' op a x => obtain ⟨v, hv⟩ := hh; obtain ⟨b, hb⟩ := word_num hv l hly; exact (noplain (by rw [hb]; trivial)).elim
  | mbI fp' m => exact (noplain (hh l hly)).elim
  | exp fp' tx => have hM := hh l hly; obtain rfl := same hM; exact ⟨.inl ⟨tx, rfl⟩, hM⟩
  | cpy s dst mb =>
    have hnd : l ∉ dst := fun h => noplain (hh.1 l h)
    have hM := hh.2.1 l ((List.mem_append.1 hly).resolve_left hnd)
    obtain rfl := same hM; exact ⟨.inr ⟨s, dst, rfl, hnd⟩, hM⟩
  | pol fp' => cases hly

/-- **A byte that the phase did not reach.** -/
theorem Hyp.Whole.same {l : Loc} (h : ¬Wrote es l) : CellOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c l (M l) := by
  have hcell := H.mem l
  have up {w : E} (hw : Past runs G c b σ w) : UpTo runs G n c b σ w := .inl hw
  have clean (hB : IsB l) (hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l) : Clean G (UpTo runs G n c b σ) (Aft runs G c b σ) l := fun w hw h1 h2 => F.old_later hC (F.none hB h h1 h2 hw) h1 h2
  -- nothing of the phase is at an mbarrier's bytes, where one of them is not reached
  have mbn {fp : Fp} {cnt w0} (hb0 : Begun G (Past runs G c b σ) (Later runs G c b σ) fp cnt w0) (hl : l ∈ fp) (hBf : ∀ l' ∈ fp, IsB l') {l' : Loc} (hl' : l' ∈ fp) {w : E} (h1 : G.Writes w) (h2 : G.In w l') (hw : UpTo runs G n c b σ w) : Past runs G c b σ w := by
    rcases hw with hw | hw
    · exact hw
    · obtain ⟨q, hq, i, hi, g1, g2, g3, y, hy, hh, hm⟩ := F.write (hBf l' hl') h1 h2 hw
      exfalso
      rcases (F.at_mb hb0 hl' hq hy hh hm.locs).1 with ⟨tx, rfl⟩ | ⟨s, dst, rfl, -⟩
      · exact h ⟨q, hq, _, hy, hl⟩
      · exact h ⟨q, hq, _, hy, List.mem_append.2 (.inr hl)⟩
  have hBf {fp : Fp} {cnt w0} (hb0 : Begun G (Past runs G c b σ) (Later runs G c b σ) fp cnt w0) : ∀ l' ∈ fp, IsB l' := by
    obtain ⟨t0, i0, he0⟩ := hb0.ev
    exact H.ru.world.fresh_isB he0
  cases hM : M l with
  | obj => trivial
  | any =>
    rw [hM] at hcell
    exact ⟨hcell.1, clean hcell.1 hcell.2⟩
  | num z =>
    rw [hM] at hcell
    obtain ⟨hC, hB, w, h1, h2, h3, h4, h5⟩ := hcell
    exact ⟨clean hB hC, hB, w, up h1, h2, h3, h4, fun w' g1 g2 g3 => h5 w' (F.none hB h g2 g3 g1) g2 g3⟩
  | mb fp m =>
    rw [hM] at hcell
    obtain ⟨cnt, w0, hl, hm, hb0, h1⟩ := hcell
    exact ⟨cnt, w0, hl, hm, ⟨up hb0.past, hb0.ev, fun e he => hb0.later e he.later⟩, fun l' hl' w' g1 g2 g3 => h1 l' hl' w' (mbn hb0 hl (hBf hb0) hl' g2 g3 g1) g2 g3⟩
  | armed fp =>
    rw [hM] at hcell
    obtain ⟨cnt, w0, a, hl, hA⟩ := hcell
    have hb0 := hA.toBegun
    refine ⟨cnt, w0, a, hl, ⟨⟨up hb0.past, hb0.ev, fun e he => hb0.later e he.later⟩, hA.one, fun w' l hrf => up (hA.src w' l hrf), ?_⟩⟩
    obtain ⟨t, i, v, tx, h1, h2, h3, h4, h5, h6⟩ := hA.arr
    refine ⟨t, i, v, tx, h1, up h2, fun e he => h3 e he.later, h4, h5, ?_⟩
    rcases h6 with ⟨h6, h7⟩ | ⟨s, j, v', ij, g1, g2, g3, g4, g5, g6, g7, h7⟩
    · exact .inl ⟨h6, fun l' hl' w' k1 k2 k3 => h7 l' hl' w' (mbn hb0 hl (hBf hb0) hl' k2 k3 k1) k2 k3⟩
    · exact .inr ⟨s, j, v', ij, g1, g2, up g3, g4, g5, g6, g7, fun l' hl' w' k1 k2 k3 => h7 l' hl' w' (mbn hb0 hl (hBf hb0) hl' k2 k3 k1) k2 k3⟩
  | pend mb z =>
    rw [hM] at hcell
    obtain ⟨hB, w, s, j, t, i, v, tx, rd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcell
    exact ⟨hB, w, s, j, t, i, v, tx, rd, up h1, up h2, h3, h4, h5, h6, h7, h8, fun w' g1 g2 g3 => (h9 w' (F.none hB h g2 g3 g1) g2 g3).imp_right fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.imp_right fun h e he => h e he.later⟩⟩
end
end Lachesis.TopK
