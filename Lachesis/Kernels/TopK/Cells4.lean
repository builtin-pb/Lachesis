import Kernels.TopK.Cells3

/-! # The memory after a phase: an mbarrier's arrival, and all together -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

section
variable {c : Fin k.nctas} {H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r} {es : Nat → List Eff} {xs : Nat → Nat → List Eff} {fin : Fp → Nat} (F : H.Whole es xs fin)
include F

/-- A mover of an own access, by its event. -/
theorem Hyp.Whole.exp_ev {q : Nat} (hq : q < 1024) {fp : Fp} {tx : Nat} (hy : .exp fp tx ∈ es q) {l : Loc} (hl : l ∈ fp) (hB : IsB l) : ∃ i a v, i < n (th H.ru.world.set c q) ∧ rnd (runs (th H.ru.world.set c q)) i = b ∧ cr (runs (th H.ru.world.set c q)) i = σ ∧ cc (runs (th H.ru.world.set c q)) i = 2 * σ ∧
    G.ev a = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .cta) (.mb 1 (tx : Int)) (some .ret) v⟩) ∧ ∃ y ∈ xs q i, Held M y ∧ ∃ tx', y = .exp fp tx' := by
  obtain ⟨hb, j, hL, -⟩ := F.logs q hq
  obtain ⟨i, e, hi, g1, g2, g3, hm⟩ := H.real hL hb hy hl
  cases hm with
  | @exp _ v _ he _ =>
    have hel : G.In e l := by simp [Exec.In, Exec.fp, he, Ev.fp, hl]
    obtain ⟨y, hy1, hm1, -⟩ := H.mover F.tells hB hq hi g1 g2 (.inl ⟨_, _, he⟩) hel (by simp [Exec.Writes, Exec.acc?, he, Op.writes])
    refine ⟨i, e, v, hi, g1, g2, g3, he, y, hy1, ((F.tells q hq).mem i y hy1).2, ?_⟩
    cases hm1 with
    | exp he' _ => rw [he] at he'; simp at he'; obtain ⟨rfl, h, -⟩ := he'; exact ⟨_, rfl⟩
    | put he' | mbI he' => rw [he] at he'; simp at he'
    | tick he' => rw [he] at he'; simp [atomOp] at he'
    | cp _ he' | sg _ he' => rw [he] at he'; cases he'

/-- **An mbarrier whose one arrival came**, with the copy it is told of. -/
theorem Hyp.Whole.arm {l : Loc} {fp : Fp} {tx t : Nat} (hM : M l = .mb fp 1) (hl : l ∈ fp) (ht : t < 1024) (he : .exp fp tx ∈ es t)
    (hc : tx = 0 ∧ (∀ t' < 1024, ∀ s dst, .cpy s dst fp ∉ es t') ∨ ∃ s dst, .cpy s dst fp ∈ es t ∧ tx = dst.length) : CellOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c l (.armed fp) := by
  have W := H.ru.world
  have hcell := H.mem l
  rw [hM] at hcell
  obtain ⟨cnt, w0, -, hcnt, hb0, hold⟩ := hcell
  have hBf : ∀ l' ∈ fp, IsB l' := by obtain ⟨_, _, h⟩ := hb0.ev; exact W.fresh_isB h
  obtain ⟨i, a, v, hi, g1, g2, g3, hev, y, hy, hh, tx', rfl⟩ := F.exp_ev ht he hl (hBf l hl)
  have hMf : ∀ l' ∈ fp, M l' = .mb fp 1 := hh
  obtain ⟨t0, i0, he0⟩ := hb0.ev
  have hw0i : ¬G.IsInit w0 := not_init_own he0
  have hearly : ¬(σ = 0 ∧ b = 0) := by
    rintro ⟨hσ, hb⟩
    rcases hb0.past with h | ⟨_, _, -, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact hw0i h
    · omega
    · omega
  have haw : G.Writes a := by simp [Exec.Writes, Exec.acc?, hev, Op.writes]
  have haO : Of G a (th H.ru.world.set c t) i := .inl ⟨_, _, hev⟩
  have hlat : Later runs G c b σ a := .mk hev rfl g1.ge g2.ge
  -- what the phase does at the mbarrier
  have writes {l' : Loc} (hl' : l' ∈ fp) {w' : E} (h1 : G.Writes w') (h2 : G.In w' l') (hw : UpTo runs G n c b σ w') : G.IsInit w' ∨ w' = w0 ∨ w' = a ∨
      ∃ s dst i', .cpy s dst fp ∈ es t ∧ .cpy s dst fp ∈ xs t i' ∧ Mover G (th H.ru.world.set c t) i' w' l' (.cpy s dst fp) ∧ l' ∉ dst := by
    rcases hw with hw | hw
    · exact (hold l' hl' w' hw h1 h2).imp_right .inl
    right; right
    obtain ⟨q2, hq2, i2, hi2, k3, k4, y2, hy2, hye2, hh2, hm2⟩ := F.write' (hBf l' hl') h1 h2 hw
    rcases (F.at_mb hb0 hl' hq2 hye2 hh2 hm2.locs).1 with ⟨tx2, rfl⟩ | ⟨s, dst, rfl, hnd⟩
    · left
      have nd : ¬Disj fp fp := fun h => h l hl hl
      obtain ⟨hqq, hii⟩ := F.unique ht hq2 hy hy2 nd nd nd
      subst hqq; subst hii
      obtain ⟨_, _, hev2⟩ := hm2.own nofun
      obtain ⟨_, p, r0, h0, -, hr, hx, hd⟩ := W.own hev
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      obtain ⟨_, p2, r2, h02, -, hr2, hx2, -⟩ := W.own hev2
      obtain ⟨-, rfl⟩ := Prod.mk.inj h02
      obtain rfl := Option.some.inj (hr.symm.trans hr2)
      have one {p y} (h : (r0.own[0]?).bind (·[p]?) = some y) : p = 0 := by
        rcases (F.tells t ht).recs i r0 hi g1 g2 hr with hqu | ⟨a', ans, hd', ha' | ⟨hx', -⟩⟩
        · exact ((W.quiet_at (l := l) hr hqu haO (by simp [Exec.In, Exec.fp, hev, Ev.fp, hl])).2.1 haw).elim
        · exact (W.sync_at (l := l) hr hd' ha' haO (by simp [Exec.In, Exec.fp, hev, Ev.fp, hl]) (hBf l hl)).elim
        · generalize xs t i = ys at hx' hy
          cases hx' with
          | expect => cases hd' with
            | expect => rcases p with _ | p
                        · rfl
                        · simp at h
            | expectNot => rcases p with _ | p
                           · rfl
                           · simp [failRec] at h
          | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hy; cases h
          | ld | coll | pick | mapa => cases hy
          | _ => simp at hy
      obtain rfl := one hx2
      obtain rfl := one hx
      exact W.place (by simpa [ownAt, hr] using hx2) (fun p y h => one (by simpa [ownAt, hr] using h)) hev2 hev
    · right
      have hq2' : q2 = t := by
        by_contra hne
        have := F.good.fits.1 t ht q2 hq2 (Ne.symm hne) _ ((F.tells t ht).mem i _ hy).1 _ hye2
        exact this l' hl' (List.mem_append.2 (.inr hl'))
      subst hq2'
      exact ⟨s, dst, i2, hye2, hy2, hm2, hnd⟩
  refine ⟨cnt, w0, a, hl, ⟨⟨.inl hb0.past, hb0.ev, fun e he => hb0.later e he.later⟩, hcnt, fun w' l' hrf => ?_, _, i, v, tx, hev, .inr ⟨_, i, rfl, haO, hi, g1, g2⟩, H.then hev g1 g3, W.up.own_cta hev, hb0.later a hlat, ?_⟩⟩
  · have hl' : l' ∈ fp := by have := (W.adm.wf.rf_wf w' l' a hrf).2.2.2; simpa [Exec.In, Exec.fp, hev, Ev.fp] using this
    rcases source H.ru hev (by decide) rfl g1 g3 (F.exps t ht fp tx he l' hl' (hBf l' hl')) (fun h h' => (hearly ⟨h, h'⟩).elim) hrf with h | ⟨t', i', hw, hc', k1, k2⟩
    · exact .inl h
    · exact .inr ⟨t', i', hc', hw.of.1, hw.of.2, k1, k2⟩
  · rcases hc with ⟨rfl, hno⟩ | ⟨s, dst, hcp, rfl⟩
    · refine .inl ⟨rfl, fun l' hl' w' hw' h1 h2 => ?_⟩
      rcases writes hl' h1 h2 hw' with h | h | h | ⟨s, dst, _, h, _⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact (hno t ht s dst h).elim
    · obtain ⟨i2, j, rd, cp, sg, v1, v2, hi2, k1, k2, k3, e1, e2, e3, e4, e5, hBd, hBm, hl1, hl2, -⟩ := F.copy ht hcp
      have hsO : Of G sg (th H.ru.world.set c t) i2 := .inr ⟨j, _, _, _, e4, e1⟩
      have hsw := (sig_facts e4).1
      have hsf := (sig_facts e4).2.2.1
      have hslf : G.In sg l := by rw [Exec.In, hsf]; exact hl
      have inph : ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ Of G sg t i ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ := ⟨_, i2, rfl, hsO, hi2, k1, k2⟩
      obtain ⟨t2, i3, hwa⟩ := W.write_at hsw hslf (hBf l hl) (by rintro ⟨_, _, h⟩; rw [e4] at h; cases h)
      obtain ⟨rfl, rfl⟩ := hsO.unique hwa.of.1
      obtain ⟨h6, h7, h8⟩ := H.ru.once hwa (by intro x h; rw [e4] at h; cases h)
      refine .inr ⟨sg, j, v2, i2, by rw [e4], e1, .inr inph, ?_, ?_, by omega, by omega, fun l' hl' w' hw' h1 h2 => ?_⟩
      · -- the signal is in the mbarrier's block
        have : G.thOf sg = some (th H.ru.world.set c t) := by simp [Exec.thOf, e4, e1]
        obtain ⟨_, _, _, _, _, hcta, _, hsp, hhome, _⟩ := id W.up
        simp only [Exec.ctaOf, e4, this, Access.signal]
        cases hf : fp.find? (fun l => G.space l = .shared) with
        | none => simp only [Option.map_none, Option.getD_none, hcta]; rfl
        | some l' => simp only [Option.map_some, Option.getD_some, hhome]; exact (hBm l' (List.mem_of_find?_eq_some hf)).2
      · refine Copy.init_signal he0 e4 rfl ?_
        rcases hb0.past with h | ⟨t', i', hO, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
        · exact (hw0i h).elim
        · obtain ⟨rfl, rfl⟩ := hO.unique (.inl ⟨_, _, he0⟩)
          exact W.base_issue he0 e1 (by decide) (Fin.ext h3) (by omega)
        · omega
      · rcases writes hl' h1 h2 hw' with h | h | h | ⟨s2, dst2, i4, h, hx4, hm4, hnd⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · right; right; right
          -- one copy
          obtain ⟨q5, hq5, i5, hi5, m1, m2, y5, hy5, hye5, hh5, hm5⟩ := F.write' (hBf l hl) hsw hslf inph
          obtain ⟨hq5', hi5'⟩ := hsO.unique hm5.of
          obtain rfl : q5 = t := by
            have := congrArg (fun t : Thread k => t.2.val) hq5'
            simpa only [th_val _ ht, th_val _ hq5] using this.symm
          subst hi5'
          rcases (F.at_mb hb0 hl hq5 hye5 hh5 hm5.locs).1 with ⟨tx5, rfl⟩ | ⟨s5, dst5, rfl, hnd5⟩
          · cases hm5 with | exp h' _ => rw [e4] at h'; cases h'
          have nd : ¬Disj (dst5 ++ fp) (dst2 ++ fp) := fun h => h l (List.mem_append.2 (.inr hl)) (List.mem_append.2 (.inr hl))
          have nd' : ¬Disj (dst2 ++ fp) (dst5 ++ fp) := fun h => h l (List.mem_append.2 (.inr hl)) (List.mem_append.2 (.inr hl))
          obtain ⟨-, hii⟩ := F.unique hq5 hq5 hy5 hx4 nd nd nd'
          subst hii
          cases hm4 with
          | cp _ _ h => exact (hnd h).elim
          | @sg _ _ _ j' _ hj' he' _ =>
            obtain rfl : j' = j := W.issue_one e1 hj' he'
            rcases e5 w' _ he' with rfl | rfl | rfl
            · rw [he'] at e2; simp [Access.signal] at e2
            · rw [he'] at e3; simp [Access.signal] at e3
            · rfl

/-- **The memory after a phase.** -/
theorem Hyp.Whole.mem {M' : Mem} (hN : Next M es fin M') : MemOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c M' := by
  intro l
  have W := H.ru.world
  have hB {q : Nat} (hq : q < 1024) {y : Eff} (hy : y ∈ es q) {l : Loc} (hl : l ∈ y.locs) : IsB l := by
    obtain ⟨-, j, hL, -⟩ := F.logs q hq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := hL.of_mem hy
    cases y with
    | put fp v => exact (H.mem.clean ((F.good.plain q hq fp v hy).1 l hl)).1
    | tick fp op a x => obtain ⟨v, hv⟩ := hh; obtain ⟨b, hb⟩ := word_num hv l hl; exact (H.mem.clean (by rw [hb]; trivial)).1
    | mbI fp m => exact (H.mem.clean (hh l hl)).1
    | exp fp tx =>
      have := H.mem l; rw [hh l hl] at this
      obtain ⟨_, _, hlf, -, hb0, -⟩ := this
      obtain ⟨_, _, h⟩ := hb0.ev; exact W.fresh_isB h l hlf
    | cpy ls ld mb =>
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := F.copy hq hy
      rcases List.mem_append.1 hl with hl | hl
      · exact h1 l hl
      · exact (h2 l hl).1
    | pol fp => cases hl
  generalize hM' : M' l = z
  have h := hN l
  rw [hM'] at h
  cases h with
  | obj => trivial
  | same h => exact F.same h
  | any hp h =>
    obtain ⟨hB, hC⟩ := H.mem.clean hp
    exact ⟨hB, F.clean hB hC fun q hq y hy hl => h q hq y hy hl⟩
  | put hW h => 
    have hBl : IsB l := by obtain ⟨q, hq, y, hy, hl⟩ := hW; exact hB hq hy hl
    exact F.put hW h hBl
  | tick hW hu h =>
    have hBl : IsB l := by obtain ⟨q, hq, y, hy, hl⟩ := hW; exact hB hq hy hl
    exact F.tick hW hu h hBl
  | got h hp ht hm => exact F.got h hp ht hm
  | copied ht hc hi hs hb h => exact F.copied ht hc hi hs hb h
  | mbar hW h =>
    refine F.mbar hW h fun l' hl' => ?_
    obtain ⟨q, hq, y, hy, hl⟩ := hW
    obtain rfl := h q hq y hy hl
    exact hB hq hy hl'
  | arm hm hl ht he hc => exact F.arm hm hl ht he hc
end
end Lachesis.TopK
