import Kernels.TopK.After

/-! # The memory after a phase -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- A copy of the phase brings the number `z` to `fp`. -/
def Brings (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (c b σ : Nat) (fp : Fp) (z : Nat) : Prop :=
  ∃ (t : Thread k) (i : Nat) (j cp rd : E), t.1.val = c ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ ∧ G.ev j = .own t (t, i) 0 (.issue .bulkMb) ∧ G.ev cp = .unit j ⟨fp, .copy rd⟩ ∧ G.wv cp = .num z

/-- No word that an atomic changes is as long as what a copy brings, so one function tells of both. -/
theorem brings_fin (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (c b σ : Nat) (fin : Fp → Nat) :
    ∃ fin' : Fp → Nat, (∀ fp, fp.length = 4 → fin' fp = fin fp) ∧ ∀ fp z, fp.length ≠ 4 → Brings runs G n c b σ fp z → Brings runs G n c b σ fp (fin' fp) := by
  refine ⟨fun fp => if fp.length = 4 then fin fp else if h : ∃ z, Brings runs G n c b σ fp z then h.choose else 0, fun fp h => by simp [h], fun fp z h hz => ?_⟩
  have h' : ∃ z, Brings runs G n c b σ fp z := ⟨z, hz⟩
  beta_reduce; rw [if_neg h, dif_pos h']; exact h'.choose_spec

/-- **A phase that all threads have ended**: what its logs `es` are, `xs q i` the part of record `i`, and where they leave the words that atomics changed and what its copies bring. -/
structure Hyp.Whole {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (es : Nat → List Eff) (xs : Nat → Nat → List Eff) (fin : Fp → Nat) : Prop where
  good : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es
  tells : ∀ q < 1024, H.Tells es q (xs q)
  logs : ∀ q < 1024, rnd (runs (th H.ru.world.set c q)) (I (th H.ru.world.set c q)) = b ∧ ∃ j, Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q)) (th H.ru.world.set c q) (I (th H.ru.world.set c q)) (2 * σ) j (es q) ∧ PolOK runs G c b σ (th H.ru.world.set c q) j (es q)
  last : ∀ fp v0, fp.length = 4 → M.word [] fp = some v0 → ∃ Sx : Finset E, (∀ e, e ∈ Sx ↔ AtomAt runs G n c b σ fp e) ∧ (Sx.Nonempty → ∃ p ∈ Sx, (∀ b ∈ Sx, b ≠ p → G.co b p) ∧ G.wv p = .num (fin fp))
  brings : ∀ fp z, fp.length ≠ 4 → Brings runs G n c b σ fp z → Brings runs G n c b σ fp (fin fp)
  begun : ∀ q < 1024, ∀ fp m, .mbI fp m ∈ es q → σ = 0 ∧ b = 0
  exps : ∀ q < 1024, ∀ fp tx, .exp fp tx ∈ es q → ∀ l ∈ fp, IsB l → Open k d runs G n Gx D c b σ l
  tidy : Tidy k runs G n Inp D c b σ

section
variable {c : Fin k.nctas} {H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r} {es : Nat → List Eff} {xs : Nat → Nat → List Eff} {fin : Fp → Nat} (F : H.Whole es xs fin)
include F

/-- A write of the phase, and the effect that tells of it. -/
theorem Hyp.Whole.write {w : E} {l : Loc} (hB : IsB l) (hw : G.Writes w) (hl : G.In w l) (h : ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ Of G w t i ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ) :
    ∃ q < 1024, ∃ i, i < n (th H.ru.world.set c q) ∧ rnd (runs (th H.ru.world.set c q)) i = b ∧ cr (runs (th H.ru.world.set c q)) i = σ ∧ cc (runs (th H.ru.world.set c q)) i = 2 * σ ∧ ∃ y ∈ es q, Held M y ∧ Mover G (th H.ru.world.set c q) i w l y := by
  obtain ⟨t, i, hc, hO, hi, h1, h2⟩ := h
  obtain ⟨q, hq, rfl⟩ : ∃ q < 1024, t = th H.ru.world.set c q := ⟨_, H.ru.world.set.tid t, th_of H.ru.world.set hc⟩
  obtain ⟨y, hy, hm, hcc⟩ := H.mover F.tells hB hq hi h1 h2 hO hl hw
  obtain ⟨g1, g2⟩ := (F.tells q hq).mem i y hy
  exact ⟨q, hq, i, hi, h1, h2, hcc, y, g1, g2, hm⟩

theorem Hyp.Whole.old_later {l : Loc} (hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l) {w : E} (h1 : Past runs G c b σ w) (h2 : G.Writes w) (h3 : G.In w l) : (G.wv w).obj = false ∧ (G.IsInit w ∨ ∀ e, Aft runs G c b σ e → G.Cause w e) :=
  ⟨(hC w h1 h2 h3).1, (hC w h1 h2 h3).2.imp_right fun h e he => h e he.later⟩

/-- A write of the phase in the set of its events up to the end. -/
theorem Hyp.Whole.upto {q i : Nat} (hq : q < 1024) {e : E} {l : Loc} {y : Eff} (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b) (h2 : cr (runs (th H.ru.world.set c q)) i = σ) (hm : Mover G (th H.ru.world.set c q) i e l y) : UpTo runs G n c b σ e :=
  .inr ⟨_, i, rfl, hm.of, hi, h1, h2⟩

omit F in
theorem last_in (W : World k d T0 runs G n) {l : Loc} {Q : E → Prop} (hQ : ∀ e, Q e → (∃ t q k' x, G.ev e = .own t q k' x) ∧ G.Writes e ∧ G.In e l) (hne : ∃ e, Q e) : ∃ p, Q p ∧ ∀ e, Q e → e = p ∨ G.co e p := by
  obtain ⟨O, hO⟩ : ∃ O : Finset E, ∀ e, e ∈ O ↔ Q e := ⟨(W.up.finite_own (Q := Q) fun e h => (hQ e h).1).toFinset, fun _ => by simp⟩
  obtain ⟨e0, h0⟩ := hne
  obtain ⟨p, hp, hmax⟩ := O.exists_max_image (fun a => (O.filter (G.co · a)).card) ⟨e0, (hO _).2 h0⟩
  have hQp := (hO p).1 hp
  refine ⟨p, hQp, fun e he => ?_⟩
  by_cases hep : e = p
  · exact .inl hep
  right
  refine (W.adm.wf.co_total e p (hQ e he).2.1 (hQ p hQp).2.1 ⟨l, (hQ e he).2.2, (hQ p hQp).2.2⟩ hep).resolve_right fun h => ?_
  refine absurd (Finset.card_lt_card (s := O.filter (G.co · p)) (t := O.filter (G.co · e)) ⟨fun y hy => ?_, fun hs => ?_⟩) (Nat.not_lt.2 (hmax e ((hO e).2 he)))
  · obtain ⟨hy, hyp⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨hy, W.adm.wf.co_trans _ _ _ hyp h ⟨l, (hQ y ((hO y).1 hy)).2.2, (hQ e he).2.2⟩⟩
  · exact W.adm.wf.co_irrefl p (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hp, h⟩))).2

/-- What a store or an atomic leaves is a number, and comes before what follows. -/
theorem Hyp.Whole.data {q i : Nat} {e : E} {l : Loc} {y : Eff} (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b) (h2 : cr (runs (th H.ru.world.set c q)) i = σ) (hcc : cc (runs (th H.ru.world.set c q)) i = 2 * σ)
    (hm : Mover G (th H.ru.world.set c q) i e l y) (hh : Held M y) (hy : (∃ fp v, y = .put fp v) ∨ ∃ fp op a v, y = .tick fp op a v) : (∃ z, G.wv e = .num z) ∧ ∀ f, Aft runs G c b σ f → G.Cause e f := by
  rcases hy with ⟨fp, v, rfl⟩ | ⟨fp, op, a, v, rfl⟩
  · cases hm with | put he _ => exact ⟨⟨v, by simp [Exec.wv, Exec.acc?, he]⟩, H.then he h1 hcc⟩
  · cases hm with | tick he _ => obtain ⟨v0, hv⟩ := hh; exact ⟨(H.atom_num he hi h1 h2 hv).2, H.then he h1 hcc⟩

/-- The writes at a byte that only stores and atomics reached. -/
theorem Hyp.Whole.clean {l : Loc} (hB : IsB l) (hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l) (h : ∀ q < 1024, ∀ y ∈ es q, l ∈ y.locs → (∃ fp v, y = .put fp v) ∨ ∃ fp op a v, y = .tick fp op a v) : Clean G (UpTo runs G n c b σ) (Aft runs G c b σ) l := by
  intro w hw h1 h2
  rcases hw with hw | hw
  · exact F.old_later hC hw h1 h2
  · obtain ⟨q, hq, i, hi, g1, g2, g3, y, hy, hh, hm⟩ := F.write hB h1 h2 hw
    obtain ⟨⟨z, hz⟩, hc⟩ := F.data hi g1 g2 g3 hm hh (h q hq y hy hm.locs)
    exact ⟨by rw [hz]; rfl, .inr hc⟩

/-- An old write comes before one of the phase, in coherence. -/
theorem Hyp.Whole.old_co {l : Loc} (hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l) {w p : E} (hw : Past runs G c b σ w) (h1 : G.Writes w) (h2 : G.In w l) (hp1 : G.Writes p) (hp2 : G.In p l) {q i : Nat} {fp : Fp} {o : Op Empty .thread}
    (hp : G.ev p = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, o⟩)) (g1 : rnd (runs (th H.ru.world.set c q)) i = b) (g2 : cr (runs (th H.ru.world.set c q)) i = σ) : G.co w p := by
  have W := H.ru.world
  have hne : w ≠ p := past_ne hp (fun _ => g1.ge) (fun _ => g2.ge) w hw
  rcases (hC w hw h1 h2).2 with hi | hc
  · exact W.adm.wf.co_init w p hi hp1 ⟨l, h2, hp2⟩ hne
  · exact W.adm.co_of_cause h1 hp1 ⟨l, h2, hp2⟩ hne (hc p (.mk hp rfl g1.ge g2.ge))

/-- **A byte that only stores reached, all of one value.** -/
theorem Hyp.Whole.put {l : Loc} {z : Nat} (hW : Wrote es l) (h : ∀ q < 1024, ∀ y ∈ es q, l ∈ y.locs → ∃ fp v i : _, y = .put fp v ∧ fp[(i : Nat)]? = some l ∧ z = v / 256 ^ i % 256) (hB : IsB l) :
    Clean G (UpTo runs G n c b σ) (Aft runs G c b σ) l ∧ Left G (UpTo runs G n c b σ) l z := by
  have W := H.ru.world
  obtain ⟨q, hq, y, hy, hl⟩ := hW
  obtain ⟨hb, j, hL, -⟩ := F.logs q hq
  obtain ⟨i, e, hi, g1, g2, g3, hm⟩ := H.real hL hb hy hl
  have hplain : (M l).plain := by obtain ⟨fp, v, _, rfl, -⟩ := h q hq y hy hl; exact (F.good.plain q hq fp v hy).1 l hl
  have hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l := (H.mem.clean hplain).2
  refine ⟨F.clean hB hC fun q hq y hy hl => by obtain ⟨fp, v, _, rfl, -⟩ := h q hq y hy hl; exact .inl ⟨_, _, rfl⟩, hB, ?_⟩
  -- the phase's writes there
  let Q : E → Prop := fun e => G.Writes e ∧ G.In e l ∧ ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ Of G e t i ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ
  have tell {e : E} (he : Q e) : ∃ q i fp v p, G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, .write .weak v⟩) ∧ fp[(p : Nat)]? = some l ∧ z = v / 256 ^ p % 256 ∧ rnd (runs (th H.ru.world.set c q)) i = b ∧ cr (runs (th H.ru.world.set c q)) i = σ := by
    obtain ⟨q, hq, i, hi, g1, g2, g3, y, hy, hh, hm⟩ := F.write hB he.1 he.2.1 he.2.2
    obtain ⟨fp, v, p, rfl, k1, k2⟩ := h q hq y hy hm.locs
    cases hm with | put he _ => exact ⟨q, i, fp, v, p, he, k1, k2, g1, g2⟩
  obtain ⟨p, hp, hlast⟩ := last_in W (Q := Q) (l := l) (fun e he => by obtain ⟨_, _, _, _, _, h, -⟩ := tell he; exact ⟨⟨_, _, _, _, h⟩, he.1, he.2.1⟩) ⟨e, hm.writes, by have := hm.locs; have := hm.fp (by obtain ⟨_, _, _, rfl, -⟩ := h q hq y hy hl; simp); rw [Exec.In, this]; assumption, _, i, rfl, hm.of, hi, g1, g2⟩
  obtain ⟨q', i', fp, v', u, he, k1, k2, k3, k4⟩ := tell hp
  refine ⟨p, .inr hp.2.2, hp.1, hp.2.1, ⟨u, v', by simpa [Exec.fp, he, Ev.fp] using k1, by simp [Exec.wv, Exec.acc?, he], k2⟩, fun w hw h1 h2 => ?_⟩
  rcases hw with hw | hw
  · exact .inr (F.old_co hC hw h1 h2 hp.1 hp.2.1 he k3 k4)
  · exact hlast w ⟨h1, h2, hw⟩

/-- **A byte of a word that only atomics reached.** -/
theorem Hyp.Whole.tick {l : Loc} {fp : Fp} {u : Nat} (hW : Wrote es l) (hu : fp[u]? = some l) (h : ∀ q < 1024, ∀ y ∈ es q, l ∈ y.locs → ∃ op a v, y = .tick fp op a v) (hB : IsB l) :
    Clean G (UpTo runs G n c b σ) (Aft runs G c b σ) l ∧ Left G (UpTo runs G n c b σ) l (fin fp / 256 ^ u % 256) := by
  have W := H.ru.world
  obtain ⟨q, hq, y, hy, hl⟩ := hW
  obtain ⟨hb, j, hL, -⟩ := F.logs q hq
  obtain ⟨i, e, hi, g1, g2, g3, hm⟩ := H.real hL hb hy hl
  obtain ⟨op, a, v1, rfl⟩ := h q hq y hy hl
  obtain ⟨y', hy', hm', -⟩ := H.mover F.tells hB hq hi g1 g2 hm.of (by have := hm.fp (by simp); rw [Exec.In, this]; exact hl) hm.writes
  have hheld := ((F.tells q hq).mem i y' hy').2
  obtain ⟨op', a', v1', rfl⟩ := h q hq y' ((F.tells q hq).mem i y' hy').1 hm'.locs
  obtain ⟨v0, hv⟩ := hheld
  obtain ⟨z0, hz0⟩ := word_num hv l hl
  have hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l := by have := H.mem l; rw [hz0] at this; exact this.1
  refine ⟨F.clean hB hC fun q hq y hy hl => .inr ⟨fp, h q hq y hy hl⟩, hB, ?_⟩
  have hat : AtomAt runs G n c b σ fp e := by cases hm with | tick he _ => exact (H.atom_num he hi g1 g2 hv).1
  have hlen : fp.length = 4 := by
    obtain ⟨_, _, _, hby, -⟩ := H.atom_rec hat
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hby
    obtain ⟨_, -, hby⟩ := hby
    simpa using (mapM_getElem? hby).1
  obtain ⟨Sx, hS, hlast⟩ := F.last fp v0 hlen hv
  obtain ⟨p, hp, hlast, hval⟩ := hlast ⟨e, (hS e).2 hat⟩
  obtain ⟨t, j', op2, a2, v2, he, hc, k1, k2, k3, -⟩ := (hS p).1 hp
  obtain ⟨q2, hq2, rfl⟩ : ∃ q < 1024, t = th H.ru.world.set c q := ⟨_, H.ru.world.set.tid t, th_of H.ru.world.set hc⟩
  have hpw : G.Writes p := by simp [Exec.Writes, Exec.acc?, he, atomOp, Op.writes]
  have hpf : G.fp p = fp := by simp [Exec.fp, he, Ev.fp]
  refine ⟨p, .inr ⟨_, j', hc, .inl ⟨_, _, he⟩, k3, k1, k2⟩, hpw, by rw [Exec.In, hpf]; exact hl, ⟨u, _, by rw [hpf]; exact hu, hval, rfl⟩, fun w hw h1 h2 => ?_⟩
  rcases hw with hw | hw
  · exact .inr (F.old_co hC hw h1 h2 hpw (by rw [Exec.In, hpf]; exact hl) he k1 k2)
  · obtain ⟨q3, hq3, i3, hi3, r1, r2, r3, y3, hy3, hh3, hm3⟩ := F.write hB h1 h2 hw
    obtain ⟨op3, a3, v3, rfl⟩ := h q3 hq3 y3 hy3 hm3.locs
    have : w ∈ Sx := (hS w).2 (by cases hm3 with | tick he _ => exact (H.atom_num he hi3 r1 r2 hv).1)
    by_cases hwp : w = p
    · exact .inl hwp
    · exact .inr (hlast w this hwp)
end
end Lachesis.TopK
