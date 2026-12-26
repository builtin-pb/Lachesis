import Kernels.TopK.Trans

/-! # What a phase adds to the launch's safety -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- Record `i` of thread `t` is done in phase `b` of step `σ` of block `c`. -/
def InPh (runs : Thread k → List Rec) (n : Thread k → Nat) (c b σ : Nat) (t : Thread k) (i : Nat) : Prop := t.1.val = c ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ

/-- An mbarrier's wait. -/
def IsPol (G : Exec (ids (Thread k) Nat Nat Loc) E) (fp : Fp) (e : E) : Prop := ∃ (t : Thread k) (i k' : Nat) (o : Op Empty .thread), G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ (o = .read (.strong .relaxed .cta) (.test (.parity false)) o.rvd ∨ o = .read (.strong .acquire .cta) (.wait (.parity false)) o.rvd)

/-- An event is well: a parameter's load; of a number, read from numbers; or an mbarrier's, begun before it. -/
inductive Well (G : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) (l : Loc) : Prop
  | par (hl : IsPar l) {t : Thread k} {i k' : Nat} {fp : Fp} {v : Val} (he : G.ev e = .own t (t, i) k' (.acc ⟨fp, .read .weak .ret v⟩))
  | data (ho : G.obj e = false) (hd : ∀ a ∈ G.acc? e, a.2.defined = true) (hs : ∀ w l, G.rf w l e → ∃ z, G.wv w = .num z) (hv : G.Writes e → (G.wv e).obj = false)
  | begun {t : Thread k} {i : Nat} {fp : Fp} {cnt : MbCount} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)) (hl : l ∈ fp)
  | mb {t : Thread k} {i : Nat} {fp : Fp} {cnt : MbCount} {w : E} (hw : G.ev w = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)) (hl : l ∈ fp) (hc : G.Cause w e) (he : IsPol G fp e ∨ cnt.1 = 1 ∧ ∃ tx : Nat, IsExp G fp tx e ∨ IsSig G fp tx e)

/-- **What a phase adds**: `O` holds of all that it changes, `Z` of all that it loads. -/
structure Sound (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Inp : Loc → Prop) (Gx D : Nat → Loc → Prop) (O Z : Loc → Prop) (K c b σ : Nat) : Prop where
  peace : ∀ l, IsB l → ∀ (t t' : Thread k) (i i' : Nat) (e f : E), InPh runs n c b σ t i → Of G e t i → G.In e l → (InPh runs n c b σ t' i' ∨ i' < n t' ∧ Old k runs c b σ t' i') → Of G f t' i' → G.In f l → G.Writes e ∨ G.Writes f → Peace G f e
  own : ∀ (t : Thread k) (i : Nat) (e : E) (l : Loc), InPh runs n c b σ t i → Of G e t i → G.In e l → IsB l → G.Writes e → O l
  reads : ∀ (t : Thread k) (i : Nat) (e : E) (l : Loc), InPh runs n c b σ t i → Of G e t i → G.In e l → IsB l → ¬G.Writes e → (IsPar l ∨ Inp l) ∨ Open k d runs G n Gx D c b σ l ∧ Z l
  recs : ∀ (t : Thread k) (i : Nat) (r : Rec), InPh runs n c b σ t i → (runs t)[i]? = some r → Quiet r ∨ ∃ a ans, Did (env k d t) (mc (runs t) i) (cc (runs t) i) a ans r ∧ (a.meets = 1 ∨ ∃ xs, Effs (env k d t) a ans xs)
  well : ∀ (t : Thread k) (i : Nat) (e : E) (l : Loc), InPh runs n c b σ t i → Of G e t i → G.In e l → IsB l → Well G e l
  /-- An mbarrier is begun in the first phase, before anything else is where copies go. -/
  first : ∀ (t : Thread k) (i : Nat) (e : E) (fp : Fp) (cnt : MbCount), InPh runs n c b σ t i → G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩) → σ = 0 ∧ b = 0
  early : σ = 0 → b = 0 → ∀ (t : Thread k) (i : Nat) (e : E) (l : Loc), InPh runs n c b σ t i → Of G e t i → G.In e l → IsB l → D c l → IsPar l ∨ ∃ fp cnt, G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)
  /-- What is written at an mbarrier's bytes: it itself; or its arrival or a signal, the first since it was begun, and one of each in the phase. -/
  mb : ∀ (t0 : Thread k) (i0 : Nat) (w0 : E) (fp : Fp) (cnt : MbCount), i0 < n t0 → (InPh runs n c b σ t0 i0 ∨ Old k runs c b σ t0 i0) → G.ev w0 = .own t0 (t0, i0) 0 (.acc ⟨fp, .fresh cnt⟩) →
    ∀ (t : Thread k) (i : Nat) (e : E) (l : Loc), InPh runs n c b σ t i → Of G e t i → l ∈ fp → G.In e l → G.Writes e →
      e = w0 ∨ cnt.1 = 1 ∧ (∀ l' ∈ fp, ∀ w', Past runs G c b σ w' → G.Writes w' → G.In w' l' → G.IsInit w' ∨ w' = w0) ∧ ∃ tx : Nat, tx < 2 ^ 20 ∧ (IsExp G fp tx e ∨ IsSig G fp tx e ∧ 0 < tx) ∧
        ∀ (t' : Thread k) (i' : Nat) (e' : E) (l' : Loc), InPh runs n c b σ t' i' → Of G e' t' i' → l' ∈ fp → G.In e' l' → G.Writes e' → (IsExp G fp tx e' ∧ (IsExp G fp tx e → e' = e)) ∨ (IsSig G fp tx e' ∧ (IsSig G fp tx e → e' = e))
  /-- No record past the `K`-th is done in the phase. -/
  few : ∀ (t : Thread k) (i : Nat), InPh runs n c b σ t i → i < (runs t).length → i ≤ K
  even : ∀ (t : Thread k) (i : Nat) (e : E) (l : Loc), InPh runs n c b σ t i → Of G e t i → G.In e l → IsB l → (IsPar l ∨ Inp l) ∧ ¬G.Writes e ∨ (∃ k' fp o, G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ k' < 2 ∧ cc (runs t) i % 2 = 0) ∨ (∃ j a, G.ev e = .unit j a) ∧ G.Writes e

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- What an atomic reads are numbers. -/
theorem Hyp.tick_src {q i : Nat} {e : E} {fp : Fp} {op a v'} (he : G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, atomOp op a v'⟩)) (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b)
    (h2 : cr (runs (th H.ru.world.set c q)) i = σ) (h3 : cc (runs (th H.ru.world.set c q)) i = 2 * σ) {v0 : Nat} (hv : M.word [] fp = some v0) : (∃ z, G.rv e = .num z) ∧ ∀ w l, G.rf w l e → ∃ z, G.wv w = .num z := by
  have W := H.ru.world
  obtain ⟨hat, -⟩ := H.atom_num he hi h1 h2 hv
  obtain ⟨Sx, hS, hl, hsrc⟩ := H.line hv hat
  have hm := (hS e).2 hat
  obtain ⟨z, _, hz, hlt, -⟩ := hl.value W.adm e hm
  refine ⟨⟨z, hz⟩, fun w l hrf => ?_⟩
  rcases hsrc e hm w l hrf with h | h
  · have hlf : l ∈ fp := by have := (W.adm.wf.rf_wf w l e hrf).2.2.2; simpa [Exec.In, Exec.fp, he, Ev.fp] using this
    obtain ⟨y, hy⟩ := word_num hv l hlf
    have hcell := H.mem l
    rw [hy] at hcell
    obtain ⟨_, m, _, hm, _⟩ := past_source W.adm hcell.2 hcell.1 (.mk he rfl h1.ge h2.ge) (past_ne he (fun _ => h1.ge) (fun _ => h2.ge)) hrf h
    exact ⟨m, hm⟩
  · obtain ⟨z', _, hz', hlt', -⟩ := hl.value W.adm w h
    exact ⟨_, (hl.facts h).2.2.2 z' hlt' hz'⟩

/-- What a copy reads are numbers. -/
theorem Hyp.rd_num {es : Nat → List Eff} (hG : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es) {q i : Nat} (hq : q < 1024) {xs : Nat → List Eff} (hxs : H.Tells es q xs) {ls ld mb : Fp} (hx : .cpy ls ld mb ∈ xs i) {e j : E} {v' : Val} (he : G.ev e = .unit j ⟨ls, .read .weak (.feed .src) v'⟩) :
    (∃ z, G.rv e = .num z) ∧ ∀ w l, G.rf w l e → ∃ z, G.wv w = .num z := by
  have W := H.ru.world
  have hrdr : G.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
  have hs : ∀ w l, G.rf w l e → ∃ z, G.wv w = .num z := fun w l' hrf => by
    obtain ⟨hww, -, hwl, hel'⟩ := W.adm.wf.rf_wf w l' e hrf
    have hl' : l' ∈ ls := by simpa [Exec.In, Exec.fp, he] using hel'
    obtain ⟨hye, hyh⟩ := hxs.mem i _ hx
    obtain ⟨z, hz⟩ := hyh.2.2 l' hl'
    have hcell := H.mem l'; rw [hz] at hcell
    obtain ⟨-, hBl, w1, k3, k4, k5, ⟨_, m, _, hm, _⟩, k7⟩ := hcell
    have only {w : E} (h1 : G.Writes w) (h2 : G.In w l') : G.IsInit w := by
      by_contra hn
      obtain ⟨_, _, hwa⟩ := W.write_at h1 h2 hBl hn
      exact (H.ru.inp hwa).1 (hG.src q hq _ _ _ hye l' hl')
    have hwi := only hww hwl
    rcases k7 w (.inl hwi) hww hwl with rfl | hco
    · exact ⟨m, hm⟩
    · exact (W.adm.co_cycle hco (W.adm.wf.co_init w1 w (only k4 k5) hww ⟨l', k5, hwl⟩ (by rintro rfl; exact W.adm.wf.co_irrefl _ hco))).elim
  exact ⟨(W.adm.wf.rv_wf e hrdr).number fun w l h => by obtain ⟨z, hz⟩ := hs w l h; rw [hz]; rfl, hs⟩

theorem Hyp.uniq {es : Nat → List Eff} (hF : Compat es) {xs : Nat → Nat → List Eff} (hxs : ∀ q < 1024, H.Tells es q (xs q)) {q q' i i' : Nat} (hq : q < 1024) (hq' : q' < 1024) {y z : Eff} (hy : y ∈ xs q i) (hz : z ∈ xs q' i') (h1 : ¬Together y z) (h2 : ¬Follow y z) (h3 : ¬Follow z y) : q = q' ∧ i = i' := by
  have T := hxs q hq
  by_cases hqq : q = q'
  · subst hqq
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy i i' with h | h | h
    · exact (h2 (T.follow i i' h y hy z hz)).elim
    · exact h
    · exact (h3 (T.follow i' i h z hz y hy)).elim
  · exact (h1 (hF.1 q hq q' hq' hqq y (T.mem i y hy).1 z ((hxs q' hq').mem i' z hz).1)).elim

/-- A record that begins an mbarrier or arrives at one has one event. -/
theorem Hyp.single {es : Nat → List Eff} {q i : Nat} {xs : Nat → List Eff} (T : H.Tells es q xs) {y : Eff} (hy : y ∈ xs i) (hy' : (∃ fp m, y = .mbI fp m) ∨ ∃ fp tx, y = .exp fp tx) (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b)
    (h2 : cr (runs (th H.ru.world.set c q)) i = σ) {e e' : E} {l : Loc} (hm : Mover G (th H.ru.world.set c q) i e l y) (hB : IsB l) {z : Eff} {l' : Loc} (hz : z ∈ xs i) (hm' : Mover G (th H.ru.world.set c q) i e' l' z) : e' = e := by
  have W := H.ru.world
  obtain ⟨_, _, hev⟩ := hm.own (by rcases hy' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)
  obtain ⟨_, p, r0, h0, -, hr, hx, hd⟩ := W.own hev
  obtain ⟨-, rfl⟩ := Prod.mk.inj h0
  have hel : G.In e l := by
    have := hm.fp (by rcases hy' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp); rw [Exec.In, this]; exact hm.locs
  rcases T.recs i r0 hi h1 h2 hr with hqu | ⟨a, ans, hd, ha | ⟨hx', -⟩⟩
  · exact ((W.quiet_at hr hqu hm.of hel).2.1 hm.writes).elim
  · exact (W.sync_at hr hd ha hm.of hel hB).elim
  generalize xs i = ys at hx' hy hz
  have fin (hown : ∀ {p y}, (r0.own[0]?).bind (·[p]?) = some y → p = 0) (hz' : ∀ a b c, z ≠ .cpy a b c) : e' = e := by
    obtain ⟨_, _, hev2⟩ := hm'.own hz'
    obtain ⟨_, p2, r2, h02, -, hr2, hx2, -⟩ := W.own hev2
    obtain ⟨-, rfl⟩ := Prod.mk.inj h02
    obtain rfl := Option.some.inj (hr.symm.trans hr2)
    obtain rfl := hown hx2
    exact W.place (by simpa [ownAt, hr] using hx2) (fun p y h => hown (by simpa [ownAt, hr] using h)) hev2 hev
  cases hx' with
  | mbInit =>
    refine fin (fun {p y} h => ?_) (by rw [List.mem_singleton.1 hz]; simp)
    cases hd with
    | mbInit => rcases p with _ | p
                · rfl
                · simp at h
    | mbInitNot => rcases p with _ | p
                   · rfl
                   · simp [failRec] at h
  | expect =>
    refine fin (fun {p y} h => ?_) (by rw [List.mem_singleton.1 hz]; simp)
    cases hd with
    | expect => rcases p with _ | p
                · rfl
                · simp at h
    | expectNot => rcases p with _ | p
                   · rfl
                   · simp [failRec] at h
  | st => obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; simp at hy'
  | ld | coll | pick | mapa => cases hy
  | _ => obtain rfl := List.mem_singleton.1 hy; simp at hy'

/-- The effects of a record. -/
theorem Hyp.effs {es : Nat → List Eff} {q i : Nat} {xs : Nat → List Eff} (T : H.Tells es q xs) (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b) (h2 : cr (runs (th H.ru.world.set c q)) i = σ) {e : E} {l : Loc} {y : Eff}
    (hm : Mover G (th H.ru.world.set c q) i e l y) (hB : IsB l) (hel : G.In e l) : ∃ a ans, Effs (env k d (th H.ru.world.set c q)) a ans (xs i) := by
  have W := H.ru.world
  obtain ⟨r0, hr⟩ : ∃ r0, (runs (th H.ru.world.set c q))[i]? = some r0 := by
    rcases hm.of with ⟨_, _, h⟩ | ⟨j, _, _, _, -, h⟩ <;> obtain ⟨_, _, r0, h0, -, hr, -, -⟩ := W.own h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj h0 <;> exact ⟨r0, hr⟩
  rcases T.recs i r0 hi h1 h2 hr with hqu | ⟨a, ans, hd, ha | ⟨hx', -⟩⟩
  · exact ((W.quiet_at hr hqu hm.of hel).2.1 hm.writes).elim
  · exact (W.sync_at hr hd ha hm.of hel hB).elim
  · exact ⟨a, ans, hx'⟩

/-- What the phase does at the bytes of an mbarrier begun before it. -/
theorem Hyp.on_mb {es : Nat → List Eff} (hG : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es) {w0 : E} {t0 : Thread k} {i0 : Nat} {fp : Fp} {cnt : MbCount} (he0 : G.ev w0 = .own t0 (t0, i0) 0 (.acc ⟨fp, .fresh cnt⟩)) (hp : Past runs G c b σ w0) {l : Loc} (hl : l ∈ fp) {q : Nat} (hq : q < 1024)
    {y : Eff} (hy : y ∈ es q) (hh : Held M y) (hly : l ∈ y.locs) : cnt.1 = 1 ∧ (∀ l' ∈ fp, ∀ w', Past runs G c b σ w' → G.Writes w' → G.In w' l' → G.IsInit w' ∨ w' = w0) ∧ ((∃ tx, y = .exp fp tx) ∨ ∃ s dst, y = .cpy s dst fp ∧ l ∉ dst) := by
  have hw0 : G.Writes w0 := by simp [Exec.Writes, Exec.acc?, he0, Op.writes]
  have hl0 : G.In w0 l := by simp [Exec.In, Exec.fp, he0, Ev.fp, hl]
  have noplain (hp' : (M l).plain) : False := by
    have := ((H.mem.clean hp').2 w0 hp hw0 hl0).1
    simp [Exec.wv, he0, Exec.acc?, Val.obj] at this
  have same {fp' : Fp} (hM : M l = .mb fp' 1) : fp' = fp ∧ cnt.1 = 1 ∧ ∀ l' ∈ fp, ∀ w', Past runs G c b σ w' → G.Writes w' → G.In w' l' → G.IsInit w' ∨ w' = w0 := by
    have := H.mem l; rw [hM] at this
    obtain ⟨cnt', w1, hl1, hcn, hb1, h⟩ := this
    rcases h l hl1 w0 hp hw0 hl0 with h' | rfl
    · exact (not_init_own he0 h').elim
    · obtain ⟨_, _, he1⟩ := hb1.ev
      rw [he0] at he1; simp at he1
      obtain ⟨-, -, rfl, rfl⟩ := he1
      exact ⟨rfl, hcn, h⟩
  cases y with
  | put fp' v => exact (noplain ((hG.plain q hq fp' v hy).1 l hly)).elim
  | tick fp' op a x => obtain ⟨v, hv⟩ := hh; obtain ⟨b, hb⟩ := word_num hv l hly; exact (noplain (by rw [hb]; trivial)).elim
  | mbI fp' m => exact (noplain (hh l hly)).elim
  | exp fp' tx => obtain ⟨rfl, h1, h2⟩ := same (hh l hly); exact ⟨h1, h2, .inl ⟨tx, rfl⟩⟩
  | cpy s dst mb =>
    have hnd : l ∉ dst := fun h => noplain (hh.1 l h)
    obtain ⟨rfl, h1, h2⟩ := same (hh.2.1 l ((List.mem_append.1 hly).resolve_left hnd))
    exact ⟨h1, h2, .inr ⟨s, dst, rfl, hnd⟩⟩
  | pol fp' => cases hly

/-- **What the phase adds.** -/
theorem Hyp.sound (hTd : Tidy k runs G n Inp D c b σ) {es : Nat → List Eff} (hG : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es) {xs : Nat → Nat → List Eff} (hxs : ∀ q < 1024, H.Tells es q (xs q)) (hbeg : ∀ q < 1024, ∀ fp m, .mbI fp m ∈ es q → σ = 0 ∧ b = 0) {O Z : Loc → Prop} (hO : ∀ l, Wrote es l → O l) (hZ : ∀ q < 1024, ∀ l, Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q) l → Z l) {K : Nat} (hfew : ∀ q < 1024, ∀ i r, i < n (th H.ru.world.set c q) → rnd (runs (th H.ru.world.set c q)) i = b → cr (runs (th H.ru.world.set c q)) i = σ → (runs (th H.ru.world.set c q))[i]? = some r → i ≤ K) : Sound k d runs G n Inp Gx D O Z K c b σ := by
  have W := H.ru.world
  have thr {t : Thread k} (hc : t.1.val = c) : ∃ q < 1024, t = th H.ru.world.set c q := ⟨_, H.ru.world.set.tid t, th_of H.ru.world.set hc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t i ⟨hc, hi, h1, h2⟩ hl => ?_, ?_⟩
  · rintro l hB t t' i i' e f ⟨hc, hi, h1, h2⟩ he hel hf' hf hfl hw
    obtain ⟨q, hq, rfl⟩ := thr hc
    rcases hf' with ⟨hc', hi', h1', h2'⟩ | ⟨hi', hold⟩
    · obtain ⟨q', hq', rfl⟩ := thr hc'
      exact (H.peace hG hxs hB hq hq' hi h1 h2 he hel hi' h1' h2' hf hfl hw).symm
    · exact H.peace_past hTd hG hxs hB hq hi h1 h2 he hel hi' hold hf hfl hw
  · rintro t i e l ⟨hc, hi, h1, h2⟩ he hel hB hw
    obtain ⟨q, hq, rfl⟩ := thr hc
    obtain ⟨y, hy, hm, -⟩ := H.mover hxs hB hq hi h1 h2 he hel hw
    exact hO l ⟨q, hq, y, ((hxs q hq).mem i y hy).1, hm.locs⟩
  · rintro t i e l ⟨hc, hi, h1, h2⟩ he hel hB hw
    obtain ⟨q, hq, rfl⟩ := thr hc
    rcases (hxs q hq).kind i e l hi h1 h2 he hel hB with ⟨h, -⟩ | ⟨hk, -⟩
    · exact .inl (.inl h)
    · cases hk with
      | load _ _ _ hr => exact .inr ⟨hr.1.toOpen, hZ q hq l hr⟩
      | pol _ _ _ _ _ hr => exact .inr ⟨hr.1.toOpen, hZ q hq l hr⟩
      | rd hx _ _ hl => exact .inl (.inr (hG.src q hq _ _ _ ((hxs q hq).mem i _ hx).1 l hl))
      | put hx he hl => exact (hw (Mover.put he hl).writes).elim
      | tick hx he hl => exact (hw (Mover.tick (y := 0) he hl).writes).elim
      | mbI hx he hl => exact (hw (Mover.mbI he hl).writes).elim
      | exp hx he hl => exact (hw (Mover.exp he hl).writes).elim
      | cp hx hj he hl => exact (hw (Mover.cp (ls := []) (mb := []) hj he hl).writes).elim
      | sg hx hj he hl => exact (hw (Mover.sg (ls := []) hj he hl).writes).elim
  · rintro t i r0 ⟨hc, hi, h1, h2⟩ hr
    obtain ⟨q, hq, rfl⟩ := thr hc
    exact ((hxs q hq).recs i r0 hi h1 h2 hr).imp_right fun ⟨a, ans, hd, h⟩ => ⟨a, ans, hd, h.imp_right fun h => ⟨_, h.1⟩⟩
  · rintro t i e l ⟨hc, hi, h1, h2⟩ he hel hB
    obtain ⟨q, hq, rfl⟩ := thr hc
    rcases (hxs q hq).kind i e l hi h1 h2 he hel hB with ⟨h, -, _, _, _, h'⟩ | ⟨hk, hcc⟩
    · exact .par h h'
    have hlat {k' fp o} (h : G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) k' (.acc ⟨fp, o⟩)) : Later runs G c b σ e := .mk h rfl h1.ge h2.ge
    cases hk with
    | @load fp v' hx he hl hr hs hp =>
      have hrv : ∃ z, G.rv e = .num z := (W.adm.wf.rv_wf e (by simp [Exec.Reads, Exec.acc?, he, Op.reads])).number fun w l h => by obtain ⟨z, hz⟩ := hs w l h; rw [hz]; rfl
      obtain ⟨z, hz⟩ := hrv
      have : v' = .num z := by simpa [Exec.rv, Exec.acc?, he, Op.rv?] using hz
      subst this
      exact .data (by simp [Exec.obj, Exec.acc?, he, Op.obj]) (by simp [Exec.acc?, he, Op.defined, Val.obj]) (fun w l h => hs w l h) (fun h => (reads_only he h).elim)
    | @put fp v' hx he hl =>
      exact .data (by simp [Exec.obj, Exec.acc?, he, Op.obj]) (by simp [Exec.acc?, he, Op.defined]) (fun w l h => (by have := (W.adm.wf.rf_wf w l e h).2.1; simp [Exec.Reads, Exec.acc?, he, Op.reads] at this)) (fun _ => by simp [Exec.wv, Exec.acc?, he, Val.obj])
    | @tick fp op a v' y hx he hl =>
      obtain ⟨v0, hv⟩ := ((hxs q hq).mem i _ hx).2
      obtain ⟨⟨z, hz⟩, hs⟩ := H.tick_src he hi h1 h2 hcc hv
      obtain ⟨-, z', hz'⟩ := H.atom_num he hi h1 h2 hv
      have : v' = .num z := by simpa [Exec.rv, Exec.acc?, he, atomOp, Op.rv?] using hz
      subst this
      exact .data (by simp [Exec.obj, Exec.acc?, he, atomOp, Op.obj, Upd.obj]) (by simp [Exec.acc?, he, atomOp, Op.defined, Upd.eval]) (fun w l h => hs w l h) (fun _ => by rw [hz']; rfl)
    | mbI hx he hl => exact .begun he hl
    | @exp fp v' tx hx he hl =>
      have hM := ((hxs q hq).mem i _ hx).2 l hl
      have hcell := H.mem l
      rw [hM] at hcell
      obtain ⟨cnt, w0, -, hcnt, hb0, -⟩ := hcell
      obtain ⟨t0, i0, h0⟩ := hb0.ev
      exact .mb h0 hl (hb0.later e (hlat he)) (.inr ⟨hcnt, tx, .inl ⟨_, _, _, he⟩⟩)
    | @pol fp k' o hx he hk ho hl hr =>
      have hM := ((hxs q hq).mem i _ hx).2 l hl
      have hcell := H.mem l
      rw [hM] at hcell
      obtain ⟨cnt, w0, a0, -, hA⟩ := hcell
      obtain ⟨t0, i0, h0⟩ := hA.ev
      exact .mb h0 hl (hA.later e (hlat he)) (.inl ⟨_, _, _, _, he, ho⟩)
    | @rd ls ld mb j v' hx hj he hl =>
      obtain ⟨⟨z, hz⟩, hs⟩ := H.rd_num hG hq (hxs q hq) hx he
      have : v' = .num z := by simpa [Exec.rv, Exec.acc?, he, Op.rv?] using hz
      subst this
      exact .data (by simp [Exec.obj, Exec.acc?, he, Op.obj]) (by simp [Exec.acc?, he, Op.defined, Val.obj]) (fun w l h => hs w l h) (fun h => by simp [Exec.Writes, Exec.acc?, he, Op.writes] at h)
    | @cp ls ld mb j rd hx hj he hl =>
      refine .data (by simp [Exec.obj, Exec.acc?, he, Op.obj]) (by simp [Exec.acc?, he, Op.defined]) (fun w l h => (by have := (W.adm.wf.rf_wf w l e h).2.1; simp [Exec.Reads, Exec.acc?, he, Op.reads] at this)) (fun _ => ?_)
      -- what it writes is what its read read
      rcases W.every e with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨t1, i1, j1, rd1, cp1, sg1, dst, src, m1, _, ls1, ld1, lm1, v1, v2, hlt, hr1, hd1, f1, f2, f3, f4, hc'⟩
      · rw [he] at h; cases h
      · rw [he] at h; cases h
      have he1 : G.ev e = .unit j1 ⟨ld1, .copy rd1⟩ := by
        rcases hc' with rfl | rfl | rfl
        · rw [he] at f2; simp at f2
        · exact f3
        · rw [he] at f4; simp [Access.signal] at f4
      rw [he] at he1
      obtain ⟨rfl, h⟩ := Event.unit.inj he1
      obtain rfl : rd = rd1 := by simpa using (Access.mk.inj h).2
      rw [hj] at f1; simp only [Event.own.injEq, Prod.mk.injEq] at f1
      obtain ⟨rfl, ⟨-, rfl⟩, -, -⟩ := f1
      have hls : ls = ls1 := by
        rcases (hxs q hq).recs i _ hi h1 h2 hr1 with hqu | ⟨a, ans, hd, ha | ⟨hx', -⟩⟩
        · have := hqu.1; simp [tileRec] at this
        · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := hd.unit (by simp [tileRec]); simp [Act.meets] at ha
        · obtain ⟨_, _, q', _, _, _, _, _, _, rfl, h2', h3', h4', h5'⟩ := hd.unit (by simp [tileRec])
          obtain ⟨rfl, -⟩ := tile_inj h2'
          generalize xs q i = ys at hx hx'
          cases hx' with
          | copy g1 g2 g3 g4 =>
            obtain ⟨rfl, -, -⟩ : ls = _ ∧ _ ∧ _ := by simpa using hx
            rw [Nat.mod_eq_of_lt (g4.2.2.trans (by decide)), g1] at h3'
            exact Option.some.inj h3'
      subst hls
      obtain ⟨⟨z, hz⟩, -⟩ := H.rd_num hG hq (hxs q hq) hx f2
      rw [show G.wv e = G.rv rd by simp [Exec.wv, Exec.acc?, he], hz]; rfl
    | @sg ls ld mb j v' hx hj he hl =>
      have hyh := ((hxs q hq).mem i _ hx).2
      have hcell := H.mem l
      rw [hyh.2.1 l hl] at hcell
      obtain ⟨cnt, w0, -, hcnt, hb0, -⟩ := hcell
      obtain ⟨t0, i0, h0⟩ := hb0.ev
      obtain ⟨t2, i3, hwa⟩ := W.write_at (sig_facts he).1 hel hB (by rintro ⟨_, _, h⟩; rw [he] at h; cases h)
      obtain ⟨rfl, rfl⟩ := (show Of G e _ i from .inr ⟨j, _, _, _, he, hj⟩).unique hwa.of.1
      obtain ⟨h6, h7, h8⟩ := H.ru.once hwa (by intro x h; rw [he] at h; cases h)
      refine .mb h0 hl (Copy.init_signal h0 he rfl ?_) (.inr ⟨hcnt, ld.length, .inr ⟨j, v', he⟩⟩)
      rcases hb0.past with h | ⟨t', i', hOf, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · exact (not_init_own h0 h).elim
      · obtain ⟨rfl, rfl⟩ := hOf.unique (.inl ⟨_, _, h0⟩)
        exact W.base_issue h0 hj (by decide) (Fin.ext h3) (by omega)
      · omega
  · rintro t i e fp cnt ⟨hc, hi, h1, h2⟩ hev
    obtain ⟨q, hq, rfl⟩ := thr hc
    obtain ⟨l, hl⟩ := W.fresh_ne hev
    have hw : G.Writes e := by simp [Exec.Writes, Exec.acc?, hev, Op.writes]
    obtain ⟨y, hy, hm, -⟩ := H.mover hxs (W.fresh_isB hev l hl) hq hi h1 h2 (.inl ⟨_, _, hev⟩) (by simp [Exec.In, Exec.fp, hev, Ev.fp, hl]) hw
    cases hm with
    | mbI he' _ => exact hbeg q hq _ _ ((hxs q hq).mem i _ hy).1
    | put he' | exp he' => rw [hev] at he'; simp at he'
    | tick he' => rw [hev] at he'; simp [atomOp] at he'
    | cp _ he' | sg _ he' => rw [hev] at he'; cases he'
  · rintro hσ hb0 t i e l ⟨hc, hi, h1, h2⟩ he hel hB hD
    obtain ⟨q, hq, rfl⟩ := thr hc
    have pastinit {w : E} (h : Past runs G c b σ w) : G.IsInit w := by
      rcases h with h | ⟨_, _, -, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · omega
      · omega
    have nomb {l fp cnt} (h : M l = .mb fp cnt) : False := by
      have := H.mem l; rw [h] at this
      obtain ⟨_, _, _, -, hb1, -⟩ := this
      obtain ⟨_, _, h'⟩ := hb1.ev; exact not_init_own h' (pastinit hb1.past)
    have nocpy {ls ld mb} (h : .cpy ls ld mb ∈ xs q i) {j : E} (hj : G.ev j = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.issue .bulkMb)) : False := by
      obtain ⟨_, _, r0, h0, -, hr, hx, -⟩ := W.own hj
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      have h0' := h
      obtain ⟨-, h⟩ := (hxs q hq).mem i _ h
      rcases (hxs q hq).recs i r0 hi h1 h2 hr with hqu | ⟨a, ans, hd, ha | ⟨hx', -⟩⟩
      · exact hqu.2.elim (fun h => by simp [h] at hx) fun ⟨xs, h1, h⟩ => by rw [h1] at hx; have := h _ (List.mem_of_getElem? (by simpa using hx)); exact (by simpa [QuietEv] using this : False)
      · exact (W.sync_at hr hd ha he hel hB).elim
      · generalize xs q i = ys at hx' h0'
        cases hx' with
        | copy g1 g2 g3 g4 =>
          simp at h0'; obtain ⟨-, -, rfl⟩ := h0'
          obtain ⟨l', hl'⟩ := List.exists_mem_of_ne_nil _ (bytes_ne g3)
          exact nomb (h.2.1 l' hl')
        | st => obtain ⟨_, _, h⟩ := List.mem_map.1 h0'; cases h
        | ld | coll | pick | mapa => cases h0'
        | _ => simp at h0'
    rcases (hxs q hq).kind i e l hi h1 h2 he hel hB with ⟨h, -⟩ | ⟨hk, hcc⟩
    · exact .inl h
    cases hk with
    | load _ _ _ hr => exact (hr.1.early hσ (by omega) hD).elim
    | pol _ _ _ _ _ hr => exact (hr.1.early hσ (by omega) hD).elim
    | put hx he hl => exact ((hG.plain q hq _ _ ((hxs q hq).mem i _ hx).1).2 ⟨hσ, by omega⟩ l hl hD).elim
    | @tick fp op a v' y hx he hl =>
      obtain ⟨v0, hv⟩ := ((hxs q hq).mem i _ hx).2
      obtain ⟨hat, -⟩ := H.atom_num he hi h1 h2 hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := H.atom_rec hat
      exact ((H.atoms l hB (h l hl)).1.early hσ (by omega) hD).elim
    | mbI hx he hl => exact .inr ⟨_, _, he⟩
    | exp hx he hl => exact (nomb (((hxs q hq).mem i _ hx).2 l hl)).elim
    | rd hx hj | cp hx hj | sg hx hj => exact (nocpy hx hj).elim
  · rintro t0 i0 w0 fp cnt hi0 hw0 he0 t i e l ⟨hc, hi, h1, h2⟩ he hl hel hw
    obtain ⟨q, hq, rfl⟩ := thr hc
    have hBf := W.fresh_isB he0
    obtain ⟨y, hy, hm, -⟩ := H.mover hxs (hBf l hl) hq hi h1 h2 he hel hw
    obtain ⟨hye, hyh⟩ := (hxs q hq).mem i y hy
    rcases hw0 with ⟨hc0, hi0', k1, k2⟩ | hold
    · -- begun in the phase
      left
      obtain ⟨q0, hq0, rfl⟩ := thr hc0
      have hw0w : G.Writes w0 := by simp [Exec.Writes, Exec.acc?, he0, Op.writes]
      obtain ⟨y0, hy0, hm0, -⟩ := H.mover hxs (hBf l hl) hq0 hi0' k1 k2 (.inl ⟨_, _, he0⟩) (by simp [Exec.In, Exec.fp, he0, Ev.fp, hl]) hw0w
      have hy0' : ∃ m, y0 = .mbI fp m := by
        cases hm0 with
        | mbI he' _ => rw [he0] at he'; simp at he'; obtain ⟨rfl, -⟩ := he'; exact ⟨_, rfl⟩
        | put he' | exp he' => rw [he0] at he'; simp at he'
        | tick he' => rw [he0] at he'; simp [atomOp] at he'
        | cp _ he' | sg _ he' => rw [he0] at he'; cases he'
      obtain ⟨m, rfl⟩ := hy0'
      have nt : ¬Together (.mbI fp m) y := fun h => by
        rcases together_meet h hl hm.locs with ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      have nf : ¬Follow (.mbI fp m) y := fun h => by cases y <;> exact h l hl hm.locs
      have nf' : ¬Follow y (.mbI fp m) := fun h => by cases y <;> exact h l hm.locs hl
      obtain ⟨hqq, hii⟩ := H.uniq hG.fits hxs hq0 hq hy0 hy nt nf nf'
      subst hqq; subst hii
      exact H.single (hxs q0 hq0) hy0 (.inl ⟨_, _, rfl⟩) hi0' k1 k2 hm0 (hBf l hl) hy hm
    · right
      have hpast : Past runs G c b σ w0 := .inr ⟨t0, i0, .inl ⟨_, _, he0⟩, hold⟩
      obtain ⟨hcn, honly, hsort⟩ := H.on_mb hG he0 hpast hl hq hye hyh hm.locs
      refine ⟨hcn, honly, ?_⟩
      -- the others of the phase there
      have other {t' : Thread k} {i' : Nat} {e' : E} {l' : Loc} (hp' : InPh runs n c b σ t' i') (he' : Of G e' t' i') (hl' : l' ∈ fp) (hel' : G.In e' l') (hw' : G.Writes e') : ∃ q' < 1024, ∃ z ∈ xs q' i', z ∈ es q' ∧ t' = th H.ru.world.set c q' ∧ Mover G (th H.ru.world.set c q') i' e' l' z ∧
          ((∃ tx, z = .exp fp tx) ∨ ∃ s dst, z = .cpy s dst fp ∧ l' ∉ dst) := by
        obtain ⟨hc', hi', k1', k2'⟩ := hp'
        obtain ⟨q', hq', rfl⟩ := thr hc'
        obtain ⟨z, hz, hmz, -⟩ := H.mover hxs (hBf l' hl') hq' hi' k1' k2' he' hel' hw'
        obtain ⟨hze, hzh⟩ := (hxs q' hq').mem i' z hz
        exact ⟨q', hq', z, hz, hze, rfl, hmz, (H.on_mb hG he0 hpast hl' hq' hze hzh hmz.locs).2.2⟩
      rcases hsort with ⟨tx, rfl⟩ | ⟨s, dst, rfl, hnd⟩
      · have hex : IsExp G fp tx e := by cases hm with | exp he _ => exact ⟨_, _, _, he⟩
        have hns : ¬IsSig G fp tx e := by rintro ⟨_, _, h⟩; cases hm with | exp he _ => rw [he] at h; cases h
        obtain ⟨a, ans, hx'⟩ := H.effs (hxs q hq) hi h1 h2 hm (hBf l hl) hel
        refine ⟨tx, ?_, .inl hex, fun t' i' e' l' hp' he' hl' hel' hw' => ?_⟩
        · generalize xs q i = ys at hx' hy
          cases hx' with
          | expect _ hx => simp at hy; obtain ⟨rfl, rfl⟩ := hy; exact hx
          | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hy; cases h
          | ld | coll | pick | mapa => cases hy
          | _ => simp at hy
        obtain ⟨q', hq', z, hz, hze, rfl, hmz, ⟨tx', rfl⟩ | ⟨s', dst', rfl, hnd'⟩⟩ := other hp' he' hl' hel' hw'
        · have nd : ¬Disj fp fp := fun h => h l hl hl
          obtain ⟨rfl, rfl⟩ := H.uniq hG.fits hxs hq hq' hy hz nd nd nd
          obtain rfl := H.single (hxs q hq) hy (.inr ⟨_, _, rfl⟩) hi h1 h2 hm (hBf l hl) hz hmz
          exact .inl ⟨hex, fun _ => rfl⟩
        · right
          refine ⟨?_, fun h => (hns h).elim⟩
          have : tx = dst'.length := by
            by_contra hne
            have nt : ¬Together (.exp fp tx) (.cpy s' dst' fp) := fun h => h l hl (List.mem_append.2 (.inr hl))
            have nf : ¬Follow (.exp fp tx) (.cpy s' dst' fp) := by rintro ⟨-, ⟨-, h⟩ | h⟩; exacts [hne h, h l hl hl]
            have nf' : ¬Follow (.cpy s' dst' fp) (.exp fp tx) := by rintro ⟨-, ⟨-, h⟩ | h⟩; exacts [hne h, h l hl hl]
            obtain ⟨rfl, rfl⟩ := H.uniq hG.fits hxs hq hq' hy hz nt nf nf'
            generalize xs q i = ys at hx' hy hz
            cases hx' with
            | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hy; cases h
            | ld | coll | pick | mapa => cases hy
            | _ => simp at hy hz
          subst this
          cases hmz with
          | cp _ _ h => exact (hnd' h).elim
          | sg _ he _ => exact ⟨_, _, he⟩
      · have hsg : ∃ j v', G.ev j = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.issue .bulkMb) ∧ G.ev e = .unit j (.signal fp (.mb 0 (-(dst.length : Int))) v') := by
          cases hm with
          | cp _ _ h => exact (hnd h).elim
          | sg hj he _ => exact ⟨_, _, hj, he⟩
        obtain ⟨j, v', hj, hev⟩ := hsg
        have hnx : ¬IsExp G fp dst.length e := by rintro ⟨_, _, _, h⟩; rw [hev] at h; cases h
        obtain ⟨a, ans, hx'⟩ := H.effs (hxs q hq) hi h1 h2 hm (hBf l hl) hel
        have hlen : dst.length < 2 ^ 20 ∧ 0 < dst.length := by
          generalize xs q i = ys at hx' hy
          cases hx' with
          | copy g1 g2 g3 g4 =>
            simp at hy; obtain ⟨rfl, rfl, rfl⟩ := hy
            simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at g2
            obtain ⟨_, -, g2⟩ := g2
            have := (mapM_getElem? g2).1
            simp at this; omega
          | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hy; cases h
          | ld | coll | pick | mapa => cases hy
          | _ => simp at hy
        refine ⟨dst.length, hlen.1, .inr ⟨⟨_, _, hev⟩, hlen.2⟩, fun t' i' e' l' hp' he' hl' hel' hw' => ?_⟩
        obtain ⟨q', hq', z, hz, hze, rfl, hmz, ⟨tx', rfl⟩ | ⟨s', dst', rfl, hnd'⟩⟩ := other hp' he' hl' hel' hw'
        · left
          refine ⟨?_, fun h => (hnx h).elim⟩
          have : tx' = dst.length := by
            by_contra hne
            have nt : ¬Together (.cpy s dst fp) (.exp fp tx') := fun h => h l (List.mem_append.2 (.inr hl)) hl
            have nf : ¬Follow (.exp fp tx') (.cpy s dst fp) := by rintro ⟨-, ⟨-, h⟩ | h⟩; exacts [hne h, h l hl hl]
            have nf' : ¬Follow (.cpy s dst fp) (.exp fp tx') := by rintro ⟨-, ⟨-, h⟩ | h⟩; exacts [hne h, h l hl hl]
            obtain ⟨rfl, rfl⟩ := H.uniq hG.fits hxs hq hq' hy hz nt nf' nf
            generalize xs q i = ys at hx' hy hz
            cases hx' with
            | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hy; cases h
            | ld | coll | pick | mapa => cases hy
            | _ => simp at hy hz
          subst this
          cases hmz with | exp he _ => exact ⟨_, _, _, he⟩
        · right
          have nd : ¬Disj (dst ++ fp) (dst' ++ fp) := fun h => h l (List.mem_append.2 (.inr hl)) (List.mem_append.2 (.inr hl))
          have nd' : ¬Disj (dst' ++ fp) (dst ++ fp) := fun h => h l (List.mem_append.2 (.inr hl)) (List.mem_append.2 (.inr hl))
          obtain ⟨rfl, rfl⟩ := H.uniq hG.fits hxs hq hq' hy hz nd nd nd'
          cases hmz with
          | cp _ _ h => exact (hnd' h).elim
          | @sg _ _ _ j' _ hj' he' _ =>
            obtain rfl : j' = j := W.issue_one hj hj' he'
            have : e' = e := W.sig_one hj he' hev
            subst this
            refine ⟨?_, fun _ => rfl⟩
            generalize xs q i = ys at hx' hy hz
            cases hx' with
            | copy => simp at hy hz; obtain ⟨-, rfl, -⟩ := hy; obtain ⟨-, rfl, -⟩ := hz; exact ⟨_, _, he'⟩
            | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hy; cases h
            | ld | coll | pick | mapa => cases hy
            | _ => simp at hy
  · obtain ⟨q, hq, rfl⟩ := thr hc
    exact hfew q hq i _ hi h1 h2 (List.getElem?_eq_getElem hl)
  · rintro t i e l ⟨hc, hi, h1, h2⟩ he hel hB
    obtain ⟨q, hq, rfl⟩ := thr hc
    rcases (hxs q hq).kind i e l hi h1 h2 he hel hB with ⟨h, h'⟩ | ⟨hk, hcc⟩
    · exact .inl ⟨.inl h, h'.1⟩
    have hev : cc (runs (th H.ru.world.set c q)) i % 2 = 0 := by omega
    cases hk with
    | load _ he => exact .inr (.inl ⟨_, _, _, he, by decide, hev⟩)
    | pol _ he hk => exact .inr (.inl ⟨_, _, _, he, hk, hev⟩)
    | rd hx _ he hl => exact .inl ⟨.inr (hG.src q hq _ _ _ ((hxs q hq).mem i _ hx).1 l hl), by simp [Exec.Writes, Exec.acc?, he, Op.writes]⟩
    | put _ he | tick _ he | mbI _ he | exp _ he => exact .inr (.inl ⟨_, _, _, he, by decide, hev⟩)
    | cp hx hj he hl => exact .inr (.inr ⟨⟨_, _, he⟩, (Mover.cp (ls := []) (mb := []) hj he hl).writes⟩)
    | sg hx hj he hl => exact .inr (.inr ⟨⟨_, _, he⟩, (Mover.sg (ls := []) hj he hl).writes⟩)
end
end Lachesis.TopK
