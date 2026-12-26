import Kernels.TopK.Lane

/-! # A phase's atomics on one word -/

namespace Lachesis.TopK
open Front Exec Phased World

variable {k : KLaunch} {d : KDecoded}

/-- Two shared addresses with one byte are one. -/
theorem shLoc_inj {al al' c a a' : Nat} {l : Loc} (h : shLoc al c a = some l) (h' : shLoc al' c a' = some l) : a = a' := by
  obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨v', hv', h'⟩ := List.exists_of_findSome?_eq_some h'
  split at h <;> [skip; cases h]
  split at h' <;> [skip; cases h']
  rename_i h1 h2
  cases h
  simp only [Option.some.injEq, Loc.byte.injEq, true_and] at h'
  have nd : (shVarsD.map (·.name)).Nodup := by decide +kernel
  have : v' = v := List.inj_on_of_nodup_map nd hv' hv h'.1
  subst this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  omega

theorem shLoc_al {al c a : Nat} {l : Loc} (h : shLoc al c a = some l) : a % al = 0 := by
  obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
  split at h <;> [skip; cases h]
  rename_i h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  have hb : v.base % v.align = 0 := by
    have := List.all_eq_true.1 (show shVarsD.all (fun v => v.base % v.align == 0) = true by decide +kernel) v hv
    simpa using this
  have h2 : al ∣ v.base := (Nat.dvd_of_mod_eq_zero h1.1.2).trans (Nat.dvd_of_mod_eq_zero hb)
  have h3 : al ∣ a - v.base := Nat.dvd_of_mod_eq_zero h1.2
  have : a = v.base + (a - v.base) := by omega
  rw [this]; exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.add h2 h3)

/-- **Two aligned words of shared memory with a byte in common are one**, whoever names them. -/
theorem word_eq (h : Setup k d) {t t' : Thread k} (hc : t.1 = t'.1) {q a a' : Nat} (hq : 0 < q ∧ q ∣ W24) {fp fp' : Fp} (h1 : (env k d t).bytes (.sp .shared) q q a = some fp) (h2 : (env k d t').bytes (.sp .shared) q q a' = some fp') {l : Loc} (hl : l ∈ fp) (hl' : l ∈ fp') : fp = fp' := by
  have loc {t : Thread k} {a : Nat} {fp : Fp} (h1 : (env k d t).bytes (.sp .shared) q q a = some fp) (hl : l ∈ fp) :
      ∃ j < q, (a + j) / W24 = rk k t.1 ∧ shLoc 1 t.1 ((a + j) % W24) = some l ∧ a / W24 = rk k t.1 ∧ a % W24 % q = 0 := by
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨_, h3, h1⟩ := h1
    obtain ⟨j, hj, h4⟩ := mapM_mem h1 l hl
    rw [h.locate_sh] at h4
    split at h4 <;> [skip; cases h4]
    have h5 : ((env k d t).locate (.sp .shared) q a).isSome = true := by by_contra hn; simp [guard, hn] at h3
    rw [h.locate_sh] at h5
    split at h5 <;> [skip; cases h5]
    obtain ⟨l', h6⟩ := Option.isSome_iff_exists.1 h5
    exact ⟨j, List.mem_range.1 hj, ‹_›, h4, ‹_›, shLoc_al h6⟩
  obtain ⟨j, hj, g1, g2, g3, g4⟩ := loc h1 hl
  obtain ⟨j', hj', g1', g2', g3', g4'⟩ := loc h2 hl'
  rw [hc] at g2 g1 g3
  have e := shLoc_inj g2 g2'
  have ha : a = a' := by
    have h5 := Nat.div_add_mod (a + j) W24; have h6 := Nat.div_add_mod (a' + j') W24
    rw [g1, e] at h5; rw [g1'] at h6
    have h7 : a + j = a' + j' := h5.symm.trans h6
    have h8 : a % q = 0 := by rw [← Nat.mod_mod_of_dvd a hq.2]; exact g4
    have h9 : a' % q = 0 := by rw [← Nat.mod_mod_of_dvd a' hq.2]; exact g4'
    have e1 := Nat.div_add_mod a q; have e2 := Nat.div_add_mod a' q
    rw [h8] at e1; rw [h9] at e2
    have : a / q = a' / q := by
      have i1 : (a + j) / q = a / q := by rw [← e1]; simp [Nat.mul_add_div hq.1, Nat.div_eq_of_lt hj, Nat.mul_div_cancel_left _ hq.1]
      have i2 : (a' + j') / q = a' / q := by rw [← e2]; simp [Nat.mul_add_div hq.1, Nat.div_eq_of_lt hj', Nat.mul_div_cancel_left _ hq.1]
      rw [← i1, ← i2, h7]
    rw [← e1, ← e2, this]
  subst ha
  have : (env k d t).bytes (.sp .shared) q q a = (env k d t').bytes (.sp .shared) q q a := by
    simp only [Env.bytes, h.locate_sh, hc]
  rw [this, h2] at h1
  exact (Option.some.inj h1).symm

theorem bytes_shared (h : Setup k d) {t : Thread k} {al q a : Nat} {fp : Fp} (h1 : (env k d t).bytes (.sp .shared) al q a = some fp) : ∀ l ∈ fp, ∃ v o, l = .byte v (some (t.1.val, none)) o := by
  intro l hl
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨_, -, h1⟩ := h1
  obtain ⟨j, -, h4⟩ := mapM_mem h1 l hl
  rw [h.locate_sh] at h4
  split at h4 <;> [skip; cases h4]
  obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h4
  split at h <;> [skip; cases h]
  cases h; exact ⟨_, _, rfl⟩

theorem bytes_isB (h : Setup k d) {t : Thread k} {al q a : Nat} {fp : Fp} (h1 : (env k d t).bytes (.sp .shared) al q a = some fp) : ∀ l ∈ fp, IsB l := by
  intro l hl
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨_, -, h1⟩ := h1
  obtain ⟨j, -, h4⟩ := mapM_mem h1 l hl
  rw [h.locate_sh] at h4
  split at h4 <;> [skip; cases h4]
  obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h4
  split at h <;> [skip; cases h]
  cases h; trivial

variable {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- What an atomic's event adds. -/
def opOf (G : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) : AtomOp × Nat := match G.ev e with
  | .own _ _ _ (.acc ⟨_, .rmw _ (.atom op [a] _) _ _⟩) => (op, a)
  | _ => (.cas, 0)

/-- `e` is an atomic on the word `fp` by a thread of block `c` in its phase. -/
def AtomAt (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (c b σ : Nat) (fp : Fp) (e : E) : Prop :=
  ∃ (t : Thread k) (j : Nat) (op : AtomOp) (a : Nat) (v : Val), G.ev e = .own t (t, j) 0 (.acc ⟨fp, atomOp op a v⟩) ∧ t.1.val = c ∧ rnd (runs t) j = b ∧ cr (runs t) j = σ ∧ j < n t ∧
    (runs t)[j]? = some ⟨[[.acc ⟨fp, atomOp op a v⟩]], []⟩

variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

theorem Hyp.atom_rec {e : E} {fp : Fp} (h : AtomAt runs G n c b σ fp e) : ∃ (t : Thread k) (j p : Nat), (env k d t).bytes (.sp .shared) 4 4 p = some fp ∧ t.1.val = c ∧ Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∧ I t ≤ j ∧ (∃ op a v, G.ev e = .own t (t, j) 0 (.acc ⟨fp, atomOp op a v⟩)) ∧
    rnd (runs t) j = b ∧ cc (runs t) j = 2 * σ ∧ (∀ l ∈ fp, A l ∨ l ∈ x) ∧ j < n t := by
  obtain ⟨t, j, op, a, w, he, hc, h1, h2, hj, hr⟩ := h
  have W := H.ru.world
  obtain ⟨hI, hb, hs⟩ := seen H.ru H.bg hc hr hj.le h1 h2
  cases hs with
  | quiet h => have := h.isAtom; cases this
  | fail h => cases h
  | bad h => cases h
  | await h => obtain ⟨_, _, _, h⟩ := h.isAtom rfl; cases h
  | node _ _ hd hcc =>
    obtain ⟨op', p, v', rfl⟩ := hd.isAtom rfl
    generalize hrr : (⟨[[.acc ⟨fp, atomOp op a w⟩]], []⟩ : Rec) = r1 at hd
    cases hd with
    | atomNot => cases hrr
    | atom hby =>
      simp only [StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq] at hrr
      obtain ⟨rfl, hop⟩ := hrr
      refine ⟨t, j, p, hby, hc, hb, hI, ⟨op, a, w, he⟩, h1, hcc, fun l hl => ?_, hj⟩
      -- its record goes to the words for atomics
      have hB := bytes_isB W.set hby l hl
      have hw : WriteAt d runs G n e l t j := .own he rfl hj hr hl fun R hR => by
        rcases hR with h | h | h | ⟨h, hR⟩
        · have := h.isAtom; cases this
        · cases h
        · cases h
        · obtain ⟨op2, p2, v2, rfl⟩ := h.isAtom rfl
          generalize hrr : (⟨[[.acc ⟨fp, atomOp op a w⟩]], []⟩ : Rec) = r1 at h
          cases h with
          | atomNot => cases hrr
          | atom hby2 =>
            simp only [StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq] at hrr
            obtain ⟨rfl, -⟩ := hrr
            exact hR _ hby2 l hl
      obtain ⟨-, -, r2, a2, ans2, hr2, hd2, -, ⟨h, -⟩ | ⟨-, h⟩⟩ := H.writes hB hw hc h1 h2
      · exact h
      · obtain rfl := Option.some.inj (hr.symm.trans hr2)
        obtain ⟨_, _, _, rfl⟩ := hd2.isAtom rfl
        cases h

theorem Hyp.word_lt {fp : Fp} (hlen : fp.length = 4) {v0 : Nat} (hv : M.word [] fp = some v0) : v0 < 2 ^ 32 := by
  -- the word's bytes make a number of 32 bits
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 hv
  have hlb := (mapM_getElem? hbs).1
  rw [hlen] at hlb
  have hb256 : ∀ b ∈ bs, b < 256 := by
    intro b hb
    obtain ⟨l, hl, hg⟩ := mapM_mem hbs b hb
    have := H.mem l
    unfold Cell.get at hg
    split at hg
    · rename_i b' hM; cases hg; rw [hM] at this
      obtain ⟨-, -, w, -, -, -, ⟨_, _, _, _, rfl⟩, -⟩ := this
      exact Nat.mod_lt _ (by decide)
    · simp at hg
    · cases hg
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ b0 b1 b2 b3, bs = [b0, b1, b2, b3] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, bs⟩⟩⟩⟩⟩ <;> simp at hlb
    exact ⟨_, _, _, _, rfl⟩
  have := hb256 b0 (by simp); have := hb256 b1 (by simp); have := hb256 b2 (by simp); have := hb256 b3 (by simp)
  simp only [List.foldr]; omega

omit H in
theorem opOf_eq {e : E} {t q k' fp op a v} (h : G.ev e = .own t q k' (.acc ⟨fp, atomOp op a v⟩)) : opOf G e = (op, a) := by simp [opOf, h, atomOp]

open Classical in
/-- **The phase's atomics on one word stand in one line.** -/
theorem Hyp.line {fp : Fp} {v0 : Nat} (hv : M.word [] fp = some v0) {e0 : E} (h0 : AtomAt runs G n c b σ fp e0) :
    ∃ Sx : Finset E, (∀ e, e ∈ Sx ↔ AtomAt runs G n c b σ fp e) ∧ InLine G fp Sx (opOf G) v0 ∧ ∀ a ∈ Sx, ∀ w l, G.rf w l a → Past runs G c b σ w ∨ w ∈ Sx := by
  have W := H.ru.world
  obtain ⟨O, hO⟩ : ∃ O : Finset E, ∀ e, e ∈ O ↔ AtomAt runs G n c b σ fp e := ⟨(W.up.finite_own (Q := AtomAt runs G n c b σ fp) fun e ⟨t, j, _, _, w, h, _⟩ => ⟨t, _, _, _, h⟩).toFinset, fun _ => by simp⟩
  have facts {e : E} (he : e ∈ O) : G.Writes e ∧ G.Reads e ∧ G.fp e = fp := by
    obtain ⟨t, j, op, a, w, h, -⟩ := (hO e).1 he
    exact ⟨by simp [Exec.Writes, Exec.acc?, h, atomOp, Op.writes], by simp [Exec.Reads, Exec.acc?, h, atomOp, Op.reads], by simp [Exec.fp, h, Ev.fp]⟩
  obtain ⟨t0, j0, p0, hby0, -, -, -, -, -, -, hat, -⟩ := H.atom_rec h0
  have hB := bytes_isB W.set hby0
  have hlen : fp.length = 4 := by
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hby0
    obtain ⟨_, -, hby⟩ := hby0
    simpa using (mapM_getElem? hby).1
  have src {a w : E} {l : Loc} (ha : a ∈ O) (hrf : G.rf w l a) : Past runs G c b σ w ∨ w ∈ O := by
    obtain ⟨t, j, p, hby, hc, hb, hI, ⟨op, z, y, he⟩, h1, hcc, hat, hj⟩ := H.atom_rec ((hO a).1 ha)
    obtain ⟨hww, -, hwl, hal⟩ := W.adm.wf.rf_wf w l a hrf
    have hl : l ∈ fp := by rw [Exec.In, (facts ha).2.2] at hal; exact hal
    obtain ⟨hcl, hR⟩ := H.atoms l (hB l hl) (hat l hl)
    rcases source H.ru he (by decide) hc h1 hcc hcl.toOpen (fun h h' => hcl.early h (by omega)) hrf with h | ⟨t', i, hw, hc', h1', h2'⟩
    · exact .inl h
    right
    obtain ⟨hI', hb', r', a', ans', hr', hd', hcc', ⟨-, h⟩ | ⟨h, -⟩⟩ := H.writes (hB l hl) hw hc' h1' h2'
    swap
    · exact (hR t' hc' h).elim
    have hin := hw.of.2
    obtain ⟨op', p', q', rfl⟩ : ∃ op p v, a' = .atom op p v := by cases a' <;> simp [Act.isAtom] at h; exact ⟨_, _, _, rfl⟩
    cases hw with
    | copy _ hr2 =>
      obtain rfl := Option.some.inj (hr'.symm.trans hr2)
      obtain ⟨_, _, _, _, _, _, _, _, _, h, -⟩ := hd'.unit (by simp [tileRec]); cases h
    | @own r2 fp2 o hev ho _ hr2 hl2 hR2 =>
      obtain rfl := Option.some.inj (hr'.symm.trans hr2)
      obtain ⟨_, j2, _, h0, -, hr3, hx3, -⟩ := W.own hev
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      obtain rfl := Option.some.inj (hr'.symm.trans hr3)
      cases hd' with
      | atomNot h => rcases j2 with _ | j2 <;> simp [failRec] at hx3
      | @atom _ _ _ fp3 y2 _ h =>
        rcases j2 with _ | j2 <;> simp at hx3
        obtain ⟨rfl, rfl⟩ := hx3
        obtain rfl := word_eq W.set (Fin.ext (by rw [hc', hc])) (by decide) h hby hl2 hl
        exact (hO w).2 ⟨t', i, op', _, y2, hev, hc', h1', h2', hin, hr'⟩
  refine ⟨O, hO, ⟨hlen, fun l hl => space_bits W.set W.up.space (hB l hl), fun a ha => ?_, fun a ha w l hrf hw e he => ?_, fun a ha h => ?_, ?_⟩, fun a ha w l hrf => src ha hrf⟩
  · obtain ⟨t, j, op, z, y, he, -⟩ := (hO a).1 ha; rw [opOf_eq he]; exact ⟨_, _, _, he⟩
  · have hp := (src ha hrf).resolve_right hw
    obtain ⟨hww, -, hwl, hal⟩ := W.adm.wf.rf_wf w l a hrf
    have hl : l ∈ fp := by rw [Exec.In, (facts ha).2.2] at hal; exact hal
    obtain ⟨t, j, op, z, y, hev, hc, h1, h2, -⟩ := (hO e).1 he
    have hne : w ≠ e := past_ne hev (fun _ => h1.ge) (fun _ => h2.ge) w hp
    obtain ⟨y', hy'⟩ := word_num hv l hl
    have hcell := H.mem l
    rw [hy'] at hcell
    have hel : G.In e l := by rw [Exec.In, (facts he).2.2]; exact hl
    rcases (hcell.1 w hp hww hwl).2 with hi | h
    · exact W.adm.wf.co_init w e hi (facts he).1 ⟨l, hwl, hel⟩ hne
    · exact W.adm.co_of_cause hww (facts he).1 ⟨l, hwl, hel⟩ hne (h e (.mk hev hc h1.ge h2.ge))
  · obtain ⟨t, j, p, hby, hc, hb, hI, ⟨op, z, y, he⟩, h1, hcc, -, hj⟩ := H.atom_rec ((hO a).1 ha)
    exact (base_value H.ru he (by decide) (facts ha).2.1 hc h1 hcc H.mem hv fun w l hrf => (src ha hrf).resolve_right (h w l hrf)).1
  · exact H.word_lt hlen hv

end Lachesis.TopK
