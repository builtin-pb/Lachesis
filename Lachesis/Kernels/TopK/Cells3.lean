import Kernels.TopK.Cells2

/-! # The memory after a phase: copies and mbarriers -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- A number's bytes. -/
theorem foldr_byte : ∀ {bs : List Nat}, (∀ b ∈ bs, b < 256) → ∀ (i : Nat) b, bs[i]? = some b → bs.foldr (fun b n => b + 256 * n) 0 / 256 ^ i % 256 = b
  | [], _, i, b, h => by simp at h
  | a :: bs, hb, 0, b, h => by simp at h; subst h; have := hb a (.head _); simp; omega
  | a :: bs, hb, i + 1, b, h => by
    have := foldr_byte (fun b h => hb b (.tail _ h)) i b (by simpa using h)
    have ha := hb a (.head _)
    rw [List.foldr_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (a + 256 * bs.foldr (fun b n => b + 256 * n) 0) / 256 = bs.foldr (fun b n => b + 256 * n) 0 by omega]
    exact this

section
variable {c : Fin k.nctas} {H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r} {es : Nat → List Eff} {xs : Nat → Nat → List Eff} {fin : Fp → Nat} (F : H.Whole es xs fin)
include F

/-- A copy of the log was done. -/
theorem Hyp.Whole.copy {q : Nat} (hq : q < 1024) {ls ld mb : Fp} (hy : .cpy ls ld mb ∈ es q) : ∃ i j rd cp sg v v', i < n (th H.ru.world.set c q) ∧ rnd (runs (th H.ru.world.set c q)) i = b ∧ cr (runs (th H.ru.world.set c q)) i = σ ∧ cc (runs (th H.ru.world.set c q)) i = 2 * σ ∧
    G.ev j = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.issue .bulkMb) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧ G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧ G.ev sg = .unit j (.signal mb (.mb 0 (-(ld.length : Int))) v') ∧
    (∀ e b, G.ev e = .unit j b → e = rd ∨ e = cp ∨ e = sg) ∧ (∀ l ∈ ld, IsB l) ∧ (∀ l ∈ mb, IsB l ∧ l.home = c.val) ∧ 0 < ld.length ∧ ld.length < 2 ^ 20 ∧ ld.length ≠ 4 := by
  have W := H.ru.world
  obtain ⟨hb, j0, hL, -⟩ := F.logs q hq
  set t := th H.ru.world.set c q
  obtain ⟨i, h1, h2, h3, r0, a, ans, xs, hr, hd, hcc, he, hx, hm, -⟩ := hL.of_mem hy
  have hcr := W.cr_eq (t := t) (i := i)
  have hrn : rnd (runs t) i = b := by have := (hL.counts W).1; have := rnd_mono (runs t) h1; have := rnd_mono (runs t) h2.le; omega
  cases hx with
  | @copy dst src m' a ls' ld' fp g1 g2 g3 g4 =>
    obtain ⟨rfl, rfl, rfl⟩ : ls = ls' ∧ ld = ld' ∧ mb = fp := by simpa using hm
    cases hd with
    | copyNot h => rw [Nat.mod_eq_of_lt (g4.2.2.trans (by decide))] at h; simp [g1, g2, g3, g4.1] at h
    | @copy _ _ _ _ ls' ld' lm' v w h1' h2' h3' =>
      have hq2 : m' % 2 ^ 32 = m' := Nat.mod_eq_of_lt (by omega)
      rw [hq2, g1] at h1'; cases h1'
      rw [hq2, g2] at h2'; cases h2'
      rw [g3] at h3'; cases h3'
      obtain ⟨j, rd, cp, sg, e1, e2, e3, e4, -, e5⟩ := W.copy h3 hr
      have hlen : ld.length = m' := by
        simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at g2
        obtain ⟨_, -, g2⟩ := g2
        simpa using (mapM_getElem? g2).1
      refine ⟨i, j, rd, cp, sg, v, w, h3, hrn, by omega, hcc, e1, e2, e3, by rw [e4, hlen, hq2], e5, bytes_isB W.set g2, fun l hl => ⟨bytes_isB W.set g3 l hl, ?_⟩, by omega, by omega, by omega⟩
      simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at g3
      obtain ⟨_, -, g3⟩ := g3
      obtain ⟨p, -, h4⟩ := mapM_mem g3 l hl
      rw [W.set.locate_sh] at h4
      split at h4 <;> [skip; cases h4]
      obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h4
      split at h <;> [skip; cases h]
      cases h; rfl
  | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hm; cases h
  | ld | coll | pick | mapa => cases hm
  | _ => simp at hm

/-- Two effects at one byte that cannot go together are of one record. -/
theorem Hyp.Whole.unique {q q' i i' : Nat} (hq : q < 1024) (hq' : q' < 1024) {y z : Eff} (hy : y ∈ xs q i) (hz : z ∈ xs q' i') (h1 : ¬Together y z) (h2 : ¬Follow y z) (h3 : ¬Follow z y) : q = q' ∧ i = i' := by
  have T := F.tells q hq
  by_cases hqq : q = q'
  · subst hqq
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy i i' with h | h | h
    · exact (h2 (T.follow i i' h y hy z hz)).elim
    · exact h
    · exact (h3 (T.follow i' i h z hz y hy)).elim
  · exact (h1 (F.good.fits.1 q hq q' hq' hqq y (T.mem i y hy).1 z ((F.tells q' hq').mem i' z hz).1)).elim

theorem Hyp.Whole.write' {w : E} {l : Loc} (hB : IsB l) (hw : G.Writes w) (hl : G.In w l) (h : ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ Of G w t i ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ) :
    ∃ q < 1024, ∃ i, i < n (th H.ru.world.set c q) ∧ rnd (runs (th H.ru.world.set c q)) i = b ∧ cr (runs (th H.ru.world.set c q)) i = σ ∧ ∃ y ∈ xs q i, y ∈ es q ∧ Held M y ∧ Mover G (th H.ru.world.set c q) i w l y := by
  obtain ⟨t, i, hc, hO, hi, h1, h2⟩ := h
  obtain ⟨q, hq, rfl⟩ : ∃ q < 1024, t = th H.ru.world.set c q := ⟨_, H.ru.world.set.tid t, th_of H.ru.world.set hc⟩
  obtain ⟨y, hy, hm, hcc⟩ := H.mover F.tells hB hq hi h1 h2 hO hl hw
  obtain ⟨g1, g2⟩ := (F.tells q hq).mem i y hy
  exact ⟨q, hq, i, hi, h1, h2, y, hy, g1, g2, hm⟩

/-- **A byte that a copy brings.** -/
theorem Hyp.Whole.copied {l s : Loc} {src dst mb : Fp} {u z t : Nat} (ht : t < 1024) (hcp : .cpy src dst mb ∈ es t) (hu : dst[u]? = some l) (hs : src[u]? = some s) (hz : M s = .num z ∨ M s = .any ∧ z = fin dst / 256 ^ u % 256)
    (h' : ∀ t' < 1024, ∀ y ∈ es t', l ∈ y.locs → y = .cpy src dst mb ∧ t' = t) : CellOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c l (.pend mb z) := by
  have W := H.ru.world
  obtain ⟨i, j, rd, cp, sg, v1, v2, hi, g1, g2, g3, e1, e2, e3, e4, e5, hBd, hBm, hl1, hl2, hl4⟩ := F.copy ht hcp
  have hld : l ∈ dst := List.mem_of_getElem? hu
  have hB := hBd l hld
  have hcpw : G.Writes cp := by simp [Exec.Writes, Exec.acc?, e3, Op.writes]
  have hcpl : G.In cp l := by simp [Exec.In, Exec.fp, e3, hld]
  have hcpf : G.fp cp = dst := by simp [Exec.fp, e3]
  have inph : ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ Of G cp t i ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ := ⟨_, i, rfl, .inr ⟨j, _, _, _, e3, e1⟩, hi, g1, g2⟩
  obtain ⟨q1, hq1, i1, hi1, k1, k2, y1, hy1, hye1, hh1, hm1⟩ := F.write' hB hcpw hcpl inph
  obtain ⟨rfl, rfl⟩ := h' q1 hq1 y1 hye1 hm1.locs
  -- what is read at the source
  have hrdr : G.Reads rd := by simp [Exec.Reads, Exec.acc?, e2, Op.reads]
  have hrdf : G.fp rd = src := by simp [Exec.fp, e2]
  have plain {s' : Loc} (h : s' ∈ src) := H.mem.clean (hh1.2.2 s' h)
  have onlyinit {w : E} {s' : Loc} (h : s' ∈ src) (h1 : G.Writes w) (h2 : G.In w s') : G.IsInit w := by
    by_contra hn
    obtain ⟨_, _, hwa⟩ := W.write_at h1 h2 (plain h).1 hn
    exact (H.ru.inp hwa).1 (F.good.src _ ht _ _ _ hcp s' h)
  have hret := W.adm.wf.rv_wf rd hrdr
  rw [hrdf] at hret
  obtain ⟨m, hm⟩ := hret.number fun w s' hrf => by
    obtain ⟨hww, -, hwl, hrl⟩ := W.adm.wf.rf_wf w s' rd hrf
    have h : s' ∈ src := hrdf ▸ hrl
    exact ((plain h).2 w (.inl (onlyinit h hww hwl)) hww hwl).1
  have hcv : G.wv cp = .num m := (show G.wv cp = G.rv rd by simp [Exec.wv, Exec.acc?, e3]).trans hm
  have hbyte : Byte G cp l z := by
    refine ⟨u, m, by rw [hcpf]; exact hu, hcv, ?_⟩
    have hsm : s ∈ src := List.mem_of_getElem? hs
    rcases hz with hz | ⟨-, rfl⟩
    · -- a byte that is known
      have hcell := H.mem s; rw [hz] at hcell
      obtain ⟨-, hBs, w1, k3, k4, k5, ⟨i6, m6, k6, k6', rfl⟩, k7⟩ := hcell
      obtain ⟨w, hrf⟩ := W.adm.wf.rf_total rd s hrdr (by rw [Exec.In, hrdf]; exact hsm)
      obtain ⟨hww, -, hwl, -⟩ := W.adm.wf.rf_wf w s rd hrf
      have hwi := onlyinit hsm hww hwl
      obtain rfl : w = w1 := by
        rcases k7 w (.inl hwi) hww hwl with h | hco
        · exact h
        · exact (W.adm.co_cycle hco (W.adm.wf.co_init w1 w (onlyinit hsm k4 k5) hww ⟨s, k5, hwl⟩ (by rintro rfl; exact W.adm.wf.co_irrefl _ hco))).elim
      rcases hret with ⟨ho, -⟩ | ⟨-, parts⟩
      · rw [hm] at ho; cases ho
      have h8 := space_bits W.set W.up.space hBs
      have := (parts w s hrf).2 u i6 (bits m6 (8 * i6) 8) hs k6 (by rw [k6', h8]; rfl)
      rw [hm, h8] at this
      simp only [Val.part, Option.some.injEq, bits] at this
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, ← this]
    · -- one that nobody wrote is what the read got there
      obtain ⟨t2, i2, j2, cp2, rd2, hc2, hi2, g4, g5, f1, f2, f3⟩ := F.brings dst m hl4 ⟨_, i, j, cp, rd, rfl, hi, g1, g2, e1, e3, hcv⟩
      have hw2 : G.Writes cp2 := by simp [Exec.Writes, Exec.acc?, f2, Op.writes]
      have hO2 : Of G cp2 t2 i2 := .inr ⟨j2, _, _, _, f2, f1⟩
      obtain ⟨q3, hq3, i3, hi3, g6, g7, y3, hy3, hye3, -, hm3⟩ := F.write' hB hw2 (by simp [Exec.In, Exec.fp, f2, hld]) ⟨t2, i2, hc2, hO2, hi2, g4, g5⟩
      obtain ⟨rfl, rfl⟩ := h' q3 hq3 y3 hye3 hm3.locs
      have nd : ¬Disj (dst ++ mb) (dst ++ mb) := fun h => h l (List.mem_append.2 (.inl hld)) (List.mem_append.2 (.inl hld))
      obtain ⟨-, rfl⟩ := F.unique hq1 hq3 hy1 hy3 nd nd nd
      obtain ⟨-, rfl⟩ := hm1.of.unique (.inr ⟨j, _, _, _, e3, e1⟩)
      obtain ⟨rfl, rfl⟩ := hO2.unique hm3.of
      obtain rfl : j2 = j := W.issue_one e1 f1 f2
      rcases e5 cp2 _ f2 with rfl | rfl | rfl
      · rw [f2] at e2; simp at e2
      · rw [hcv] at f3; rw [Val.num.inj f3]
      · rw [f2] at e4; simp [Access.signal] at e4
  refine ⟨hB, cp, sg, j, _, i, v2, _, rd, .inr inph, .inr ⟨_, i, rfl, .inr ⟨j, _, _, _, e4, e1⟩, hi, g1, g2⟩, by rw [hcpf]; exact hBd, hcpl, hbyte, by rw [hcpf]; exact e3, e4, e1, fun w' hw' h1 h2 => ?_⟩
  have hplain := hh1.1 l hld
  rcases hw' with hw' | hw'
  · -- before copies come, nothing was written there
    right
    have hwi : G.IsInit w' := by
      rcases hw' with hw' | ⟨t', i', hO, hold⟩
      · exact hw'
      exfalso
      obtain ⟨t2, i2, hwa⟩ := W.write_at hcpw hcpl hB (by rintro ⟨_, _, h⟩; rw [e3] at h; cases h)
      obtain ⟨rfl, rfl⟩ := (show Of G cp _ i from .inr ⟨j, _, _, _, e3, e1⟩).unique hwa.of.1
      obtain ⟨h6, h7, h8⟩ := H.ru.once hwa (by intro x h; rw [e3] at h; cases h)
      have hni : ¬G.IsInit w' := by rintro ⟨_, _, h⟩; rcases hO with ⟨_, _, h'⟩ | ⟨_, _, _, _, h', _⟩ <;> rw [h] at h' <;> cases h'
      obtain ⟨t3, i3, hwa'⟩ := W.write_at h1 h2 hB hni
      obtain ⟨rfl, rfl⟩ := hO.unique hwa'.of.1
      rcases F.tidy.fresh (by omega) (by omega) _ _ w' l hO hwa'.of.2 hold h2 hB h8 with h | ⟨fp, cnt, h⟩
      · exact (H.ru.inp hwa').2 h
      · have := ((H.mem.clean hplain).2 w' (.inr ⟨_, _, hO, hold⟩) h1 h2).1
        simp [Exec.wv, h, Exec.acc?, Val.obj] at this
    have hne : w' ≠ cp := by rintro rfl; obtain ⟨_, _, h⟩ := hwi; rw [e3] at h; cases h
    exact ⟨W.adm.wf.co_init w' cp hwi hcpw ⟨l, h2, hcpl⟩ hne, ((H.mem.clean hplain).2 w' hw' h1 h2).1, .inl hwi⟩
  · left
    obtain ⟨q2, hq2, i2, hi2, k3, k4, y2, hy2, hye2, hh2, hm2⟩ := F.write' hB h1 h2 hw'
    obtain ⟨rfl, rfl⟩ := h' q2 hq2 y2 hye2 hm2.locs
    have nd : ¬Disj (dst ++ mb) (dst ++ mb) := fun h => h l (List.mem_append.2 (.inl hld)) (List.mem_append.2 (.inl hld))
    obtain ⟨-, rfl⟩ := F.unique hq1 hq2 hy1 hy2 nd nd nd
    have hm1o := hm1.of.unique (.inr ⟨j, _, _, _, e3, e1⟩)
    obtain ⟨-, rfl⟩ := hm1o
    have hnm : l ∉ mb := fun h => by have := hh1.2.1 l h; rw [this] at hplain; exact hplain
    cases hm2 with
    | sg _ _ h => exact (hnm h).elim
    | @cp _ _ _ j' _ hj' he' _ =>
      obtain rfl : j' = j := W.issue_one e1 hj' he'
      rcases e5 w' _ he' with rfl | rfl | rfl
      · rw [he'] at e2; simp at e2
      · rfl
      · rw [he'] at e4; simp [Access.signal] at e4

/-- **An mbarrier begun.** -/
theorem Hyp.Whole.mbar {l : Loc} {fp : Fp} {m : Nat} (hW : Wrote es l) (h' : ∀ t < 1024, ∀ y ∈ es t, l ∈ y.locs → y = .mbI fp m) (hBf : ∀ l ∈ fp, IsB l) : CellOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c l (.mb fp m) := by
  have W := H.ru.world
  obtain ⟨q, hq, y, hy, hl⟩ := hW
  obtain rfl := h' q hq y hy hl
  obtain ⟨hb, j, hL, -⟩ := F.logs q hq
  obtain ⟨i, e, hi, g1, g2, g3, hm⟩ := H.real hL hb hy hl
  obtain ⟨hσ, hb0⟩ := F.begun q hq fp m hy
  have hel : G.In e l := by have := hm.fp (by simp); rw [Exec.In, this]; exact hl
  have hcnt : ∃ cnt : MbCount, cnt.1 = m ∧ G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, .fresh cnt⟩) := by
    generalize hyy : Eff.mbI fp m = y at hm
    cases hm <;> cases hyy
    exact ⟨_, rfl, ‹_›⟩
  obtain ⟨cnt, hcnt, hev⟩ := hcnt
  obtain ⟨y1, hy1, hm1, -⟩ := H.mover F.tells (hBf l hl) hq hi g1 g2 hm.of hel hm.writes
  obtain rfl := h' q hq y1 ((F.tells q hq).mem i y1 hy1).1 hm1.locs
  refine ⟨cnt, e, hl, hcnt, ⟨F.upto hq hi g1 g2 hm, ⟨_, i, hev⟩, H.then hev g1 g3⟩, fun l' hl' w' hw' h1 h2 => ?_⟩
  rcases hw' with hw' | hw'
  · rcases hw' with hw' | ⟨t', i', -, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact .inl hw'
    · omega
    · omega
  · right
    obtain ⟨q2, hq2, i2, hi2, k3, k4, y2, hy2, hye2, hh2, hm2⟩ := F.write' (hBf l' hl') h1 h2 hw'
    have nt : ¬Together (.mbI fp m) y2 := fun h => by
      rcases together_meet h hl' hm2.locs with ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    have nf : ¬Follow (.mbI fp m) y2 := fun h => by cases y2 <;> exact h l' hl' hm2.locs
    have nf' : ¬Follow y2 (.mbI fp m) := fun h => by cases y2 <;> exact h l' hm2.locs hl'
    obtain ⟨hqq, hii⟩ := F.unique hq hq2 hy1 hy2 nt nf nf'
    subst hqq; subst hii
    -- the record's one event
    obtain ⟨_, p, r0, h0, -, hr, hx, hd⟩ := W.own hev
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    rcases (F.tells q hq).recs i r0 hi g1 g2 hr with hqu | ⟨a, ans, hd, ha | ⟨hx, -⟩⟩
    · exact ((W.quiet_at hr hqu hm.of hel).2.1 hm.writes).elim
    · exact (W.sync_at hr hd ha hm.of hel (hBf l hl)).elim
    · generalize xs q i = ys at hx hy1 hy2
      cases hx with
      | mbInit =>
        obtain rfl := (List.mem_singleton.1 hy2).trans (List.mem_singleton.1 hy1).symm
        obtain ⟨_, _, hev2⟩ := hm2.own nofun
        obtain ⟨_, p2, r2, h02, -, hr2, hx2, -⟩ := W.own hev2
        obtain ⟨-, rfl⟩ := Prod.mk.inj h02
        have one {p y} (h : ownAt runs (th H.ru.world.set c q) i 0 p = some y) : p = 0 := by
          simp only [ownAt, hr, Option.bind_some] at h
          cases hd with
          | mbInit => rcases p with _ | p
                      · rfl
                      · simp at h
          | mbInitNot => rcases p with _ | p
                         · rfl
                         · simp [failRec] at h
        have hr2' := (show ownAt runs (th H.ru.world.set c q) i 0 p2 = (r2.own[0]?).bind (·[p2]?) by simp [ownAt, hr2]).trans hx2
        obtain rfl := one hr2'
        exact W.place hr2' (fun _ _ => one) hev2 hev
      | st => obtain ⟨_, _, h⟩ := List.mem_map.1 hy1; cases h
      | ld | coll | pick | mapa => cases hy1
      | _ => simp at hy1

/-- **A byte whose copy the thread waited for.** -/
theorem Hyp.Whole.got {l : Loc} {mb : Fp} {z t : Nat} (h : ¬Wrote es l) (hM : M l = .pend mb z) (ht : t < 1024) (hm : .pol mb ∈ es t) : CellOK G (UpTo runs G n c b σ) (Aft runs G c b σ) c l (.num z) := by
  have W := H.ru.world
  have hcell := H.mem l
  rw [hM] at hcell
  obtain ⟨hB, w, s, j, t1, i, v, tx, rd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcell
  obtain ⟨hb, j0, -, hP⟩ := F.logs t ht
  have hw0 : G.Writes w := by simp [Exec.Writes, Exec.acc?, h6, Op.writes]
  have hBt : ∀ l ∈ G.fp w, G.space l ≠ .tmem := fun l hl h => by have := space_bits W.set W.up.space (h3 l hl); rw [h] at this; cases this
  have hcw : ∀ e, Aft runs G c b σ e → G.Cause w e := by
    rintro e ⟨ty, jy, k', fp, o, he, hc⟩
    refine hP mb hm w s j rd tx v t1 i h2 h6 hBt h7 h8 e ty jy k' fp o he ?_
    rcases hc with ⟨g1, g2, -⟩ | hc
    · exact .inr (.inl ⟨g1, g2⟩)
    · exact .inr (.inr hc)
  have hnum : (G.wv w).obj = false := by obtain ⟨_, _, _, h, _⟩ := h5; rw [h]; rfl
  refine ⟨fun w' hw' k1 k2 => ?_, hB, w, .inl h1, hw0, h4, h5, fun w' hw' k1 k2 => ?_⟩
  · rcases h9 w' (F.none hB h k1 k2 hw') k1 k2 with rfl | ⟨-, k3, k4⟩
    · exact ⟨hnum, .inr hcw⟩
    · exact ⟨k3, k4.imp_right fun h e he => h e he.later⟩
  · exact (h9 w' (F.none hB h k1 k2 hw') k1 k2).imp_right (·.1)
end
end Lachesis.TopK
