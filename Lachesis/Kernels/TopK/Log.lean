import Kernels.TopK.Ticker
import Kernels.TopK.Mbar

/-! # A thread's log in a phase -/

namespace Lachesis.TopK
open Front Exec Phased World

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- What an action answered so leaves in the log. -/
inductive Effs (e : Env Reg Loc) : Act → List Nat → List Eff → Prop
  | ld {sp w m a ans} (he : (e.elems sp w m a).isSome = true) : Effs e (.ld sp w m a) ans []
  | st {sp w a vs fps} (he : e.elems sp w vs.length a = some fps) (hd : fps.Pairwise Disj) : Effs e (.st sp w a vs) [] ((fps.zip vs).map fun (fp, v) => .put fp (v % 2 ^ (8 * w)))
  | atom {op a v x fp} (he : e.bytes (.sp .shared) 4 4 a = some fp) : Effs e (.atom op a v) [x] [.tick fp op (v % 2 ^ 32) x]
  | coll {s g f x} : Effs e (.coll s g f) [x] []
  | pick {o vs x} : Effs e (.pick o vs) [x] []
  | mapa {a r x} (hx : (e.mapa a r).isSome = true) : Effs e (.mapa a r) [x] []
  | mbInit {a m fp} (he : e.mbar (.sp .shared) a = some fp) (hm : 0 < m ∧ m < 2 ^ 20) : Effs e (.mbInit a m) [] [.mbI fp m]
  | expect {a tx fp x} (he : e.mbar (.sp .shared) a = some fp) (hx : tx < 2 ^ 20) : Effs e (.expect a 1 tx) [x] [.exp fp tx]
  | copy {dst src m a ls ld fp} (hls : e.bytes (.sp .global) 16 m src = some ls) (hld : e.bytes (.sp .shared) 16 m dst = some ld) (he : e.bytes (.sp .shared) 8 8 a = some fp) (hm : m % 16 = 0 ∧ 0 < m ∧ m < 2 ^ 20) :
      Effs e (.copy dst src m a) [] [.cpy ls ld fp]
  | poll {a fp} (he : e.mbar (.sp .shared) a = some fp) : Effs e (.poll a 0) [] [.pol fp]

/-- A load's places are such as `rd` allows, what it read there are numbers, and the past writes (`Pa`) there come before it. -/
def Fed (d : KDecoded) (G : Exec (ids (Thread k) Nat Nat Loc) E) (Pa : E → Prop) (rd : Loc → Prop) (t : Thread k) (j : Nat) : Act → Prop
  | .ld sp w m a => ∀ fps, (env k d t).elems sp w m a = some fps → (∀ fp ∈ fps, ∀ l ∈ fp, rd l) ∧ ∀ e fp v, G.ev e = .own t (t, j) 0 (.acc ⟨fp, .read .weak .ret v⟩) →
      (∀ w l, G.rf w l e → ∃ x, G.wv w = .num x) ∧ ∀ w, ∀ l ∈ fp, Pa w → G.Writes w → G.In w l → G.IsInit w ∨ G.Cause w e
  | .poll a _ => ∀ fp, (env k d t).mbar (.sp .shared) a = some fp → ∀ l ∈ fp, rd l
  | _ => True

/-- What the memory holds where an effect goes. -/
def Held (M : Mem) : Eff → Prop
  | .put .. => True
  | .tick fp .. => ∃ v, M.word [] fp = some v
  | .mbI fp _ => ∀ l ∈ fp, (M l).plain
  | .exp fp _ => ∀ l ∈ fp, M l = .mb fp 1
  | .cpy src dst mb => (∀ l ∈ dst, (M l).plain) ∧ (∀ l ∈ mb, M l = .mb mb 1) ∧ ∀ l ∈ src, ∃ b, M l = .num b
  | .pol fp => ∀ l ∈ fp, M l = .armed fp

/-- **The log of thread `t`** from its record `I` up to `j`. -/
inductive Log (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (M : Mem) (Pa : E → Prop) (rd : Loc → Prop) (t : Thread k) (I c0 : Nat) : Nat → List Eff → Prop
  | nil : Log d runs G n M Pa rd t I c0 I []
  | skip {j es r} (h : Log d runs G n M Pa rd t I c0 j es) (hj : j < n t) (hr : (runs t)[j]? = some r) (hq : Quiet r) : Log d runs G n M Pa rd t I c0 (j + 1) es
  | act {j es r a ans xs} (h : Log d runs G n M Pa rd t I c0 j es) (hj : j < n t) (hr : (runs t)[j]? = some r) (hd : Did (env k d t) (mc (runs t) j) c0 a ans r) (hc : cc (runs t) j = c0) (he : a.ends = false)
      (hx : Effs (env k d t) a ans xs) (hl : Fed d G Pa rd t j a) (hh : ∀ x ∈ xs, Held M x) : Log d runs G n M Pa rd t I c0 (j + 1) (es ++ xs)

theorem Effs.into {e : Env Reg Loc} {a : Act} {ans : List Nat} {xs : List Eff} (h : Effs e a ans xs) : a.into e fun l => ∃ x ∈ xs, l ∈ x.locs := by
  cases h with
  | @st sp w a vs fps he _ =>
    intro fps' he' fp hf l hl
    rw [he] at he'; cases he'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
    have hlen : fps.length = _ := (mapM_getElem? (by
      simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at he; exact he.choose_spec.2)).1
    have hiv : i < vs.length := by have := (List.getElem?_eq_some_iff.1 hi).1; simp at hlen; omega
    refine ⟨_, List.mem_map.2 ⟨(fp, vs[i]), List.mem_iff_getElem?.2 ⟨i, ?_⟩, rfl⟩, hl⟩
    rw [List.getElem?_zip_eq_some]; exact ⟨hi, List.getElem?_eq_getElem hiv⟩
  | atom he => intro fp hf l hl; rw [he] at hf; cases hf; exact ⟨_, .head _, hl⟩
  | mbInit he => intro fp hf l hl; rw [he] at hf; cases hf; exact ⟨_, .head _, hl⟩
  | expect he => intro fp hf l hl; rw [he] at hf; cases hf; exact ⟨_, .head _, hl⟩
  | copy _ h1 h2 hm =>
    have : ∀ {m : Nat}, m < 2 ^ 20 → m % 2 ^ 32 = m := fun h => Nat.mod_eq_of_lt (by omega)
    constructor
    · intro fp hf l hl; rw [this hm.2.2, h1] at hf; cases hf; exact ⟨_, .head _, List.mem_append.2 (.inl hl)⟩
    · intro fp hf l hl; rw [h2] at hf; cases hf; exact ⟨_, .head _, List.mem_append.2 (.inr hl)⟩
  | _ => trivial

namespace Log
variable {M : Mem} {Pa : E → Prop} {rd : Loc → Prop} {t : Thread k} {I c0 : Nat}

theorem le {j es} (h : Log d runs G n M Pa rd t I c0 j es) : I ≤ j := by induction h <;> omega

theorem lt {j es} (h : Log d runs G n M Pa rd t I c0 j es) (hI : I ≤ n t) : j ≤ n t := by cases h <;> omega

theorem counts (W : World k d T0 runs G n) {j es} (h : Log d runs G n M Pa rd t I c0 j es) : rnd (runs t) j = rnd (runs t) I ∧ cc (runs t) j = cc (runs t) I := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | skip h hj hr hq ih =>
    obtain ⟨-, h2, h3, h4⟩ := hq.shape
    exact ⟨by rw [rnd_succ hr, h4]; simpa using ih.1, by rw [cc_succ hr, h2, h3]; simpa using ih.2⟩
  | act h hj hr hd hc he hx hl hh ih =>
    obtain ⟨-, h2, h3, h4⟩ := hd.shape (words W.set t)
    have e2 := Bool.eq_false_iff.2 fun h => by obtain ⟨s, rfl⟩ := h2.1 h; cases he
    have e3 := Bool.eq_false_iff.2 fun h => by obtain ⟨s, rfl⟩ := h3.1 h; cases he
    have e4 := Bool.eq_false_iff.2 fun h => by obtain ⟨s, rfl⟩ := h4.1 h; cases he
    exact ⟨by rw [rnd_succ hr, e4]; simpa using ih.1, by rw [cc_succ hr, e2, e3]; simpa using ih.2⟩

/-- A record of the log. -/
theorem at_ {j es} (h : Log d runs G n M Pa rd t I c0 j es) {i : Nat} (h1 : I ≤ i) (h2 : i < j) : ∃ r, (runs t)[i]? = some r ∧ i < n t ∧ (Quiet r ∨ ∃ a ans xs, Did (env k d t) (mc (runs t) i) c0 a ans r ∧ cc (runs t) i = c0 ∧ a.ends = false ∧ Effs (env k d t) a ans xs ∧ (∀ x ∈ xs, x ∈ es) ∧ Fed d G Pa rd t i a ∧ ∀ x ∈ xs, Held M x) := by
  induction h with
  | nil => omega
  | skip h hj hr hq ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact ih h2
    · exact ⟨_, hr, hj, .inl hq⟩
  | act h hj hr hd hc he hx hl hh ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · obtain ⟨r, h3, h4, h5⟩ := ih h2
      refine ⟨r, h3, h4, h5.imp_right ?_⟩
      rintro ⟨a, ans, xs, g1, g2, g3, g4, g5, g6⟩
      exact ⟨a, ans, xs, g1, g2, g3, g4, fun x hx => List.mem_append.2 (.inl (g5 x hx)), g6⟩
    · exact ⟨_, hr, hj, .inr ⟨_, _, _, hd, hc, he, hx, fun x hx => List.mem_append.2 (.inr hx), hl, hh⟩⟩

/-- An entry of the log. -/
theorem of_mem {j es} (h : Log d runs G n M Pa rd t I c0 j es) {x : Eff} (hx : x ∈ es) : ∃ i, I ≤ i ∧ i < j ∧ i < n t ∧ ∃ r a ans xs, (runs t)[i]? = some r ∧ Did (env k d t) (mc (runs t) i) c0 a ans r ∧ cc (runs t) i = c0 ∧ a.ends = false ∧ Effs (env k d t) a ans xs ∧ x ∈ xs ∧ Held M x := by
  induction h with
  | nil => cases hx
  | skip h hj hr hq ih => obtain ⟨i, h1, h2, h3⟩ := ih hx; exact ⟨i, h1, by omega, h3⟩
  | act h hj hr hd hc he hy hl hh ih =>
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, h1, h2, h3⟩ := ih hx; exact ⟨i, h1, by omega, h3⟩
    · exact ⟨_, h.le, by omega, hj, _, _, _, _, hr, hd, hc, he, hy, hx, hh _ hx⟩

theorem skips {j es} (h : Log d runs G n M Pa rd t I c0 j es) {j' : Nat} (hj : j ≤ j') (hn : j' ≤ n t) (hr : j' ≤ (runs t).length) (hq : ∀ i, j ≤ i → i < j' → ∀ r, (runs t)[i]? = some r → Quiet r) : Log d runs G n M Pa rd t I c0 j' es := by
  induction hj with
  | refl => exact h
  | @step q hq' ih =>
    have := ih (by omega) (by omega) fun i h1 h2 => hq i h1 (by omega)
    exact this.skip (by omega) (List.getElem?_eq_getElem (by omega)) (hq q hq' (by omega) _ (List.getElem?_eq_getElem (by omega)))

/-- What the thread wrote so far is in the log. -/
theorem wrote (W : World k d T0 runs G n) {j es} (h : Log d runs G n M Pa rd t I c0 j es) {i : Nat} {w : E} {l : Loc} (hw : WriteAt d runs G n w l t i) (h1 : I ≤ i) (h2 : i < j) : ∃ x ∈ es, l ∈ x.locs := by
  obtain ⟨r, hr, -, hq | ⟨a, ans, xs, hd, hc, he, hx, hs, -⟩⟩ := h.at_ h1 h2
  · exact (hw.into W hr (R := fun _ => False) (.quiet hq)).elim
  · obtain ⟨x, h3, h4⟩ := hw.into W hr (R := fun l => ∃ x ∈ xs, l ∈ x.locs) (.did (by rw [hc]; exact hd) hx.into)
    exact ⟨x, hs x h3, h4⟩
end Log

/-! ## What a phase starts from -/

/-- **A phase of block `c`**: where its threads stand, what the memory holds, where they may write whatever they are told. -/
structure Hyp (k : KLaunch) (d : KDecoded) (T0 : Thread k → Tree) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (M0 : Mem) (Inp : Loc → Prop) (Gx D : Nat → Loc → Prop)
    (X : Loc → Prop) (S : Nat → Nat → Option (List Nat)) (c b σ : Nat) (I : Thread k → Nat) (L0 : Nat → List Nat) (m0 : Nat → Nat) (Ts : Thread k → Tree) (M : Mem) (R : Thread k → Loc → Prop) (A : Loc → Prop) (x : Fp) (v r : Nat) : Prop where
  ru : Rules k d T0 runs G n M0 Inp Gx D
  bg : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∨ Gone runs n b σ I m0 t
  mem : MemOK G (Past runs G c b σ) (Later runs G c b σ) c M
  word : x = [] ∨ M.word [] x = some v ∧ v + 1024 * r < 2 ^ 32
  atoms : ∀ l, IsB l → A l ∨ l ∈ x → Clear k d runs G n Gx D c b σ l ∧ ∀ t : Thread k, t.1.val = c → ¬R t l
  free : ∃ (M1 : Mem) (I1 : Loc → Prop), (∀ t : Thread k, t.1.val = c → ∀ {j m c' : Nat} {r : Rec} {a : Act} {ans : List Nat}, I t ≤ j → j < n t → rnd (runs t) j = b → cc (runs t) j = 2 * σ → (runs t)[j]? = some r → Did (env k d t) m c' a ans r → a.told (env k d t) M1 I1 ans) ∧
    ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t → Free (env k d t) M1 I1 (R t) A x (v + 1024 * r) r (Ts t)

section
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

theorem Hyp.small {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {i : Nat} (hi : i ≤ n t) (h1 : rnd (runs t) i = b) (h2 : cr (runs t) i = σ) : Small runs I x (v + 1024 * r) t i := by
  have W := H.ru.world
  rcases H.word with h | ⟨h3, h4⟩
  · -- no atomic is at no place
    intro j w hI hj hr
    exfalso
    subst h
    rcases W.desc hr with h | h | h | h
    · have := h.isAtom; cases this
    · obtain ⟨op, p, v', rfl⟩ := h.isAtom rfl
      generalize hrr : xrec [] w = r1 at h
      cases h with
      | atomNot => cases hrr
      | atom hby =>
        simp only [xrec, StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq] at hrr
        exact bytes_ne hby hrr.1.symm
    · cases h
    · cases h
  · have hB : ∀ l ∈ x, IsB l := fun l hl => by
      obtain ⟨y, hy⟩ := word_num h3 l hl
      have := H.mem l; rw [hy] at this; exact this.2.1
    obtain ⟨M1, I1, hto, hfree⟩ := H.free
    exact ticker H.ru H.bg H.mem hto h3 h4 hfree (fun l hl t hc => (H.atoms l (hB l hl) (.inr hl)).2 t hc) (fun l hl => (H.atoms l (hB l hl) (.inr hl)).1) t hc hb i hi h1 h2

/-- **Where the phase's writes are**: an atomic's at a word for atomics, all others where their thread may store. -/
theorem Hyp.writes {w : E} {l : Loc} {t : Thread k} {j : Nat} (hB : IsB l) (hw : WriteAt d runs G n w l t j) (hc : t.1.val = c) (h1 : rnd (runs t) j = b) (h2 : cr (runs t) j = σ) :
    I t ≤ j ∧ Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∧ ∃ r' a ans, (runs t)[j]? = some r' ∧ Did (env k d t) (mc (runs t) j) (cc (runs t) j) a ans r' ∧ cc (runs t) j = 2 * σ ∧
      ((A l ∨ l ∈ x) ∧ a.isAtom = true ∨ R t l ∧ a.isAtom = false) := by
  have W := H.ru.world
  obtain ⟨hI, hb, r', q, L, a, K, ans, hr, hv, hqj, hd, hcc, hm, hinto, hq⟩ := write_node H.ru H.bg hB hw hc h1 h2
  have hin := hw.of.2
  refine ⟨hI, hb, r', a, ans, hr, hd, hcc, ?_⟩
  have hq1 := rnd_mono (runs t) hqj
  have hq2 := rnd_mono (runs t) (hv.stand H.ru.told hb.stand).2.1
  have hq3 := hb.bars
  obtain ⟨M1, I1, hto, hfree⟩ := H.free
  obtain ⟨r3, hfr, -⟩ := fine_vis H.ru (H.word.imp_right fun h => h.2.le) hb (hto t hc) (hfree t hc hb) hv (by omega) ((H.small hc hb hin.le h1 h2).mono hqj)
  rcases hfr with h | ⟨h, -⟩ | ⟨p, rfl, h5, -, -⟩
  · cases a <;> simp [Act.ends] at h <;> simp [Act.meets] at hm
  · have := hinto _ h
    split at this
    · exact .inl ⟨.inl this.1, ‹_›⟩
    · exact .inr ⟨this, Bool.eq_false_iff.2 ‹¬_›⟩
  · refine .inl ⟨.inr ?_, rfl⟩
    exact hinto (· ∈ x) fun fp hf l hl => by rw [h5] at hf; cases hf; exact hl

/-- Where thread `t` may load. -/
def Rd (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Gx D : Nat → Loc → Prop) (c b σ : Nat) (R : Thread k → Loc → Prop) (A : Loc → Prop) (x : Fp) (t : Thread k) (l : Loc) : Prop :=
  Clear k d runs G n Gx D c b σ l ∧ ¬A l ∧ l ∉ x ∧ ∀ t' : Thread k, t'.1.val = c → t' ≠ t → ¬R t' l

omit H in
theorem elems_len {e : Env Reg Loc} {sp : Win} {w m a : Nat} {fps : List Fp} (h : e.elems sp w m a = some fps) : fps.length = m ∧ ∀ fp ∈ fps, fp.length = w := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  refine ⟨by simpa using (mapM_getElem? h).1, fun fp hf => ?_⟩
  obtain ⟨i, -, hi⟩ := mapM_mem h fp hf
  simpa using (mapM_getElem? hi).1

/-- **What thread `t` reads where it may load, and has not written, is past.** -/
theorem Hyp.rd_source {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {Pa : E → Prop} {rd : Loc → Prop} {j : Nat} {es : List Eff} (hL : Log d runs G n M Pa rd t (I t) (2 * σ) j es) (hj : j < n t) {k' : Nat} {fp : Fp} {o : Op Empty .thread} {e w : E} {l : Loc}
    (he : G.ev e = .own t (t, j) k' (.acc ⟨fp, o⟩)) (hk : k' < 2) (hcc : cc (runs t) j = 2 * σ) (hnw : ∀ w l, ¬WriteAt d runs G n w l t j) (hl : Rd k d runs G n Gx D c b σ R A x t l) (hes : ∀ x ∈ es, l ∉ x.locs) (hrf : G.rf w l e) : Past runs G c b σ w := by
  have W := H.ru.world
  obtain ⟨hc1, hc2⟩ := hL.counts W
  have hbar : rnd (runs t) j = b := hc1.trans hb.bars
  obtain ⟨hcl, hA, hx, hR⟩ := hl
  rcases source H.ru he hk hc hbar hcc hcl.toOpen (fun h h' => hcl.early h (by omega)) hrf with h | ⟨t', i, hw, hc', h1, h2⟩
  · exact h
  exfalso
  obtain ⟨hI, -, -, -, -, -, -, -, ⟨h | h, -⟩ | ⟨h, -⟩⟩ := H.writes hcl.byte hw hc' h1 h2
  · exact hA h
  · exact hx h
  by_cases ht : t' = t
  swap
  · exact hR t' hc' ht h
  subst ht
  rcases Nat.lt_trichotomy i j with h3 | rfl | h3
  · obtain ⟨x, h4, h5⟩ := hL.wrote W hw hI h3; exact hes x h4 h5
  · exact hnw w l hw
  · cases hcp : hw with
    | own he' => exact W.adm.not_cause_rf hrf (W.cause_po he he' (.inl h3))
    | copy _ _ _ _ hj' hc3 =>
      obtain ⟨h6, h7, h8⟩ := H.ru.once hw (by intro y h; rcases hc3 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h] at h' <;> cases h')
      rw [hc'] at h8; exact hcl.early (by omega) (by omega) h8

/-- The copies whose signal thread `t` has waited for by its record `j` come before its later accesses, and before those past the phase. -/
def PolOK (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (c b σ : Nat) (t : Thread k) (j : Nat) (es : List Eff) : Prop := ∀ mb, .pol mb ∈ es → ∀ (w s i rd : E) (tx : Int) (vs : Val) (t' : Thread k) (q : Nat), Past runs G c b σ s → G.ev w = .unit i ⟨G.fp w, .copy rd⟩ → (∀ l ∈ G.fp w, G.space l ≠ .tmem) →
  G.ev s = .unit i (.signal mb (.mb 0 tx) vs) → G.ev i = .own t' (t', q) 0 (.issue .bulkMb) → ∀ (y : E) (ty : Thread k) (jy k' : Nat) (fp : Fp) (o : Op Empty .thread), G.ev y = .own ty (ty, jy) k' (.acc ⟨fp, o⟩) →
    (ty = t ∧ j ≤ jy ∨ ty.1.val = c ∧ b < rnd (runs ty) jy ∨ rw_ k ty.1 = rw_ k c ∧ σ < cr (runs ty) jy) → G.Cause w y

/-- **A wait at an mbarrier.** -/
theorem Hyp.poll_ok {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {j : Nat} {es : List Eff} (hL : Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es) (hj : j < n t) (hcc : cc (runs t) j = 2 * σ)
    (hp : PolOK runs G c b σ t j es) {mb : Fp} (hne : mb ≠ []) (harm : ∀ l ∈ mb, M l = .armed mb) (hrd : ∀ l ∈ mb, Rd k d runs G n Gx D c b σ R A x t l ∧ ∀ x ∈ es, l ∉ x.locs) {v1 v2 : Val}
    (hr0 : (runs t)[j]? = some ⟨[[.acc ⟨mb, .read (.strong .relaxed .cta) (.test (.parity false)) v1⟩], [.acc ⟨mb, .read (.strong .acquire .cta) (.wait (.parity false)) v2⟩]], []⟩) (hnw : ∀ w l, ¬WriteAt d runs G n w l t j) :
    PolOK runs G c b σ t (j + 1) (es ++ [.pol mb]) := by
  classical
  have W := H.ru.world
  intro mb' hm w s i rd tx vs t' q hws hw hB hs hi y ty jy k' fp o hy hr
  have hr' : ty = t ∧ j ≤ jy ∨ ty.1.val = c ∧ b < rnd (runs ty) jy ∨ rw_ k ty.1 = rw_ k c ∧ σ < cr (runs ty) jy := hr.imp_left fun h => ⟨h.1, by omega⟩
  rcases List.mem_append.1 hm with hm | hm
  · exact hp mb' hm w s i rd tx vs t' q hws hw hB hs hi y ty jy k' fp o hy hr'
  obtain rfl : mb' = mb := by simpa using hm
  obtain ⟨hc1, hc2⟩ := hL.counts W
  have hcr := W.cr_eq (t := t) (i := j)
  have hbar : rnd (runs t) j = b := hc1.trans hb.bars
  obtain ⟨p, hp'⟩ := W.event (x := .acc ⟨mb', .read (.strong .acquire .cta) (.wait (.parity false)) v2⟩) (k' := 1) (j := 0) hj (by simp [ownAt, hr0])
  have hlat : Later runs G c b σ p := .mk hp' hc hbar.ge (by omega)
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hne
  have hcell := H.mem l0
  rw [harm l0 hl0] at hcell
  obtain ⟨cnt, w0, a0, -, hA⟩ := hcell
  have hpsrc : ∀ w l, G.rf w l p → Past runs G c b σ w := fun w l hrf => by
    have hl : l ∈ mb' := by have := (W.adm.wf.rf_wf w l p hrf).2.2.2; simpa [Exec.In, Exec.fp, hp', Ev.fp] using this
    exact H.rd_source hc hb hL hj hp' (by decide) hcc hnw (hrd l hl).1 (hrd l hl).2 hrf
  have hinit : ∀ w', G.IsInit w' → (∃ l ∈ mb', G.In w' l) → (G.wv w').obj = false := by
    rintro w' ⟨l', v', hw'⟩ ⟨l, hl, hin⟩
    obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, hw'] using hin
    have : G.wv w' = v' := by simp [Exec.wv, hw']
    rw [this, W.up.initial_value hw']; exact init_plain (hrd l hl).1.1.byte
  obtain ⟨hobs, hms⟩ := poll_sees W.adm hA hne hp' hlat ((W.up.own_cta hp').trans hc) hpsrc hinit hs hws
  obtain ⟨hsw, hsr, hsf, hso, hsrel, -⟩ := sig_facts hs
  have hcomp := Copy.unit_completes (sg := s) hi rfl hw rfl hs rfl
  refine bulk_reaches W.adm hcomp.1 hB hcomp.2 hsrel hobs hms hp' (by simp [Exec.acq, Exec.acc?, hp', Op.acq]) ?_ (W.generic hy)
  rcases hr with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (W.causalPo hp' hy (.inl (by omega))).base
  · exact W.base_bar hp' hy (by decide) (Fin.ext (by rw [hc, h])) (by omega)
  · exact W.base_clu hp' hy (by decide) (by rw [hc, h]) (by omega) (by omega)
end
end Lachesis.TopK
