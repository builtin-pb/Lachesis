import Kernels.TopK.Log

/-! # A lane follows what the phase says of it -/

namespace Lachesis.TopK
open Front Exec Phased World

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- **The past writes at a byte that thread `t` may load come before the load**, a copy's for its wait; and the last of them left what the memory says. -/
theorem Hyp.before {t : Thread k} (hc : t.1.val = c) {j : Nat} {es : List Eff} (hbar : rnd (runs t) j = b) (hcc : cc (runs t) j = 2 * σ)
    (hp : PolOK runs G c b σ t j es) {k' : Nat} {fp : Fp} {o : Op Empty .thread} {e : E} {l : Loc} (he : G.ev e = .own t (t, j) k' (.acc ⟨fp, o⟩)) {y : Nat} (hy : (M l).get (polled es) = some y) :
    IsB l ∧ (∀ w, Past runs G c b σ w → G.Writes w → G.In w l → G.IsInit w ∨ G.Cause w e) ∧ Left G (Past runs G c b σ) l y := by
  have W := H.ru.world
  have hcr := W.cr_eq (t := t) (i := j)
  have hlat : Later runs G c b σ e := .mk he hc hbar.ge (by omega)
  have hcell := H.mem l
  unfold Cell.get at hy
  split at hy
  · rename_i b' hM
    cases hy
    rw [hM] at hcell
    exact ⟨hcell.2.1, fun w h1 h2 h3 => (hcell.1 w h1 h2 h3).2.imp_right fun h => h e hlat, hcell.2⟩
  · rename_i mb b' hM
    split at hy
    · cases hy
      rename_i hm
      rw [hM] at hcell
      have hm : .pol mb ∈ es := by
        obtain ⟨z, h1, h2⟩ := List.mem_filterMap.1 hm
        cases z <;> simp at h2; subst h2; exact h1
      obtain ⟨hIB, w0, s, i, t1, q, vs, tx, rd, h1, h2, hB0, h3, h4, h5, h6, h7, h8⟩ := hcell
      have hB : ∀ l ∈ G.fp w0, G.space l ≠ .tmem := fun l hl h => by have := space_bits W.set W.up.space (hB0 l hl); rw [h] at this; cases this
      have hcw := hp mb hm w0 s i rd tx vs t1 q h2 h5 hB h6 h7 e t j k' fp o he (.inl ⟨rfl, le_rfl⟩)
      have hw0 : G.Writes w0 := by simp [Exec.Writes, Exec.acc?, h5, Op.writes]
      refine ⟨hIB, fun w g1 g2 g3 => ?_, hIB, w0, h1, hw0, h3, h4, fun w' g1 g2 g3 => (h8 w' g1 g2 g3).imp_right fun h => h.1⟩
      rcases h8 w g1 g2 g3 with rfl | ⟨-, -, h⟩
      · exact .inr hcw
      · exact h.imp_right fun h => h e hlat
    · cases hy
  · cases hy

/-- **What a byte that thread `t` may load gives.** -/
theorem Hyp.byte {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {j : Nat} {es : List Eff} (hL : Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es) (hj : j < n t) (hcc : cc (runs t) j = 2 * σ)
    (hp : PolOK runs G c b σ t j es) {k' : Nat} {fp : Fp} {o : Op Empty .thread} {e w : E} {l : Loc} (he : G.ev e = .own t (t, j) k' (.acc ⟨fp, o⟩)) (hk : k' < 2) (hnw : ∀ w l, ¬WriteAt d runs G n w l t j)
    (hl : Rd k d runs G n Gx D c b σ R A x t l) (hes : ∀ x ∈ es, l ∉ x.locs) (hrf : G.rf w l e) {y : Nat} (hy : (M l).get (polled es) = some y) : Byte G w l y := by
  have W := H.ru.world
  obtain ⟨hc1, hc2⟩ := hL.counts W
  have hcr := W.cr_eq (t := t) (i := j)
  have hbar : rnd (runs t) j = b := hc1.trans hb.bars
  have hw := H.rd_source hc hb hL hj he hk hcc hnw hl hes hrf
  have hne := past_ne (c := c) (b := b) (σ := σ) he (fun _ => hbar.ge) (fun _ => by omega)
  obtain ⟨-, h1, -, w0, h2, h3, h4, h5, h6⟩ := H.before hc hbar hcc hp he hy
  obtain ⟨hww, -, hwl, -⟩ := W.adm.wf.rf_wf w l e hrf
  rcases h6 w hw hww hwl with rfl | hco
  · exact h5
  exfalso
  have hne0 : w0 ≠ w := by rintro rfl; exact W.adm.wf.co_irrefl _ hco
  rcases h1 w0 h2 h3 h4 with hi | hc
  · exact W.adm.co_cycle hco (W.adm.wf.co_init w0 w hi hww ⟨l, h4, hwl⟩ hne0)
  · exact W.adm.co_cycle hco (W.adm.co_of_cause_rf hrf h3 h4 hne0 (hne _ h2) hc)

/-- **A load is told what the memory holds.** -/
theorem Hyp.load {t : Thread k} (hc : t.1.val = c) (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) {j : Nat} {es : List Eff} (hL : Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t (I t) (2 * σ) j es) (hj : j < n t) (hcc : cc (runs t) j = 2 * σ)
    (hp : PolOK runs G c b σ t j es) {sp : Win} {w m a : Nat} {fps : List Fp} {vs ans : List Nat} {r0 : Rec} (he : (env k d t).elems sp w m a = some fps) (hv : fps.mapM (M.word (polled es)) = some vs)
    (hrd : ∀ fp ∈ fps, ∀ l ∈ fp, Rd k d runs G n Gx D c b σ R A x t l ∧ ∀ x ∈ es, l ∉ x.locs) (hr : (runs t)[j]? = some r0) (hd : Did (env k d t) (mc (runs t) j) (2 * σ) (.ld sp w m a) ans r0) :
    ans = vs ∧ Fed d G (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x t) t j (.ld sp w m a) := by
  have W := H.ru.world
  have hnw : ∀ w l, ¬WriteAt d runs G n w l t j := fun w' l h => h.into W hr (R := fun _ => False) (.did (a := .ld sp w m a) (hcc ▸ hd) trivial)
  obtain ⟨hlen, hlw⟩ := elems_len he
  have read {e : E} {fp : Fp} {v' : Val} (hev : G.ev e = .own t (t, j) 0 (.acc ⟨fp, .read .weak .ret v'⟩)) (hf : fp ∈ fps) {y : Nat} (hy : M.word (polled es) fp = some y) : v' = .num y ∧ y < 256 ^ fp.length ∧ (∀ w l, G.rf w l e → ∃ x, G.wv w = .num x) ∧ ∀ w, ∀ l ∈ fp, Past runs G c b σ w → G.Writes w → G.In w l → G.IsInit w ∨ G.Cause w e := by
    have hfp : G.fp e = fp := by simp [Exec.fp, hev, Ev.fp]
    have hby {l : Loc} (hl : l ∈ fp) {z : Nat} (hz : (M l).get (polled es) = some z) {w : E} (hrf : G.rf w l e) : Byte G w l z := H.byte hc hb hL hj hcc hp hev (by decide) hnw (hrd fp hf l hl).1 (hrd fp hf l hl).2 hrf hz
    obtain ⟨h1, h2⟩ := word_read W.adm (r := e) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads]) hfp (fun l hl => space_bits W.set W.up.space (hrd fp hf l hl).1.1.byte) hy fun l hl z hz w hrf => hby hl hz hrf
    have at_ {l : Loc} (hl : l ∈ fp) : ∃ z, (M l).get (polled es) = some z := by
      obtain ⟨bs, h3, -⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
      obtain ⟨h4, h5⟩ := mapM_getElem? h3
      have h6 := h5 i
      rw [hi, Option.bind_some, List.getElem?_eq_getElem (by rw [h4]; exact (List.getElem?_eq_some_iff.1 hi).1)] at h6
      exact ⟨_, h6⟩
    refine ⟨by simpa [Exec.rv, Exec.acc?, hev, Op.rv?] using h1, h2, fun w l hrf => ?_, fun w l hl g1 g2 g3 => ?_⟩
    · have hl : l ∈ fp := by rw [← hfp]; exact (W.adm.wf.rf_wf w l e hrf).2.2.2
      obtain ⟨z, h6⟩ := at_ hl
      obtain ⟨_, m, _, h7, _⟩ := hby hl h6 hrf
      exact ⟨m, h7⟩
    · obtain ⟨z, h6⟩ := at_ hl
      exact (H.before hc ((hL.counts W).1.trans hb.bars) hcc hp hev h6).2.1 w g1 g2 g3
  have word {i : Nat} {fp : Fp} (hi : fps[i]? = some fp) : ∃ y, vs[i]? = some y ∧ M.word (polled es) fp = some y := by
    obtain ⟨h4, h5⟩ := mapM_getElem? hv
    have h6 := h5 i
    have hlt : i < vs.length := by rw [h4]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [hi, Option.bind_some, List.getElem?_eq_getElem hlt] at h6
    exact ⟨_, List.getElem?_eq_getElem hlt, h6⟩
  cases hd with
  | ldNot h => rw [he] at h; cases h
  | @ld _ _ _ _ fps' cs he' hl hcs =>
    rw [he] at he'; cases he'
    have ev {i : Nat} {fp : Fp} {v' : Val} {q : Nat} (hi : fps[i]? = some fp) (hq : cs[i]? = some (v', q)) : ∃ e, G.ev e = .own t (t, j) 0 (.acc ⟨fp, .read .weak .ret v'⟩) := by
      refine W.event (k' := 0) (j := i) hj ?_
      simp only [ownAt, hr, Option.bind_some, List.getElem?_cons_zero, List.getElem?_map]
      rw [show (fps.zip cs)[i]? = some (fp, (v', q)) from List.getElem?_zip_eq_some.2 ⟨hi, hq⟩]; rfl
    refine ⟨?_, fun fps'' he'' => ?_⟩
    · apply List.ext_getElem?
      intro i
      rw [List.getElem?_map]
      cases hi : fps[i]? with
      | none =>
        have h1 := List.getElem?_eq_none_iff.1 hi
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [(mapM_getElem? hv).1]; omega)]; rfl
      | some fp =>
        obtain ⟨y, h1, h2⟩ := word hi
        have hlt : i < cs.length := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
        obtain ⟨⟨v', q⟩, hq⟩ : ∃ q, cs[i]? = some q := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨e, hev⟩ := ev hi hq
        have hf := List.mem_of_getElem? hi
        obtain ⟨rfl, h3, -⟩ := read hev hf h2
        have h4 : q = y % 2 ^ (8 * w) := hcs _ (List.mem_of_getElem? hq)
        rw [h1, hq, h4, Nat.mod_eq_of_lt (by rw [hlw fp hf] at h3; rw [pow_mul]; exact h3)]; rfl
    · rw [he] at he''; cases he''
      refine ⟨fun fp hf l hl => (hrd fp hf l hl).1, fun e fp v' hev => ?_⟩
      -- the event's place in the record
      obtain ⟨_, q, _, h0, -, hr', hx, -⟩ := W.own hev
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨⟨f, v'', z⟩, h1, h2⟩ := hx
      cases h2
      have hi := (List.getElem?_zip_eq_some.1 h1).1
      obtain ⟨y, -, h2⟩ := word hi
      exact (read hev (List.mem_of_getElem? hi) h2).2.2
end Lachesis.TopK
