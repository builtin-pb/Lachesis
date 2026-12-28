import Kernels.TopK.Run

/-! # A counter's exact bound, by what the threads load in the phase

`ticker` bounds what a thread is told at a word that the phase only adds ones to by what a thread might add whatever it is told. Here a load of a place that nobody writes in the phase is known to give what the memory says, and each thread has a bound of its own.
-/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

section
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- A place that holds a number and that no thread may write in the phase. -/
def Fixed (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Gx D : Nat → Loc → Prop) (c b σ : Nat) (R : Thread k → Loc → Prop) (A : Loc → Prop) (x : Fp) (M : Mem) (l : Loc) : Prop :=
  Clear k d runs G n Gx D c b σ l ∧ ¬A l ∧ l ∉ x ∧ (∀ t' : Thread k, t'.1.val = c → ¬R t' l) ∧ ∃ y, M l = .num y

omit H in
/-- What a thread is told where it loads numbers that only the past wrote. -/
theorem told_past (Ru : Rules k d T0 runs G n M0 Inp Gx D) (hM : MemOK G (Past runs G c b σ) (Later runs G c b σ) c M) {Inx : Loc → Prop} {t : Thread k} (hc : t.1.val = c) (hnum : ∀ l, Inx l → ∃ y, M l = .num y)
    (hsrc : ∀ {j k' : Nat} {fp : Fp} {o : Op Empty .thread} {e w : E} {l : Loc}, G.ev e = .own t (t, j) k' (.acc ⟨fp, o⟩) → k' < 2 → rnd (runs t) j = b → cc (runs t) j = 2 * σ → Inx l → G.rf w l e → Past runs G c b σ w) {j m c' : Nat} {r0 : Rec} {a : Act} {ans : List Nat} (hI : I t ≤ j) (hj : j < n t) (hbar : rnd (runs t) j = b) (hcc : cc (runs t) j = 2 * σ)
    (hr : (runs t)[j]? = some r0) (hd : Did (env k d t) m c' a ans r0) : a.told (env k d t) M Inx ans := by
  have W := Ru.world
  refine ⟨hd.answers, ?_⟩
  cases a with
  | mapa a r =>
    intro x hx
    cases hd with
    | mapa h => rw [h] at hx; cases hx; rfl
    | mapaNot h => rw [h] at hx; cases hx
  | pick o vs => cases hd with | pick h => exact ⟨_, rfl, h⟩
  | ld sp w m a =>
    intro fps he hinp
    suffices hs : fps.mapM (M.word []) = some ans from fun vs hvs => Option.some.inj (hs.symm.trans hvs)
    cases hd with
    | ldNot h => rw [he] at h; cases h
    | @ld _ _ _ _ fps' cs h hl hcs =>
      rw [he] at h; cases h
      obtain ⟨hlen, hlw⟩ := elems_len he
      have hget {i : Nat} {fp : Fp} (hi : fps[i]? = some fp) : ∃ v x, cs[i]? = some (v, x) ∧ M.word [] fp = some x := by
        have hi' : i < cs.length := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
        obtain ⟨⟨v', q⟩, hq⟩ : ∃ y, cs[i]? = some y := ⟨_, List.getElem?_eq_getElem hi'⟩
        refine ⟨v', q, hq, ?_⟩
        have hfm := List.mem_of_getElem? hi
        obtain ⟨e, hev⟩ := W.event (k' := 0) (j := i) (x := .acc ⟨fp, .read .weak .ret v'⟩) hj (by
          simp only [ownAt, hr, Option.bind_some, List.getElem?_cons_zero, List.getElem?_map]
          rw [show (fps.zip cs)[i]? = some (fp, (v', q)) from List.getElem?_zip_eq_some.2 ⟨hi, hq⟩]; rfl)
        have hfp : G.fp e = fp := by simp [Exec.fp, hev, Ev.fp]
        obtain ⟨y, hy⟩ : ∃ y, M.word [] fp = some y := by
          obtain ⟨bs, hbs⟩ : ∃ bs, fp.mapM (fun l => (M l).get []) = some bs := ⟨_, mapM_some (g := fun l => match M l with | .num y => y | _ => 0) fun l hl => by obtain ⟨y, hy⟩ := hnum l (hinp fp hfm l hl); rw [hy]; rfl⟩
          exact ⟨_, by unfold Mem.word; rw [hbs]; rfl⟩
        have hb2 := base_value Ru hev (by decide) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads]) hc hbar hcc hM hy fun w l hrf => by
          have hl : l ∈ fp := by rw [← hfp]; exact (W.adm.wf.rf_wf w l e hrf).2.2.2
          exact hsrc hev (by decide) hbar hcc (hinp fp hfm l hl) hrf
        have h3 : v' = .num y := by have := hb2.1; simpa [Exec.rv, Exec.acc?, hev, Op.rv?] using this
        subst h3
        have h4 : q = y % 2 ^ (8 * w) := hcs _ (List.mem_of_getElem? hq)
        rw [h4, Nat.mod_eq_of_lt (by have := hb2.2; rw [hlw fp hfm] at this; rw [pow_mul]; exact this)]; exact hy
      clear hj hr hinp he hI hbar hcc
      have hl' : cs.length = fps.length := by omega
      clear hl hlen hlw hcs
      induction fps generalizing cs with
      | nil => obtain rfl := List.length_eq_zero_iff.1 hl'; rfl
      | cons fp fps ih =>
        obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl'
        obtain ⟨v, x, h1, h2⟩ := hget (i := 0) rfl
        simp at h1; subst h1
        rw [List.mapM_cons, h2, Option.bind_eq_bind, Option.bind_some, ih (fun {i fp} hi => hget (i := i + 1) hi) (by simpa using hl')]; rfl
  | _ => trivial

/-- **What a thread is told in the phase**, where it loads such places. -/
theorem Hyp.telling {Inx : Loc → Prop} {t : Thread k} (hc : t.1.val = c) (hIx : ∀ l, Inx l → Fixed k d runs G n Gx D c b σ R A x M l) {j m c' : Nat} {r0 : Rec} {a : Act} {ans : List Nat} (hI : I t ≤ j) (hj : j < n t) (hbar : rnd (runs t) j = b) (hcc : cc (runs t) j = 2 * σ)
    (hr : (runs t)[j]? = some r0) (hd : Did (env k d t) m c' a ans r0) : a.told (env k d t) M Inx ans :=
  told_past H.ru H.mem hc (fun l hl => (hIx l hl).2.2.2.2) (fun {j k' fp o e w l} hev hk hbar hcc hl hrf => by
    obtain ⟨g1, g2, g3, g4, -⟩ := hIx l hl
    rcases source H.ru hev hk hc hbar hcc g1.toOpen (fun h h' => g1.early h (by omega)) hrf with h | ⟨t', i', hw, hc', h1, h2⟩
    · exact h
    · obtain ⟨-, -, -, -, -, -, -, -, ⟨h | h, -⟩ | ⟨h, -⟩⟩ := H.writes g1.byte hw hc' h1 h2
      exacts [(g2 h).elim, (g3 h).elim, (g4 t' hc' h).elim]) hI hj hbar hcc hr hd

omit H in
/-- **What a thread is told in the phase, by a wide claim**: where all that the threads may write, whatever they are told, is within `W` or adds ones to the word `x`, a load of a number elsewhere gives it. -/
theorem told_wide (Ru : Rules k d T0 runs G n M0 Inp Gx D) (Bg : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∨ Gone runs n b σ I m0 t) (hM : MemOK G (Past runs G c b σ) (Later runs G c b σ) c M) {W Ix : Loc → Prop} {x : Fp} {v r : Nat} (hx : x = [] ∨ M.word [] x = some v ∧ v + 1024 * r < 2 ^ 32) (hxW : ∀ l ∈ x, ¬W l) (hxc : ∀ l ∈ x, Clear k d runs G n Gx D c b σ l)
    (hW : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t → Free (env k d t) M0 Inp W W x (v + 1024 * r) r (Ts t)) (hIx : ∀ l, Ix l → ¬W l ∧ l ∉ x ∧ Clear k d runs G n Gx D c b σ l ∧ ∃ y, M l = .num y)
    (t : Thread k) (hc : t.1.val = c) {j m c' : Nat} {r0 : Rec} {a : Act} {ans : List Nat} (hI : I t ≤ j) (hj : j < n t) (hbar : rnd (runs t) j = b) (hcc : cc (runs t) j = 2 * σ) (hr : (runs t)[j]? = some r0) (hd : Did (env k d t) m c' a ans r0) : a.told (env k d t) M Ix ans :=
  told_past Ru hM hc (fun l hl => (hIx l hl).2.2.2) (fun {j k' fp o e w l} hev hk hbar hcc hl hrf => by
    have W' := Ru.world
    obtain ⟨g1, g0, g2, -⟩ := hIx l hl
    rcases source Ru hev hk hc hbar hcc g2.toOpen (fun h h' => g2.early h (by omega)) hrf with h | ⟨t', i', hw, hc', h1, h2⟩
    · exact h
    exfalso
    obtain ⟨hI', hb', r', q, L, act, K, ans, hr', v', hqi, hd', hcc', hm, hinto, hq⟩ := write_node Ru Bg g2.byte hw hc' h1 h2
    have hq1 := rnd_mono (runs t') hqi
    have hq2 := rnd_mono (runs t') (v'.stand Ru.told hb'.stand).2.1
    have hq3 := hb'.bars
    have hsm : Small runs I x (v + 1024 * r) t' q := by
      rcases hx with rfl | ⟨hx, hB⟩
      · -- no atomic is at no place
        intro j w hI hj hr
        exfalso
        rcases W'.desc hr with h | h | h | h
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
      · exact (ticker Ru Bg hM (R := fun _ => W) (fun t hc _ _ _ _ _ _ _ g2 _ _ g5 g6 => Ru.told _ _ _ _ _ _ _ g2 g5 g6) hx hB hW (fun l hl _ _ => hxW l hl) hxc t' hc' hb' i' hw.of.2.le h1 h2).mono hqi
    obtain ⟨r3, hfr, -⟩ := free_vis Ru (hx.imp id fun h => h.2.le) hb' (hW t' hc' hb') v' (by omega) hsm
    rcases hfr with h | ⟨h, -⟩ | ⟨p, rfl, h5, -, -⟩
    · cases act <;> simp [Act.ends] at h <;> simp [Act.meets] at hm
    · have := hinto _ h
      split at this
      · exact g1 this.1
      · exact g1 this
    · exact g0 (hinto (· ∈ x) fun fp hfp l hl => by rw [h5] at hfp; cases hfp; exact hl)) hI hj hbar hcc hr hd

/-- **Every one added in the phase is told less than the start and the threads' bounds together.** -/
theorem Hyp.fine {Inx : Loc → Prop} (hIx : ∀ l, Inx l → Fixed k d runs G n Gx D c b σ R A x M l) {RR AA : Thread k → Loc → Prop} {N : Nat} {r' : Thread k → Nat} (hx : M.word [] x = some v) (hB : v + N < 2 ^ 32)
    (hF : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t → Free (env k d t) M Inx (RR t) (AA t) x (v + N) (r' t) (Ts t)) (hN : ∀ s : Finset (Thread k), (∀ t ∈ s, t.1.val = c) → s.sum r' ≤ N) :
    ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t → ∀ i, i ≤ n t → rnd (runs t) i = b → cr (runs t) i = σ → Small runs I x (v + N) t i := by
  have W := H.ru.world
  have Ru := H.ru
  have Bg := H.bg
  have hM := H.mem
  have hcl : ∀ l ∈ x, Clear k d runs G n Gx D c b σ l := fun l hl => (H.atoms l (by obtain ⟨y, hy⟩ := word_num hx l hl; have := H.mem l; rw [hy] at this; exact this.2.1) (.inr hl)).1
  have hR : ∀ l ∈ x, ∀ t : Thread k, t.1.val = c → ¬R t l := fun l hl => (H.atoms l (hcl l hl).byte (.inr hl)).2
  set B := v + N with hBdef
  -- an event that adds one to `x` in the phase
  let One (e : E) : Prop := ∃ (t : Thread k) (j : Nat) (w : Val), G.ev e = .own t (t, j) 0 (.acc ⟨x, atomOp (.alu (.add 32)) 1 w⟩) ∧ t.1.val = c ∧ I t ≤ j ∧ rnd (runs t) j = b ∧ cr (runs t) j = σ ∧ j < n t ∧ (runs t)[j]? = some (xrec x w)
  obtain ⟨O, hO⟩ : ∃ O : Finset E, ∀ e, e ∈ O ↔ One e := ⟨(W.up.finite_own (Q := One) fun e ⟨t, j, w, h, _⟩ => ⟨t, _, _, _, h⟩).toFinset, fun _ => by simp⟩
  let Big (e : E) : Prop := ¬∃ m, G.rv e = .num m ∧ m < B
  have rv {e : E} {t q k' w} (h : G.ev e = .own t q k' (.acc ⟨x, atomOp (.alu (.add 32)) 1 w⟩)) : G.rv e = w := by simp [Exec.rv, Exec.acc?, h, atomOp, Op.rv?]
  -- what is not small is an event
  have mk {t : Thread k} {j : Nat} {w : Val} (hc : t.1.val = c) (hI : I t ≤ j) (h1 : rnd (runs t) j = b) (h2 : cr (runs t) j = σ) (hj : j < n t) (hr : (runs t)[j]? = some (xrec x w)) : ∃ e ∈ O, G.ev e = .own t (t, j) 0 (.acc ⟨x, atomOp (.alu (.add 32)) 1 w⟩) := by
    obtain ⟨e, he⟩ := W.event hj (show ownAt runs t j 0 0 = some (.acc ⟨x, atomOp (.alu (.add 32)) 1 w⟩) by simp [ownAt, hr, xrec])
    exact ⟨e, (hO e).2 ⟨t, j, w, he, hc, hI, h1, h2, hj, hr⟩, he⟩
  have mono {t : Thread k} {j i : Nat} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) (hI : I t ≤ j) (hj : j ≤ i) (h1 : rnd (runs t) i = b) (h2 : cr (runs t) i = σ) : rnd (runs t) j = b ∧ cr (runs t) j = σ := by
    have h3 := rnd_mono (runs t) hI; have h4 := rnd_mono (runs t) hj; have h5 := cr_mono (rs := runs t) hI; have h6 := cr_mono (rs := runs t) hj
    have h7 := hb.bars; have h8 := W.cr_eq (t := t) (i := I t); have h9 := hb.stand.cur.cc
    omega
  suffices H : ∀ e ∈ O, ¬Big e by
    intro t hc hb i hi h1 h2 j w hI hj hr
    obtain ⟨h3, h4⟩ := mono hb hI hj.le h1 h2
    obtain ⟨e, he, hev⟩ := mk hc hI h3 h4 (by omega) hr
    have := not_not.1 (H e he); rwa [rv hev] at this
  by_contra hne
  obtain ⟨e0, he0, hb0⟩ : ∃ e ∈ O, Big e := by by_contra h; exact hne fun e he hb => h ⟨e, he, hb⟩
  -- the first that is great
  obtain ⟨e1, he1, hmin⟩ := (O.filter Big).exists_min_image (fun e => (O.filter (G.co · e)).card) ⟨e0, Finset.mem_filter.2 ⟨he0, hb0⟩⟩
  obtain ⟨he1, hbig⟩ := Finset.mem_filter.1 he1
  have facts {e : E} (he : e ∈ O) : G.Writes e ∧ G.Reads e ∧ G.fp e = x := by
    obtain ⟨t, j, w, h, -⟩ := (hO e).1 he
    exact ⟨by simp [Exec.Writes, Exec.acc?, h, atomOp, Op.writes], by simp [Exec.Reads, Exec.acc?, h, atomOp, Op.reads], by simp [Exec.fp, h, Ev.fp]⟩
  have hlen : x.length = 4 ∧ ∃ l, l ∈ x := by
    obtain ⟨t, j, w, h, -, -, -, -, -, hr⟩ := (hO e1).1 he1
    rcases W.desc hr with h | h | h | h
    · have := h.isAtom; cases this
    · obtain ⟨op, p, v', rfl⟩ := h.isAtom rfl
      generalize hrr : xrec x w = r1 at h
      cases h with
      | atomNot => cases hrr
      | atom hby =>
        simp only [xrec, StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq] at hrr
        obtain ⟨rfl, -⟩ := hrr
        refine ⟨?_, List.exists_mem_of_ne_nil _ (bytes_ne hby)⟩
        simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hby
        obtain ⟨_, -, hby⟩ := hby
        simpa using (mapM_getElem? hby).1
    · cases h
    · cases h
  obtain ⟨hlen, l0, hl0⟩ := hlen
  have mem {e : E} (he : e ∈ O) {l : Loc} (hl : l ∈ x) : G.In e l := by rw [Exec.In, (facts he).2.2]; exact hl
  have trans {a b' e : E} (ha : a ∈ O) (he : e ∈ O) (h1 : G.co a b') (h2 : G.co b' e) : G.co a e := W.adm.wf.co_trans _ _ _ h1 h2 ⟨l0, mem ha hl0, mem he hl0⟩
  have nobig {e : E} (he : e ∈ O) (hb : Big e) : ¬G.co e e1 := fun hco => by
    have := hmin e (Finset.mem_filter.2 ⟨he, hb⟩)
    refine absurd (Finset.card_lt_card (s := O.filter (G.co · e)) (t := O.filter (G.co · e1)) ⟨fun y hy => ?_, fun hs => ?_⟩) (Nat.not_lt.2 this)
    · obtain ⟨hy, hye⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨hy, trans hy he1 hye hco⟩
    · exact W.adm.wf.co_irrefl e (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨he, hco⟩))).2
  let Sx := O.filter fun a => a = e1 ∨ G.co a e1
  have hSO {a : E} (ha : a ∈ Sx) : a ∈ O := (Finset.mem_filter.1 ha).1
  -- up to one of these, the thread has been told small numbers
  have small {a : E} (ha : a ∈ Sx) {t : Thread k} {i : Nat} {w : E} {l : Loc} (hwa : G.co w a) (hwl : G.In w l) (hl : l ∈ x) {k' fp o} (hw : G.ev w = .own t (t, i) k' (.acc ⟨fp, o⟩)) (hww : G.Writes w) (hc : t.1.val = c)
      (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) (h1 : rnd (runs t) i = b) (h2 : cr (runs t) i = σ) (hin : i < n t) : Small runs I x B t i := by
    intro j y hI hj hr
    by_contra hbg
    obtain ⟨h3, h4⟩ := mono hb hI hj.le h1 h2
    obtain ⟨e, he, hev⟩ := mk hc hI h3 h4 (by omega) hr
    have hco : G.co e w := W.adm.co_of_cause (facts he).1 hww ⟨l, mem he hl, hwl⟩ (fun h => by subst h; rw [hev] at hw; simp at hw; omega) (W.cause_po hev hw (.inl hj))
    have h5 := (Finset.mem_filter.1 ha).2
    refine nobig he (by rw [show Big e = ¬∃ m, G.rv e = .num m ∧ m < B from rfl, rv hev]; exact hbg) ?_
    have h6 : G.co e a := W.adm.wf.co_trans _ _ _ hco hwa ⟨l, mem he hl, mem (hSO ha) hl⟩
    rcases h5 with rfl | h5
    · exact h6
    · exact trans he he1 h6 h5
  -- a source of one of these is past or one of them
  have src {a w : E} {l : Loc} (ha : a ∈ Sx) (hrf : G.rf w l a) : Past runs G c b σ w ∨ w ∈ Sx := by
    obtain ⟨t, j, y, he, hc, hI, h1, h2, hj, hr⟩ := (hO a).1 (hSO ha)
    obtain ⟨hww, -, hwl, hal⟩ := W.adm.wf.rf_wf w l a hrf
    have hl : l ∈ x := by rw [Exec.In, (facts (hSO ha)).2.2] at hal; exact hal
    have hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t := (Bg t hc).resolve_right fun h => by have := h.none j _ hj.le hr; omega
    have hco : G.co w a := (W.adm.rmw_source hrf (facts (hSO ha)).1).1
    have hcc : cc (runs t) j = 2 * σ := by
      obtain ⟨_, _, hs⟩ := seen Ru Bg hc hr hj.le h1 h2
      cases hs with
      | quiet h => have := h.isAtom; cases this
      | fail h => cases h
      | bad h => cases h
      | node _ _ _ h => exact h
      | await h => obtain ⟨_, _, _, h⟩ := h.isAtom rfl; cases h
    rcases source Ru he (by decide) hc h1 hcc (hcl l hl).toOpen (fun h h' => (hcl l hl).early h (by omega)) hrf with h | ⟨t', i, hw, hc', h1', h2'⟩
    · exact .inl h
    right
    obtain ⟨hI', hb', r', q, L, act, K, ans, hr', v', hqi, hd, hcc', hm, hinto, hq⟩ := write_node Ru Bg (hcl l hl).byte hw hc' h1' h2'
    have hin := hw.of.2
    cases hw with
    | copy _ _ _ _ hj' hc3 =>
      obtain ⟨h6, h7, h8⟩ := Ru.once (.copy ‹_› ‹_› ‹_› ‹_› hj' hc3) (by intro y h; rcases hc3 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h] at h' <;> cases h')
      rw [hc'] at h8; exact ((hcl l hl).early (by omega) (by omega) h8).elim
    | @own r2 fp o hev ho _ hr2 hl2 hR2 =>
      obtain rfl := Option.some.inj (hr'.symm.trans hr2)
      have hsm := small ha hco hwl hl hev hww hc' hb' h1' h2' hin
      have hq1 := rnd_mono (runs t') hqi
      have hq2 := rnd_mono (runs t') (v'.stand Ru.told hb'.stand).2.1
      have hq3 := hb'.bars
      obtain ⟨M1, I1, hto, hfree⟩ := H.free
      obtain ⟨r3, hfr, -⟩ := fine_vis Ru (H.word.imp_right fun h => h.2.le) hb' (hto t' hc') (hfree t' hc' hb') v' (by omega) ((H.small hc' hb' hin.le h1' h2').mono hqi)
      rcases hfr with h | ⟨h, -⟩ | ⟨p, rfl, h5, -, -⟩
      · cases act <;> simp [Act.ends] at h <;> simp [Act.meets] at hm
      · have := hinto _ h
        split at this
        · exact (this.2 hl).elim
        · exact (hR l hl t' hc' this).elim
      · have hcow := hco
        cases hd with
        | atomNot h => rw [h5] at h; cases h
        | @atom _ _ _ fp2 y2 _ h =>
          obtain rfl := Option.some.inj (h5.symm.trans h)
          obtain ⟨_, j2, _, h0, -, hr3, hx3, -⟩ := W.own hev
          obtain ⟨-, rfl⟩ := Prod.mk.inj h0
          obtain rfl := Option.some.inj (hr'.symm.trans hr3)
          rcases j2 with _ | j2 <;> simp at hx3
          obtain ⟨rfl, rfl⟩ := hx3
          have : w ∈ O := (hO w).2 ⟨t', i, y2, hev, hc', hI', h1', h2', hin, hr'⟩
          refine Finset.mem_filter.2 ⟨this, .inr ?_⟩
          rcases (Finset.mem_filter.1 ha).2 with rfl | h5
          · exact hco
          · exact trans this he1 hco h5
  have he1S : e1 ∈ Sx := Finset.mem_filter.2 ⟨he1, .inl rfl⟩
  have line : InLine G x Sx (fun _ => (.alu (.add 32), 1)) v := by
    refine ⟨hlen, fun l hl => space_bits W.set W.up.space (hcl l hl).byte, fun a ha => ?_, fun a ha w l hrf hw e he => ?_, fun a ha h => ?_, by omega⟩
    · obtain ⟨t, j, y, he, -⟩ := (hO a).1 (hSO ha); exact ⟨_, _, _, he⟩
    · have hp := (src ha hrf).resolve_right hw
      obtain ⟨hww, -, hwl, hal⟩ := W.adm.wf.rf_wf w l a hrf
      have hl : l ∈ x := by rw [Exec.In, (facts (hSO ha)).2.2] at hal; exact hal
      obtain ⟨t, j, y, hev, hc, -, h1, h2, -⟩ := (hO e).1 (hSO he)
      have hne : w ≠ e := past_ne hev (fun _ => h1.ge) (fun _ => h2.ge) w hp
      obtain ⟨y', hy'⟩ := word_num hx l hl
      have hcell := hM l
      rw [hy'] at hcell
      rcases (hcell.1 w hp hww hwl).2 with hi | h
      · exact W.adm.wf.co_init w e hi (facts (hSO he)).1 ⟨l, hwl, mem (hSO he) hl⟩ hne
      · exact W.adm.co_of_cause hww (facts (hSO he)).1 ⟨l, hwl, mem (hSO he) hl⟩ hne (h e (.mk hev hc h1.ge h2.ge))
    · obtain ⟨t, j, y, he, hc, -, h1, h2, hj, hr⟩ := (hO a).1 (hSO ha)
      have hcc : cc (runs t) j = 2 * σ := by
        obtain ⟨_, _, hs⟩ := seen Ru Bg hc hr hj.le h1 h2
        cases hs with
        | quiet h => have := h.isAtom; cases this
        | fail h => cases h
        | bad h => cases h
        | node _ _ _ h => exact h
        | await h => obtain ⟨_, _, _, h⟩ := h.isAtom rfl; cases h
      exact (base_value Ru he (by decide) (facts (hSO ha)).2.1 hc h1 hcc hM hx fun w l hrf => (src ha hrf).resolve_right (h w l hrf)).1
  obtain ⟨z, L, hz, -, hL, hch⟩ := line.value W.adm e1 he1S
  have hLen : L.length < Sx.card := by
    rw [hL.length_eq, List.length_map, Finset.length_toList]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => W.adm.wf.co_irrefl e1 (Finset.mem_filter.1 (h he1S)).2⟩
  -- each thread has at most `r` of them
  let th : E → Thread k := fun e => (G.thOf e).getD (Classical.choice ⟨(((hO e1).1 he1).choose)⟩)
  have hth {e : E} (he : e ∈ O) : ∃ j w, G.ev e = .own (th e) (th e, j) 0 (.acc ⟨x, atomOp (.alu (.add 32)) 1 w⟩) ∧ (th e).1.val = c ∧ I (th e) ≤ j ∧ rnd (runs (th e)) j = b ∧ cr (runs (th e)) j = σ ∧ j < n (th e) ∧ (runs (th e))[j]? = some (xrec x w) := by
    obtain ⟨t, j, w, h, h'⟩ := (hO e).1 he
    have : th e = t := by simp [th, Exec.thOf, h]
    rw [this]; exact ⟨j, w, h, h'⟩
  let ix : E → Nat := fun e => match G.ev e with | .own _ q _ _ => q.2 | _ => 0
  have hcard : Sx.card ≤ N := by
    have h1 : ∀ t ∈ Sx.image th, (Sx.filter (th · = t)).card ≤ r' t := by
      intro t ht
      obtain ⟨a0, ha0, -⟩ := Finset.mem_image.1 ht
      -- the thread's last
      obtain ⟨a, ha, hlast⟩ := (Sx.filter (th · = t)).exists_max_image ix (by obtain ⟨a, ha, hat⟩ := Finset.mem_image.1 ht; exact ⟨a, Finset.mem_filter.2 ⟨ha, hat⟩⟩)
      obtain ⟨ha, hat⟩ := Finset.mem_filter.1 ha
      obtain ⟨j, w, he, hc, hI, h1, h2, hj, hr⟩ := hth (hSO ha)
      rw [hat] at he hc hI h1 h2 hj hr
      have hb := (Bg t hc).resolve_right fun h => by have := h.none j _ hj.le hr; omega
      have hia : ix a = j := by simp [ix, he]
      have hsub : Sx.filter (th · = t) ⊆ Sx.filter (th · = t) := subset_rfl
      have hcount : (Sx.filter (th · = t)).card ≤ (marks (fun r => decide (∃ v, r = xrec x v)) (runs t) (j + 1) \ marks (fun r => decide (∃ v, r = xrec x v)) (runs t) (I t)).card := by
        refine Finset.card_le_card_of_injOn ix (fun e he => ?_) fun e he e' he' h => ?_
        · obtain ⟨he, het⟩ := Finset.mem_filter.1 he
          obtain ⟨j', w', h3, -, h4, -, -, -, h5⟩ := hth (hSO he)
          have h6 := hlast e (Finset.mem_filter.2 ⟨he, het⟩)
          rw [het] at h3 h4 h5
          have h7 : ix e = j' := by simp [ix, h3]
          rw [h7] at h6 ⊢
          rw [hia] at h6
          refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨mem_marks.2 ⟨by omega, _, h5, by simp⟩, fun h => ?_⟩)
          have := (mem_marks.1 h).1; omega
        · obtain ⟨he, het⟩ := Finset.mem_filter.1 he
          obtain ⟨he', het'⟩ := Finset.mem_filter.1 he'
          obtain ⟨j1, w1, h3, -, -, -, -, -, h5⟩ := hth (hSO he)
          obtain ⟨j2, w2, h3', -, -, -, -, -, h5'⟩ := hth (hSO he')
          rw [het] at h3 h5; rw [het'] at h3' h5'
          obtain rfl : j1 = j2 := by simpa [ix, h3, h3'] using h
          exact W.place (x := .acc ⟨x, atomOp (.alu (.add 32)) 1 w1⟩) (by simp [ownAt, h5, xrec]) (fun q y hq => by rcases q with _ | q <;> simp [ownAt, h5, xrec] at hq ⊢) h3 h3'
      refine hcount.trans ?_
      rw [Finset.card_sdiff_of_subset (fun q hq => by
        obtain ⟨h3, h4⟩ := mem_marks.1 hq
        exact mem_marks.2 ⟨by omega, h4⟩), card_marks, card_marks]
      change xc x (runs t) (j + 1) - xc x (runs t) (I t) ≤ r' t
      -- its node allows one more
      obtain ⟨_, _, hs⟩ := seen Ru Bg hc hr hj.le h1 h2
      cases hs with
      | quiet h => have := h.isAtom; cases this
      | fail h => cases h
      | bad h => cases h
      | await h => obtain ⟨_, _, _, h⟩ := h.isAtom rfl; cases h
      | @node i L' act K ans v' hij hd _ hq =>
        have hsm : Small runs I x B t j := by
          intro q y hq0 hqj hrq
          by_contra hbg
          obtain ⟨h3, h4⟩ := mono hb hq0 hqj.le h1 h2
          obtain ⟨e, he', hev⟩ := mk hc hq0 h3 h4 (by omega) hrq
          have hco : G.co e a := W.adm.co_of_cause (facts he').1 (facts (hSO ha)).1 ⟨l0, mem he' hl0, mem (hSO ha) hl0⟩ (fun h => by subst h; rw [hev] at he; simp at he; omega) (W.cause_po hev he (.inl hqj))
          refine nobig he' (by rw [show Big e = ¬∃ m, G.rv e = .num m ∧ m < B from rfl, rv hev]; exact hbg) ?_
          rcases (Finset.mem_filter.1 ha).2 with rfl | h5
          · exact hco
          · exact trans he' he1 hco h5
        have hq1 := rnd_mono (runs t) hij
        have hq2 := rnd_mono (runs t) (v'.stand Ru.told hb.stand).2.1
        have hq3 := hb.bars
        obtain ⟨r3, hfr, hr3⟩ := fine_vis Ru (.inr hB.le) hb (fun a1 a2 a3 a4 a5 a6 => H.telling hc hIx a1 a2 a3 a4 a5 a6) (hF t hc hb) v' (by omega) (hsm.mono hij)
        have hqq := xc_quiet (x := x) hij hq
        obtain ⟨op, p, v2, rfl⟩ := hd.isAtom rfl
        rcases hfr with h | ⟨h, -⟩ | ⟨p, -, -, h5, -⟩
        · cases h
        · exfalso
          generalize hrr : xrec x w = r1 at hd
          cases hd with
          | atomNot => cases hrr
          | atom hby =>
            simp only [xrec, StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq] at hrr
            obtain ⟨rfl, -⟩ := hrr
            exact (h _ hby l0 hl0).2 hl0
        · have := count_succ (p := fun r => decide (∃ v, r = xrec x v)) hr
          rw [ite_eq_left (decide_eq_true ⟨_, rfl⟩)] at this
          change xc x (runs t) (j + 1) = xc x (runs t) j + 1 at this
          omega
    rw [Finset.card_eq_sum_card_fiberwise (f := th) (t := Sx.image th) fun a ha => Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha)]
    exact (Finset.sum_le_sum h1).trans (hN _ fun t ht => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨_, _, _, h, _⟩ := hth (hSO ha); exact h)
  have hz' := chain_ones (fun q hq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hL.subset hq); exact ⟨rfl, rfl⟩) (by omega) hch
  exact hbig ⟨z, hz, by omega⟩

/-- **What the phase's atomics were answered is within the bound.** -/
theorem Hyp.tame {bd : Fp → Nat → Prop} (h : (∀ fp y, bd fp y) ∨ ∃ (N : Nat) (Ix : Loc → Prop) (r' : Thread k → Nat), M.word [] x = some v ∧ v + N < 2 ^ 32 ∧ (∀ fp y, (fp = x → y < v + N) → bd fp y) ∧ (∀ l, Ix l → Fixed k d runs G n Gx D c b σ R A x M l) ∧
      (∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t → Free (env k d t) M Ix (fun _ => True) (fun _ => True) x (v + N) (r' t) (Ts t)) ∧ ∀ s : Finset (Thread k), (∀ t ∈ s, t.1.val = c) → s.sum r' ≤ N) {t : Thread k} (hc : t.1.val = c) : H.Tame bd t := by
  rcases h with h | ⟨N, Ix, r', hx, hB, hbd, hIx, hF, hN⟩
  · intro j m' c' r0 op p v' y fp _ _ _ _ _ _ _; exact h _ _
  intro j m' c' r0 op p v' y fp hI hj h1 h2 hr hd he
  refine hbd _ _ fun hfx => ?_
  subst hfx
  have W := H.ru.world
  have hcr := W.cr_eq (t := t) (i := j)
  have h3 : cr (runs t) j = σ := by omega
  obtain ⟨_, hb, hs⟩ := seen H.ru H.bg hc hr hj.le h1 h3
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ (bytes_ne he)
  cases hd with
  | atomNot h => rw [he] at h; cases h
  | @atom _ _ _ fp' w y he' hy =>
    rw [he] at he'; cases he'
    have hat : isAtom (⟨[[.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom op [v' % 2 ^ 32] 4) (some .ret) w⟩]], []⟩ : Rec) = true := rfl
    cases hs with
    | quiet h => have := h.isAtom; rw [hat] at this; cases this
    | fail h => cases h
    | bad h => cases h
    | await h => obtain ⟨_, _, _, h⟩ := h.isAtom hat; cases h
    | @node i L' act K ans vv hij hd' _ hq =>
      have hq1 := rnd_mono (runs t) hij
      have hq2 := rnd_mono (runs t) (vv.stand H.ru.told hb.stand).2.1
      have hq3 := hb.bars
      obtain ⟨M1, I1, hto, hfree⟩ := H.free
      obtain ⟨r3, hfr, -⟩ := fine_vis H.ru (H.word.imp_right fun h => h.2.le) hb (hto t hc) (hfree t hc hb) vv (by omega) ((H.small hc hb hj.le h1 h3).mono hij)
      obtain ⟨op2, p2, v2, rfl⟩ := hd'.isAtom hat
      have hby : (env k d t).bytes (.sp .shared) 4 4 p2 = some fp ∧ op2 = op ∧ v2 % 2 ^ 32 = v' % 2 ^ 32 := by
        generalize hrr : (⟨[[.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom op [v' % 2 ^ 32] 4) (some .ret) w⟩]], []⟩ : Rec) = r1 at hd'
        cases hd' with
        | atomNot => cases hrr
        | atom hby =>
          simp only [StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq, true_and] at hrr
          obtain ⟨rfl, hrr, -⟩ := hrr
          injection hrr with e1 e2
          simp only [List.cons.injEq, and_true] at e2
          exact ⟨hby, e1.symm, e2.symm⟩
      rcases hfr with h | ⟨h, -⟩ | ⟨p3, e3, h5, -, -⟩
      · cases h
      · exact ((h _ hby.1 l0 hl0).2 hl0).elim
      · cases e3
        have hrx : (runs t)[j]? = some (xrec fp w) := by rw [hr, ← hby.2.1, ← hby.2.2]; rfl
        obtain ⟨q, rfl, hq9⟩ := H.fine hIx hx hB hF hN t hc hb (j + 1) (by omega) (by
          have e : rnd (runs t) (j + 1) = rnd (runs t) j := (count_succ (p := StepOut.isBar) hr).trans (by simp [StepOut.isBar]; rfl)
          omega) (by
          have e : cr (runs t) (j + 1) = cr (runs t) j := (count_succ (p := isAwait) hr).trans (by simp [isAwait]; rfl)
          omega) j w hI (by omega) hrx
        rw [Loaded.eq hy]; exact (Nat.mod_le _ _).trans_lt hq9
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Hyp.tame
