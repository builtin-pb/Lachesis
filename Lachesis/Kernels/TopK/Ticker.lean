import Kernels.TopK.Phase

/-! # A counter that a phase only adds ones to tells no thread a great number -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

theorem chain_ones : ∀ {L : List (AtomOp × Nat × Nat)} {v z : Nat}, (∀ q ∈ L, q.1 = .alu (.add 32) ∧ q.2.1 = 1) → v + L.length < 2 ^ 32 → Chain v L z → z = v + L.length
  | [], _, _, _, _, h => h
  | (op, a, x) :: L, v, z, hq, hl, ⟨_, h⟩ => by
    obtain ⟨rfl, rfl⟩ : op = .alu (.add 32) ∧ a = 1 := hq _ (.head _)
    simp only [List.length_cons] at hl ⊢
    have e : AtomOp.apply (.alu (.add 32)) v [1] % 2 ^ 32 = v + 1 := by simp [AtomOp.apply, AluOp.apply]; omega
    rw [e] at h
    have := chain_ones (fun q h => hq q (.tail _ h)) (by omega) h
    omega

/-- The records before `i` that `p` holds of. -/
noncomputable def marks (p : Rec → Bool) (rs : List Rec) (i : Nat) : Finset Nat := (Finset.range i).filter fun j => ∃ r, rs[j]? = some r ∧ p r = true

theorem mem_marks {p : Rec → Bool} {rs : List Rec} {i j : Nat} : j ∈ marks p rs i ↔ j < i ∧ ∃ r, rs[j]? = some r ∧ p r = true := by simp [marks]

theorem card_marks {p : Rec → Bool} {rs : List Rec} : ∀ {i : Nat}, (marks p rs i).card = ((rs.take i).filter p).length
  | 0 => by simp [marks]
  | i + 1 => by
    rw [marks, Finset.range_add_one, Finset.filter_insert]
    cases hr : rs[i]? with
    | none =>
      rw [ite_eq_right (by simp), List.take_add_one, hr]; simpa [marks] using card_marks (p := p) (rs := rs) (i := i)
    | some r =>
      rw [count_succ hr]
      by_cases hp : p r = true
      · rw [ite_eq_left ⟨r, rfl, hp⟩, Finset.card_insert_of_notMem (by simp), ← marks, card_marks, ite_eq_left hp]
      · rw [ite_eq_right (by simpa using hp), ← marks, card_marks, ite_eq_right hp, Nat.add_zero]

theorem xc_quiet {x : Fp} {rs : List Rec} {i j : Nat} (hij : i ≤ j) (h : ∀ i', i ≤ i' → i' < j → ∀ r', rs[i']? = some r' → Quiet r') : xc x rs j = xc x rs i := by
  induction hij with
  | refl => rfl
  | @step j hij ih =>
    rw [← ih fun i' h1 h2 => h i' h1 (by omega)]
    cases hr : rs[j]? with
    | none => rw [xc, xc, List.take_add_one, hr]; simp
    | some r =>
      have := count_succ (p := fun r => decide (∃ v, r = xrec x v)) hr
      rw [xc, xc, this, ite_eq_right, Nat.add_zero]
      have := (h j hij (by omega) r hr).isAtom
      simp only [decide_eq_true_eq]
      rintro ⟨v, rfl⟩; cases this

theorem word_num {M : Mem} {fp : Fp} {v : Nat} (h : M.word [] fp = some v) : ∀ l ∈ fp, ∃ b, M l = .num b := by
  obtain ⟨bs, h, -⟩ := Option.map_eq_some_iff.1 h
  intro l hl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
  obtain ⟨h1, h2⟩ := mapM_getElem? h
  have h3 := h2 i
  rw [hi, Option.bind_some, List.getElem?_eq_getElem (by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1)] at h3
  unfold Cell.get at h3
  split at h3
  · exact ⟨_, ‹_›⟩
  · simp at h3
  · cases h3

section
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} (Ru : Rules k d T0 runs G n M0 Inp Gx D)
  {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree}
  (Bg : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∨ Gone runs n b σ I m0 t)
  {M : Mem} (hM : MemOK G (Past runs G c b σ) (Later runs G c b σ) c M)
include Ru

/-- An atomic of a thread in the phase, that found what the memory says. -/
theorem base_value {a : E} {t : Thread k} {j k' : Nat} {fp : Fp} {o : Op Empty .thread} {v : Nat} (he : G.ev a = .own t (t, j) k' (.acc ⟨fp, o⟩)) (hk : k' < 2) (hr : G.Reads a) (hc : t.1.val = c) (h1 : rnd (runs t) j = b) (h2 : cc (runs t) j = 2 * σ)
    (hM : MemOK G (Past runs G c b σ) (Later runs G c b σ) c M) (hx : M.word [] fp = some v) (hp : ∀ w l, G.rf w l a → Past runs G c b σ w) : G.rv a = .num v ∧ v < 256 ^ fp.length := by
  have W := Ru.world
  have hf : G.fp a = fp := by simp [Exec.fp, he, Ev.fp]
  have hcr := W.cr_eq (t := t) (i := j)
  have hlat : Later runs G c b σ a := .mk he hc h1.ge (by omega)
  have cell {l : Loc} (hl : l ∈ fp) : ∃ x, M l = .num x ∧ Clean G (Past runs G c b σ) (Later runs G c b σ) l ∧ Left G (Past runs G c b σ) l x := by
    obtain ⟨x, h⟩ := word_num hx l hl
    have := hM l; rw [h] at this; exact ⟨x, h, this⟩
  refine word_read W.adm hr hf (fun l hl => ?_) hx fun l hl x hx' w hw => ?_
  · obtain ⟨x, -, -, h⟩ := cell hl; exact space_bits W.set W.up.space h.1
  · obtain ⟨y, h3, h4, h5⟩ := cell hl
    rw [h3] at hx'; cases hx'
    exact past_source W.adm h5 h4 hlat (past_ne he (fun _ => h1.ge) (fun _ => by omega)) hw (hp w l hw)

include Bg hM

/-- **Every one added in the phase is told less than `B`.** -/
theorem ticker {M1 : Mem} {I1 : Loc → Prop} (hto : ∀ t : Thread k, t.1.val = c → ∀ {j m c' : Nat} {r : Rec} {a : Act} {ans : List Nat}, I t ≤ j → j < n t → rnd (runs t) j = b → cc (runs t) j = 2 * σ → (runs t)[j]? = some r → Did (env k d t) m c' a ans r → a.told (env k d t) M1 I1 ans) {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r : Nat} (hx : M.word [] x = some v) (hB : v + 1024 * r < 2 ^ 32) (hF : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t → Free (env k d t) M1 I1 (R t) A x (v + 1024 * r) r (Ts t))
    (hR : ∀ l ∈ x, ∀ t : Thread k, t.1.val = c → ¬R t l) (hcl : ∀ l ∈ x, Clear k d runs G n Gx D c b σ l) :
    ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t → ∀ i, i ≤ n t → rnd (runs t) i = b → cr (runs t) i = σ → Small runs I x (v + 1024 * r) t i := by
  have W := Ru.world
  set B := v + 1024 * r with hBdef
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
      obtain ⟨r3, hfr, -⟩ := fine_vis Ru (.inr hB.le) hb' (hto t' hc') (hF t' hc' hb') v' (by omega) (hsm.mono hqi)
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
  have hcard : Sx.card ≤ r * 1024 := by
    have h1 : Sx.card ≤ r * (Sx.image th).card := by
      refine Finset.card_le_mul_card_image Sx r fun t ht => ?_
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
      change xc x (runs t) (j + 1) - xc x (runs t) (I t) ≤ r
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
        obtain ⟨r3, hfr, hr3⟩ := fine_vis Ru (.inr hB.le) hb (hto t hc) (hF t hc hb) v' (by omega) (hsm.mono hij)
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
    refine h1.trans (Nat.mul_le_mul_left _ ?_)
    calc (Sx.image th).card ≤ ((Finset.univ : Finset (Fin k.nthreads)).image fun q => ((⟨c, by obtain ⟨t, _, _, _, h, _⟩ := (hO e1).1 he1; exact h ▸ t.1.isLt⟩, q) : Thread k)).card := by
          refine Finset.card_le_card fun t ht => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
          obtain ⟨_, _, _, h, _⟩ := hth (hSO ha)
          exact Finset.mem_image.2 ⟨(th a).2, Finset.mem_univ _, Prod.ext (Fin.ext h.symm) rfl⟩
      _ ≤ _ := Finset.card_image_le
      _ = 1024 := by rw [Finset.card_univ, Fintype.card_fin, W.set.nthreads]
  have hz' := chain_ones (fun q hq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hL.subset hq); exact ⟨rfl, rfl⟩) (by omega) hch
  exact hbig ⟨z, hz, by omega⟩
end
end Lachesis.TopK
