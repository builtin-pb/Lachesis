import Kernels.TopK.Row

/-! # From the launch's trees to its steps -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {End : Nat → Mem → Prop} {N N' B : Nat}

/-- A byte of the host's memory or of a global variable. -/
def IsG (l : Loc) : Prop := (∃ i o, l = .heap i o) ∨ ∃ v o, l = .byte v none o

/-- A byte that is not another block's than `c`. -/
def Home (c : Nat) (l : Loc) : Prop := ∀ v c' u o, l = .byte v (some (c', u)) o → c' = c

/-- **What is to be shown of a launch's trees `T0`**: `M0` is what is known of the memory at first, `Inp` the bytes that nothing writes, `Gx i` where row `i` writes global memory, `D c` where block `c`'s copies go; each row does its steps, and `End i` holds of the memory when row `i` is over. -/
structure Plan (W : Setup k d) (T0 : Thread k → Tree) (M0 : Mem) (Inp : Loc → Prop) (Gx D : Nat → Loc → Prop) (End : Nat → Mem → Prop) (N N' B : Nat) : Prop where
  flat : ∀ l, M0 l = .obj ∨ IsB l ∧ (M0 l = .any ∨ ∃ b < 256, M0 l = .num b ∧ (k.prog d).init l = .num b)
  known : ∀ l, Inp l → ∃ b, M0 l = .num b
  whole : ∀ t, Whole (env k d t) (fun l => IsB l ∧ ¬Inp l ∧ ¬IsPar l ∧ (IsG l → Gx (rw_ k t.1) l)) (T0 t)
  once : ∀ t, Once (env k d t) M0 Inp (D t.1) 0 0 (T0 t)
  gx : ∀ i j l, i ≠ j → Gx i l → ¬Gx j l
  row : ∀ (ρ : Nat) (hρ : ρ < rows k), Clu (fun r q => env k d (th W (blk W hρ r) q)) M0 Inp (fun l => ∃ i, i ≠ ρ ∧ Gx i l) (fun r => D (blk W hρ r)) (fun r => Home (blk W hρ r)) (End ρ) N' B true N M0 (fun r q => T0 (th W (blk W hρ r) q))

theorem init_one (W : World k d T0 runs G n) {e f : E} {l : Loc} {v v' : Val} (he : G.ev e = .init l v) (hf : G.ev f = .init l v') : e = f := by
  obtain ⟨name, hinj, -, hn, -⟩ := id W.up
  have key {e : E} {v} (he : G.ev e = .init l v) : name e = .init l := by
    have h := hn e
    rw [he] at h
    cases hnm : name e with
    | init l' => rw [hnm] at h; simp [Prog.evAt, Event.mapE] at h; rw [h.1]
    | own => rw [hnm] at h; simp [Prog.evAt, Event.mapE] at h
    | unit => rw [hnm] at h; simp [Prog.evAt, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  exact hinj ((key he).trans (key hf).symm)

section
variable {S : Setup k d} (P : Plan S T0 M0 Inp Gx D End N N' B) (W : World k d T0 runs G n)
include P W

theorem Plan.write {w : E} {l : Loc} {t : Thread k} {i : Nat} (hw : World.WriteAt d runs G n w l t i) : IsB l ∧ ¬Inp l ∧ ¬IsPar l ∧ (IsG l → Gx (rw_ k t.1) l) := by
  obtain ⟨r, hr⟩ : ∃ r, (runs t)[i]? = some r := by cases hw <;> exact ⟨_, ‹_›⟩
  obtain ⟨T', m', c', hp, -⟩ := W.path t
  have := hp.whole (words W.set t) (P.whole t) i r hr
  rw [Nat.zero_add, Nat.zero_add] at this
  refine hw.into W hr (R := fun l => IsB l ∧ ¬Inp l ∧ ¬IsPar l ∧ (IsG l → Gx (rw_ k t.1) l)) ?_
  cases this with
  | quiet h => exact .quiet h
  | fail h => exact .fail h
  | bad h => exact .bad h
  | did h hR => exact .did h hR.2

theorem Plan.told : Told k d runs n M0 Inp := by
  intro t j r m c a ans hj hr hd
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
    cases hd with
    | ldNot h => rw [he] at h; cases h
    | @ld _ _ _ _ fps' cs h hl hc =>
      rw [he] at h; cases h
      obtain ⟨hlen, -⟩ := elems_len he
      have hget {i : Nat} {fp : Fp} (hi : fps[i]? = some fp) : ∃ v x, cs[i]? = some (v, x) ∧ M0.word [] fp = some x := by
        have hi' : i < cs.length := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
        obtain ⟨y, hx⟩ : ∃ y, cs[i]? = some y := ⟨_, List.getElem?_eq_getElem hi'⟩
        obtain ⟨v, x⟩ := y
        refine ⟨v, x, hx, ?_⟩
        have hfm := List.mem_of_getElem? hi
        obtain ⟨e, hev⟩ := W.event (k' := 0) (j := i) (x := .acc ⟨fp, .read .weak .ret v⟩) hj (by
          simp only [ownAt, hr, Option.bind_some, List.getElem?_cons_zero, List.getElem?_map]
          rw [show (fps.zip cs)[i]? = some (fp, (v, x)) from List.getElem?_zip_eq_some.2 ⟨hi, hx⟩]; rfl)
        have hB : ∀ l ∈ fp, IsB l := fun l hl => by
          obtain ⟨b, hb⟩ := P.known l (hinp fp hfm l hl)
          rcases P.flat l with h | ⟨h, -⟩
          · rw [hb] at h; cases h
          · exact h
        have hfp : G.fp e = fp := by simp [Exec.fp, hev, Ev.fp]
        obtain ⟨bs, hbs⟩ : ∃ bs, fp.mapM (fun l => (M0 l).get []) = some bs := by
          have h : ∀ l ∈ fp, ∃ b, (M0 l).get [] = some b := fun l hl => by
            obtain ⟨b, hb⟩ := P.known l (hinp fp hfm l hl); exact ⟨b, by rw [hb]; rfl⟩
          clear hx hev hfp hB hfm hi
          induction fp with
          | nil => exact ⟨[], rfl⟩
          | cons l fp ih =>
            obtain ⟨b, hb⟩ := h l (.head _)
            obtain ⟨bs, hbs⟩ := ih fun l hl => h l (.tail _ hl)
            exact ⟨b :: bs, by rw [List.mapM_cons, hb, Option.bind_eq_bind, Option.bind_some, hbs]; rfl⟩
        have hw : M0.word [] fp = some (bs.foldr (fun b n => b + 256 * n) 0) := by unfold Mem.word; rw [hbs]; rfl
        obtain ⟨h1, h2⟩ := word_read W.adm (r := e) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads]) hfp (fun l hl => space_bits W.set W.up.space (hB l hl)) hw fun l hl b hb w' hrf => by
          have hi := (W.adm.wf.rf_wf w' l e hrf)
          have hinit : G.IsInit w' := by
            by_contra hi'
            obtain ⟨t', i', hwa⟩ := W.write_at hi.1 hi.2.2.1 (hB l hl) hi'
            exact (P.write W hwa).2.1 (hinp fp hfm l hl)
          obtain ⟨l', v', hw'⟩ := hinit
          obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, hw'] using hi.2.2.1
          rcases P.flat l with h | ⟨-, h | ⟨b', hlt, h, h'⟩⟩
          · rw [h] at hb; cases hb
          · rw [h] at hb; cases hb
          · rw [h] at hb; cases hb
            exact ⟨0, b, by simp [Exec.fp, hw'], by rw [Exec.wv, hw', W.up.initial_value hw', h'], by simp; omega⟩
        rw [hw]
        have hrv : G.rv e = v := by simp [Exec.rv, Exec.acc?, hev, Op.rv?]
        rw [hrv] at h1; subst h1
        have : x = _ := hc _ (List.mem_of_getElem? hx)
        rw [this]; congr 1
        rw [(elems_len he).2 fp hfm] at h2
        exact (Nat.mod_eq_of_lt (by rwa [pow_mul])).symm
      -- all of them
      clear hj hr hinp he
      have hl' : cs.length = fps.length := by omega
      clear hl hlen hc
      induction fps generalizing cs with
      | nil => obtain rfl := List.length_eq_zero_iff.1 hl'; rfl
      | cons fp fps ih =>
        obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl'
        obtain ⟨v, x, h1, h2⟩ := hget (i := 0) rfl
        simp at h1; subst h1
        rw [List.mapM_cons, h2, Option.bind_eq_bind, Option.bind_some, ih (fun {i fp} hi => hget (i := i + 1) hi) (by simpa using hl')]; rfl
  | _ => trivial

theorem Plan.rules : Rules k d T0 runs G n M0 Inp Gx D where
  world := W
  told := P.told W
  glob hw hg := (P.write W hw).2.2.2 hg
  inp hw := ⟨(P.write W hw).2.1, (P.write W hw).2.2.1⟩
  once {w l t i} hw hne := by
    cases hw with
    | own he => exact (hne _ he).elim
    | @copy j rd dst src m mb ls ld lm v v' hi hr hd tx htx hj hc =>
      obtain ⟨T', m', c', hp, -⟩ := W.path t
      have := hp.once (words W.set t) (N := n t) le_rfl (P.once t) (fun i r m c a ans hi hr hd => P.told W t i r m c a ans hi hr hd) i _ hi hr
      simp only [Nat.zero_add] at this
      rcases this with h | h | h | ⟨h, hR⟩
      · have := h.1; simp [tileRec] at this
      · simp [tileRec, failRec] at h
      · cases h
      · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := h.unit (by simp [tileRec])
        obtain ⟨h1, h2, h3⟩ := hR rfl
        refine ⟨h1, by rw [W.cr_eq, h2], ?_⟩
        exact (World.WriteAt.copy hi hr hd htx hj hc).into W hr (.did h h3)

/-- Where a row stands at first. -/
theorem Plan.start {ρ : Nat} (hρ : ρ < rows k) : RowAt W.set runs G n Inp Gx D hρ 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun r q => T0 (th S (blk S hρ r) q)) M0 Qb := by
  refine ⟨fun r hr q hq => .inl ⟨⟨rfl, rfl, ?_⟩, rfl, Nat.zero_le _, fun j h => by omega⟩, fun t i _ _ h => by omega, fun l => ?_, fun l => ?_, fun t i _ _ h => by omega⟩
  · obtain ⟨T', m', c', hp, h⟩ := W.path (th S (blk S hρ r) q)
    exact ⟨_, _, _, _, by simpa using hp, by simp, h⟩
  · have past {w : E} (h : RowPast runs G ρ 0 w) : G.IsInit w := by
      rcases h with h | ⟨_, _, _, _, h⟩
      · exact h
      · omega
    have val {w : E} (hi : G.IsInit w) (hl : G.In w l) : G.wv w = (k.prog d).init l := by
      obtain ⟨l', v', hw'⟩ := hi
      obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, hw'] using hl
      rw [Exec.wv, hw', W.up.initial_value hw']
    have clean (hB : IsB l) : Clean G (RowPast runs G ρ 0) (RowLater runs G ρ 0) l := fun w h1 h2 h3 => ⟨by rw [val (past h1) h3]; exact init_plain hB, .inl (past h1)⟩
    rcases P.flat l with h | ⟨hB, h | ⟨b, hlt, h, h'⟩⟩
    · rw [h]; trivial
    · rw [h]; exact ⟨hB, clean hB⟩
    · rw [h]
      obtain ⟨e, v, he⟩ := W.ini l
      have hl : G.In e l := by simp [Exec.In, Exec.fp, he]
      have hi : G.IsInit e := ⟨_, _, he⟩
      refine ⟨clean hB, hB, e, .inl hi, by simp [Exec.Writes, Exec.acc?, he], hl, ⟨0, b, by simp [Exec.fp, he], by rw [val hi hl, h'], by simp; omega⟩, fun w' h1 h2 h3 => ?_⟩
      by_cases hne : w' = e
      · exact .inl hne
      obtain ⟨l1, v1, h4⟩ := past h1
      obtain rfl : l = l1 := by simpa [Exec.In, Exec.fp, h4] using h3
      exact (hne (init_one W h4 he)).elim
  · rcases P.flat l with h | ⟨-, h | ⟨b, -, h, -⟩⟩
    · exact .inl h
    · right; rw [h]; trivial
    · right; rw [h]; trivial

/-- The records of a step of a row at most, and of a launch. -/
def span (N' B : Nat) : Nat := (N' + 1) * (cost B + (Qb + 1)) + 2 * (Qb + 1)
def last (N N' B : Nat) : Nat := Qb + N * span N' B

/-- **All steps of a row.** -/
theorem Plan.steps {ρ : Nat} (hρ : ρ < rows k) : (∀ σ, ∃ O Z rem, Stepped k d runs G n Inp Gx D (fun r => Home (blk S hρ r)) ρ σ O Z rem (last N N' B)) ∧ (Stall runs n → (∀ t : Thread k, rw_ k t.1 = ρ → (runs t).length ≤ n t) ∧ ∃ σ M, End ρ M ∧ Over runs n ρ σ ∧ MemOK G (RowPast runs G ρ (σ + 1)) (RowLater runs G ρ (σ + 1)) 0 M) := by
  have Ru := P.rules W
  have key : ∀ (N₁ : Nat) (first : Bool) (σ : Nat) {C : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {b : Nat → Nat} {I : Thread k → Nat} {m0 : Nat → Nat → Nat}, (first = true ↔ σ = 0) → (σ = 0 → ∀ r < 8, b r = 0) →
      Clu (fun r q => env k d (th S (blk S hρ r) q)) M0 Inp (fun l => ∃ i, i ≠ ρ ∧ Gx i l) (fun r => D (blk S hρ r)) (fun r => Home (blk S hρ r)) (End ρ) N' B first N₁ M Ts → RowAt W.set runs G n Inp Gx D hρ σ b I m0 Ts M C → C + N₁ * span N' B ≤ last N N' B →
        (∀ σ' ≥ σ, ∃ O Z rem, Stepped k d runs G n Inp Gx D (fun r => Home (blk S hρ r)) ρ σ' O Z rem (last N N' B)) ∧ (Stall runs n → (∀ t : Thread k, rw_ k t.1 = ρ → (runs t).length ≤ n t) ∧ ∃ σ M, End ρ M ∧ Over runs n ρ σ ∧ MemOK G (RowPast runs G ρ (σ + 1)) (RowLater runs G ρ (σ + 1)) 0 M) := by
    intro N₁
    induction N₁ with
    | zero => intro first σ C M Ts b I m0 _ _ h; exact h.elim
    | succ N₁ ih =>
      intro first σ C M Ts b I m0 hf h0 ⟨X, O, Gs, L, rem, Fn, St⟩ H hC
      rw [Nat.succ_mul] at hC
      obtain ⟨Z, h1, ⟨h2, hE⟩ | ⟨b', I', m', M', Ts', h2, h3⟩⟩ := row_step Ru hρ (fun r hr q hq => rfl) (fun r hr => rfl) (fun l hg i hi hx => ⟨i, hi, hx⟩) hf St h0 H (K := last N N' B) (by unfold span at hC; omega)
      · refine ⟨fun σ' hs => ?_, fun hst => ⟨fun t ht => (h2 t ht).2 hst, σ, ?_⟩⟩
        rcases Nat.lt_or_eq_of_le hs with h | rfl
        · exact ⟨_, _, _, h2.stepped h⟩
        · exact ⟨_, _, _, h1⟩
        obtain ⟨M', g1, g2⟩ := hE hst
        exact ⟨M', g1, h2, g2⟩
      · obtain ⟨h4, h5⟩ := ih false (σ + 1) (by simp) (by simp) h2 h3 (by unfold span at hC ⊢; omega)
        refine ⟨fun σ' hs => ?_, h5⟩
        rcases Nat.lt_or_eq_of_le hs with h | rfl
        · exact h4 σ' h
        · exact ⟨_, _, _, h1⟩
  obtain ⟨h1, h2⟩ := key N true 0 (by simp) (fun _ _ _ => rfl) (P.row ρ hρ) (P.start W hρ) le_rfl
  exact ⟨fun σ => h1 σ (Nat.zero_le _), h2⟩
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Plan.steps
