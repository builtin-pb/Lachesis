import Kernels.SparseScores.Shared

/-! # The shared bytes of the stages are protected -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

theorem hd_ne_sj {k : KLaunch} {c i j g : Nat} (h : Of k c i j) : hd k c g ≠ sj i j := by
  have h1 := hd_sj h
  have h2 : sj i j = 2 * i + 1 + j := rfl
  rcases Nat.lt_trichotomy g i with hl | hl | hl
  · have := hd_lt (k := k) (c := c) hl; have := hd_tl (k := k) (c := c) (i := g); omega
  · subst hl; omega
  · have := hd_lt (k := k) (c := c) hl; omega
/-- A place says its round. -/
theorem RdB.place {k : KLaunch} {c β β' g g' B B' a a' : Nat} (h : RdB k c β g B) (h' : RdB k c β' g' B') (ha : a < 128) (ha' : a' < 128) (e : B + a = B' + a') : g = g' ∧ a = a' ∧ (β < 3 ↔ β' < 3) := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, i, h2, ho, rfl⟩ <;> rcases h' with ⟨h1', h2', rfl⟩ | ⟨h1', i', h2', ho', rfl⟩
  · have := hd_inj (k := k) (c := c) (i := g) (i' := g') (by omega); subst this; omega
  · exact (hd_ne_sj ho' (g := g) (by omega)).elim
  · exact (hd_ne_sj ho (g := g') (by omega)).elim
  · obtain ⟨-, rfl⟩ := sj_inj ho ho' (by omega); obtain rfl := ho.unique ho'; omega

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c c' o m n p g g' κ κ' B β α : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

/-- **What an access of a block's shared bytes is**, but for the barriers and the pointer: a use of a stage's bytes. -/
theorem shared_at (hp : p < 203520) (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) : c < 148 ∧ ∃ β α g κ, β < 5 ∧ α < (if β < 3 then 1 else 3) ∧ κ < 5 ∧ (β < 3 → g < its k c) ∧ Stg k d runs P ts H c g β α κ e ∧ Rg β α (g % 3) p := by
  have rg {β α g : Nat} (hβ : β < 5) (hα : α < (if β < 3 then 1 else 3)) (h1 : offK β α (g % 3) ≤ p) (h2 : p < offK β α (g % 3) + lenK β) : Rg β α (g % 3) p := ⟨lt3 g, hβ, hα, h1, h2⟩
  have hbg {β g B : Nat} (hB : RdB k c β g B) (h : β < 3) : g < its k c := by rcases hB with ⟨-, h, -⟩ | ⟨h, -⟩ <;> [exact h; omega]
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have ho := W.off hs
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        have hct := W.set.cta t
        unfold Off at ho
        generalize hx : x.act = a at ha ho
        cases ha
        case ld o v =>
          obtain ⟨rfl, h1, h2⟩ := sm_by hl'
          rcases at_ld (W.st hs) hx with ⟨hph, ⟨hw, β, α, g, B, b, hβ, hα, hB, hb, hn, rfl⟩ | ⟨hw, g, hg, b, hb, hn, rfl⟩⟩
          · refine ⟨hct, β, α, g, 1, by omega, hα, by decide, hbg hB, .load ⟨⟨_, hs⟩, hev⟩ rfl hw hβ hB ⟨hph, hb, hn⟩, rg (by omega) hα (by simp only at h1; omega) ?_⟩
            simp only at h2; unfold lenK; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          · exact ⟨hct, 2, 0, g, 4, by decide, by decide, by decide, fun _ => hg, .weigh ⟨⟨_, hs⟩, hev⟩ rfl hw rfl hg ⟨hph, hb, hn⟩, rg (by decide) (by decide) (by simp only [offK]; simp; simp only at h1; omega) (by simp only [offK, lenK]; simp; simp only at h2; omega)⟩
        case stv o i1 n hi1 =>
          obtain ⟨rfl, h1, h2⟩ := sm_by hl'
          obtain ⟨hph, hw, β, α, g, B, hβ, hα, hB, hn, rfl⟩ := at_stv (W.st hs) hx
          refine ⟨hct, β, α, g, 2, by omega, hα, by decide, hbg hB, .turn ⟨⟨_, hs⟩, hev⟩ rfl hw hβ hB ⟨hph, hn⟩ ⟨i1, hi1, rfl⟩, rg (by omega) hα (by simp only at h1; omega) ?_⟩
          simp only at h2; unfold lenK; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        case init o cnt n hn =>
          obtain ⟨-, h1, h2⟩ := sm_by hl'
          have := (show ∀ p ∈ inits, 203520 ≤ p.1 from by decide) _ ho; simp only at this; omega
        case test | wait | arrive => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
        case ptr | ptrPut => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold ptrAt at h1; omega
        case cells | freeCells => exact (sm_cells hl').elim
        case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg hl'; rw [sm_eq] at h; cases h
        all_goals have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [sm_eq] at h <;> cases h
      · subst h; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
    | meet l o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl', sm_eq] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · have hop := hw.op
      have hread := hw.read; have hcopy := hw.copy; have hwrite := hw.write
      have hfp := hw.fp
      rw [hw.fp] at hl'
      have ho := W.off hw.seen
      have hst := W.st hw.seen
      have hct := W.set.cta t
      unfold Off at ho
      have ha := hw.acc
      have D : Doo t x i 0 (.issue c1) i0 := ⟨⟨_, hw.seen⟩, hw.issue⟩
      obtain ⟨fp', op'⟩ := b
      simp only at hfp; subst hfp
      generalize hx : x.act = a at ha ho hop
      have fill {n o o' : Nat} (hx : x.act = .load n o o') (hc1 : c1 = .bulkMb) (hg : ∀ l ∈ b0.fp, l ∈ by_ t.1 o n) (hop' : (∃ q, op' = .copy q) ∨ op' = .write .weak 0) : c < 148 ∧ ∃ β α g κ, β < 5 ∧ α < (if β < 3 then 1 else 3) ∧ κ < 5 ∧ (β < 3 → g < its k c) ∧ Stg k d runs P ts H c g β α κ e ∧ Rg β α (g % 3) p := by
        subst hc1
        obtain ⟨rfl, h1, h2⟩ := sm_by (hg _ hl')
        obtain ⟨he, hph, β, α, g, B, hβ, hα, hB, hw1, hn, rfl, rfl⟩ := at_load hst hx
        exact ⟨hct, β, α, g, 0, hβ, hα, by decide, hbg hB, .fill D rfl hw1 he hB ⟨hph, hn⟩ hev hop' hg (List.ne_nil_of_mem hl'), rg hβ hα h1 h2⟩
      cases ha
      case tcld hq => unfold rowCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      case loadS hs => obtain ⟨_, _, h⟩ := (hs _ hl').1; rw [sm_eq] at h; cases h
      case loadW n o o' hg => cases hop; exact fill hx rfl hg (let ⟨e1, h, _⟩ := hcopy _ rfl; .inl ⟨e1, h⟩)
      case loadZ n o o' hg _ => cases hop; exact fill hx rfl hg (.inr (hwrite _ _ rfl))
      case loadE => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho.2; unfold Bar at this; omega
      case cpS o col v s hn hs hq =>
        obtain ⟨rfl, h1, h2⟩ := sm_by (hs _ hl')
        obtain ⟨hw1, he, hph, h⟩ := at_cp hst hx
        have h5 := hread _ _ _ rfl
        simp only at h5; subst h5
        cases hop
        have hf : ∀ l ∈ s, ∃ p, l = sm t.1 p := fun l hl => by obtain ⟨p, h, -⟩ := mem_by.1 (hs l hl); exact ⟨p, h⟩
        rcases h with ⟨g, hg, h0, hn', rfl, -⟩ | ⟨i1, hi1, j1, ho1, a1, ha1, hn', rfl, -⟩
        · have hj : Of k t.1 g (Pf.pre k t.1 g) := ⟨Nat.le_refl _, by rw [pre_succ]; omega⟩
          have hs1 := hd_sj hj
          have hs2 : sj g (Pf.pre k t.1 g) = 2 * g + 1 + Pf.pre k t.1 g := rfl
          exact ⟨hct, 1, 0, g, 3, by decide, by decide, by decide, fun _ => hg, .use D ⟨rfl, rfl, rfl⟩ rfl hw1 he (by decide) (.inl ⟨by decide, hg, rfl⟩) hph (.inl ⟨by decide, by omega, _, 0, by decide, hj, by omega⟩) hev hn hf, rg (by decide) (by decide) h1 h2⟩
        · exact ⟨hct, 4, a1, j1, 3, by decide, by simpa using ha1, by decide, by omega, .use D ⟨rfl, rfl, rfl⟩ rfl hw1 he (by decide) (.inr ⟨by decide, i1, hi1, ho1, rfl⟩) hph (.inr ⟨by decide, by omega, by omega⟩) hev hn hf, rg (by decide) (by simpa using ha1) h1 h2⟩
      case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
      case mma sq sk g acc U hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
        have cell (h : sm c p ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; rw [sm_eq] at h; cases h
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, hopr, hne, h⟩ := hrs _ hj
          rcases h with ⟨rfl, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
          · obtain ⟨o, h6, h'⟩ := h _ hl'
            obtain ⟨rfl, rfl⟩ := sm_inj h6
            obtain ⟨hw1, he, hph, i1, hi1, j1, ho1, rfl, rfl, hg3, b1, hb1, hn, -⟩ := at_mma hst hx
            have h5 := hread _ _ _ hopr
            simp only at h5; subst h5
            cases hop
            have hf : ∀ l ∈ b0.fp, ∃ p, l = sm t.1 p := fun l hl => by obtain ⟨p, h, -⟩ := h l hl; exact ⟨p, h⟩
            have hs1 := hd_sj ho1
            have hs2 : sj i1 j1 = 2 * i1 + 1 + j1 := rfl
            rcases h' with h' | h'
            · exact ⟨hct, 0, 0, i1, 3, by decide, by decide, by decide, fun _ => hi1, .use D ⟨rfl, rfl, rfl⟩ rfl hw1 he (by decide) (.inl ⟨by decide, hi1, rfl⟩) hph (.inl ⟨by decide, by omega, j1, g, hg3, ho1, by omega⟩) hev hne hf, rg (by decide) (by decide) h'.1 h'.2⟩
            · exact ⟨hct, 3, g, j1, 3, by decide, by simpa using hg3, by decide, by omega, .use D ⟨rfl, rfl, rfl⟩ rfl hw1 he (by decide) (.inr ⟨by decide, i1, hi1, ho1, rfl⟩) hph (.inr ⟨by decide, by omega, by omega⟩) hev hne hf, rg (by decide) (by simpa using hg3) h'.1 h'.2⟩
          · exact (cell ((h _).1 hl')).elim
          · rcases h with h | h <;> rw [h] at hl'
            · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; rw [sm_eq] at h; cases h
            · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
        · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
      case commit => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
    · rw [h] at hl'; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9

/-- What a copy brings is a number. -/
theorem load_num {fp : Fp} {q : E} (he : H.ev e = .unit i0 ⟨fp, .copy q⟩) (D : Doo t x i 0 (.issue .bulkMb) i0) : ∃ n, H.wv e = .num n := by
  rcases W.evu he with ⟨t', i', x', r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, h'⟩
  · obtain ⟨⟨r1, hs⟩, hev⟩ := D
    have h1 := hw.issue
    rw [hev] at h1
    simp only [Event.own.injEq, Prod.mk.injEq, Ev.issue.injEq] at h1
    obtain ⟨rfl, ⟨-, rfl⟩, -, rfl⟩ := h1
    have := hs.tag.symm.trans hw.seen.tag; cases this
    have hd := hw.seen.is; have hop := hw.op
    unfold Is at hd
    have hac := hw.acc
    have hr := hw.read; have hr2 := hw.rmw; have hcp := hw.copy; have hwr := hw.write
    generalize hx : x.act = a at hd hac hop
    cases hac with
    | loadS => have := hr _ _ _ rfl; cases this
    | loadE => have := hr2 _ _ _ _ rfl; cases this
    | loadZ => have := hwr _ _ rfl; cases this
    | loadW hg =>
      obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcp _ rfl
      simp only [Op.copy.injEq] at h5; subst h5
      cases hd with
      | load hs' hg' hf' =>
        simp at h6; subst h6
        obtain ⟨fp2, op2⟩ := b2'
        have h10 := h9 _ _ _ rfl
        simp only at h8 h10; subst h8 h10
        have : H.wv e = H.rv q := by simp [Exec.wv, he, acc?]
        rw [this]
        refine fed_value' W.ha (by simp [Exec.Reads, acc?, h7, Op.reads]) (by simp [Exec.obj, acc?, h7, Op.obj]) fun l hl => ?_
        have hm := hs' l (by simpa [Exec.In, Exec.fp, h7] using hl)
        exact fun {r w} => W.given_fed hm.1 hm.2
    | _ => cases hop
  · cases h'.1

theorem Stg.data (h : Stg k d runs P ts H c g β α κ e) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ (H.Reads e → κ = 1 ∨ κ = 3 ∨ κ = 4) ∧ (H.Writes e → κ = 0 ∨ κ = 2) := by
  cases h with
  | fill D hc hw hl hB hn he ho hf hne =>
    rcases ho with ⟨q, rfl⟩ | rfl
    · exact ⟨.copy he, fun _ => W.load_num he D, by simp [Exec.Reads, acc?, he, Op.reads], by simp⟩
    · exact ⟨.unit_write he, fun _ => ⟨_, by simp [Exec.wv, acc?, he]; rfl⟩, by simp [Exec.Reads, acc?, he, Op.reads], by simp⟩
  | load D => exact ⟨.read D.ev, by simp [Exec.Writes, acc?, D.ev, Op.writes], by simp, by simp [Exec.Writes, acc?, D.ev, Op.writes]⟩
  | weigh D => exact ⟨.read D.ev, by simp [Exec.Writes, acc?, D.ev, Op.writes], by simp, by simp [Exec.Writes, acc?, D.ev, Op.writes]⟩
  | turn D => exact ⟨.write D.ev, fun _ => ⟨_, by simp [Exec.wv, acc?, D.ev]; rfl⟩, by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp⟩
  | use D ha hc hw hl hβ hB hph hn he hne hf => exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], by simp, by simp [Exec.Writes, acc?, he, Op.writes]⟩

omit W in
theorem by_inj {c c' o o' n : Nat} (hn : 0 < n) (h : by_ c o n = by_ c' o' n) : o = o' := by
  have h1 : sm c o ∈ by_ c' o' n := by rw [← h]; exact mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
  have h2 : sm c' o' ∈ by_ c o n := by rw [h]; exact mem_by.2 ⟨o', rfl, le_rfl, by omega⟩
  have a := sm_by h1; have b := sm_by h2; omega
theorem stv_index {rc : Rec} {fp : Fp} (hs : Seen k d runs P ts t i x rc) (hx : ∃ o, x.act = .stv o) (hj : (rc.own[0]?).bind (·[j]?) = some (.acc ⟨fp, .write .weak n⟩)) : ∃ o : Nat → Nat, x.act = .stv o ∧ fp = by_ t.1 (o (ln t) + 4 * j) 4 := by
  obtain ⟨o, hx⟩ := hx
  have hd := hs.is
  unfold Is at hd; rw [hx] at hd
  cases hd with
  | @stv o vs hv =>
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨⟨j', v'⟩, hz, he⟩ := hj
    have h1 := (List.getElem?_zip_eq_some.1 hz).1
    obtain rfl : j = j' := by
      have h2 := (List.getElem?_eq_some_iff.1 h1).2
      simpa using h2
    simp only [Ev.acc.injEq, Access.mk.injEq] at he
    exact ⟨o, hx, he.1.symm⟩

theorem Stg.inj (h : Stg k d runs P ts H c g β α κ a) (h' : Stg k d runs P ts H c g β α κ b) (hκ : κ = 0 ∨ κ = 2) (hl : H.In a (sm c p)) (hl' : H.In b (sm c p)) : a = b ∨ H.SameUnit a b ∧ H.operand? b = none := by
  cases h with
  | fill D hc hw hl hB hn he ho hf hne =>
    cases h' with
    | fill D' hc' hw' hl' hB' hn' he' ho' hf' hne' =>
      have h3 := lead_ext hl hl' (hc.trans hc'.symm) (hw.trans hw'.symm)
      subst h3
      have := W.issue_eq D D' (hn.1.trans hn'.1.symm) (by rw [hn.2, hn'.2, hB.inj hB'])
      subst this
      exact .inr ⟨⟨_, by simp [issueOf, he]; rfl, by simp [issueOf, he']⟩, by rcases ho' with ⟨q, rfl⟩ | rfl <;> simp [operand?, acc?, he', Op.operand?]⟩
  | @turn t x _ _ _ _ _ D hc hw hb hB hn ho =>
    cases h' with
    | @turn t' x' _ _ _ _ _ D' hc' hw' hb' hB' hn' ho' =>
      left
      obtain ⟨j, hj, rfl⟩ := ho; obtain ⟨j', hj', rfl⟩ := ho'
      rw [Exec.In, Exec.fp, D.ev] at hl; rw [Exec.In, Exec.fp, D'.ev] at hl'
      obtain ⟨-, a1, a2⟩ := sm_by (show sm c p ∈ by_ _ _ _ from hl); obtain ⟨-, a3, a4⟩ := sm_by (show sm c p ∈ by_ _ _ _ from hl')
      obtain ⟨h1, rfl⟩ : ln t = ln t' ∧ j = j' := by omega
      have h3 := thr_ext (hc.trans hc'.symm) (hw.trans hw'.symm) h1
      subst h3
      obtain ⟨⟨r, hs⟩, h5⟩ := D; obtain ⟨⟨r', hs'⟩, h6⟩ := D'
      obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hn.1, hn'.1, hn.2, hn'.2, hB.inj hB'])
      have hx : ∃ o, x.act = .stv o := by
        obtain ⟨r1, j1, hr, hj1, -⟩ := W.own h5
        rw [W.in_runs hs.rec_] at hr; cases hr
        have hac := hs.is.acc hj1
        generalize hb : (Access.mk _ _ : Access Loc Empty .thread) = bb at hac
        generalize hx : x.act = a at hac
        obtain ⟨q0, hq0⟩ : ∃ q0, q0 = 0 := ⟨_, rfl⟩
        rw [← hq0] at hac
        cases hac <;> first
          | exact ⟨_, rfl⟩
          | (exfalso; have h7 := at_put (W.st hs) hx; omega)
          | (exfalso; have h7 := at_alloc (W.st hs) hx; have := hn.1; omega)
          | (exfalso; cases (Access.mk.inj hb).2; done)
      obtain ⟨j1, j2, b1, b2, b3⟩ := W.index_eq hs h5 h6
      refine b3 ?_
      obtain ⟨o1, c1, c2⟩ := W.stv_index hs hx b1
      obtain ⟨o2, c3, c4⟩ := W.stv_index hs hx b2
      rw [c1] at c3; cases c3
      have := by_inj (by decide) c2; have := by_inj (by decide) c4
      omega
  | load | use | weigh => omega

variable (hX : (k.prog d).Executes runs H)
include hX

/-- The copy that a load's issue has made of a byte. -/
theorem fill_ev (D : Doo t x i 0 (.issue .bulkMb) i0) (hc : t.1.val = c) (hl : Lead t) (hw : wp t = if β = 3 then 13 else 12) (hB : RdB k c β g B) (hn : x.ph = 1 ∧ x.n = B + fslot β α) (hR : Rg β α (g % 3) p) : ∃ a, Stg k d runs P ts H c g β α 0 a ∧ H.In a (sm c p) ∧ H.Writes a := by
  subst hc
  obtain ⟨⟨r, hs⟩, h1⟩ := id D
  obtain ⟨r1, j, hr, hj, -⟩ := W.own h1
  rw [W.in_runs hs.rec_] at hr; cases hr
  have hd := hs.is
  unfold Is at hd
  generalize hx : x.act = a at hd
  cases hd <;> (try simp at hj)
  case cp => exact absurd (List.mem_of_getElem? hj) (by simp)
  case load n o o' v u s f z' hs' hw' ha' =>
    have hst := W.st hs
    obtain ⟨-, -, β', α', g', B', hβ', hα', hB', hw1, hn', rfl, rfl⟩ := at_load hst hx
    -- the entry is this one
    have key : offK β' α' (g' % 3) = offK β α (g % 3) ∧ lenK β' = lenK β := by
      have h2 := hn.2
      have hα := hR.2.2.1
      obtain ⟨e1, e2, e3⟩ := RdB.place hB hB' (a := fslot β α) (a' := fslot β' α') (by unfold fslot; split <;> (try split) <;> (try split) <;> (try split at hα) <;> omega) (by unfold fslot; split <;> (try split) <;> (try split) <;> (try split at hα') <;> omega) (by omega)
      have hβ := hR.2.1
      have hw3 : β = 3 ↔ β' = 3 := by constructor <;> intro h <;> simp [h] at hw hw1 <;> rw [hw] at hw1 <;> split at hw1 <;> omega
      subst e1
      have e4 : β = β' ∧ α = α' := by
        rcases five hβ with rfl | rfl | rfl | rfl | rfl <;> rcases five hβ' with rfl | rfl | rfl | rfl | rfl <;> simp [fslot] at e2 e3 hα hα' hw3 ⊢ <;> omega
      rw [e4.1, e4.2]; exact ⟨rfl, rfl⟩
    rw [key.1, key.2] at hw'
    have hm := (hw' (sm t.1 p)).2 (mem_by.2 ⟨p, rfl, hR.2.2.2.1, hR.2.2.2.2⟩)
    have un {j : Nat} {b0 : Access Loc Nat .unit} (hb : (([[⟨s, .read .weak (.feed .src) v⟩, ⟨f, .copy 0⟩, .signal (mb t.1 o') (.mb 0 (-(lenK β' : Nat))) u] ++ if z'.isEmpty then [] else [⟨z', .write .weak 0⟩]] : List (List (Access Loc Nat .unit)))[0]?).bind (·[j]?) = some b0) :
        ∃ (e : E) (b : Access Loc E .unit), H.ev e = .unit i0 b ∧ ∃ name' : E → Name (Thread k) Loc, (⟨b.fp, b.op.mapR name'⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i 0)⟩ := by
      obtain ⟨e, i1, b, he, hi1, hb⟩ := hX.unit_event (t := t) (n := i) (u := 0) (j := j) (W.in_runs hs.rec_) hb (x := .issue .bulkMb) (by simp [ownAt, W.in_runs hs.rec_])
      have := W.only hs rfl h1 hi1; subst this
      exact ⟨e, b, he, hb⟩
    rcases hm with hm | hm
    · obtain ⟨e, ⟨fp, op⟩, he, name, hb⟩ := un (j := 1) rfl
      simp only [Access.mk.injEq] at hb
      obtain ⟨rfl, hb⟩ := hb
      cases op <;> simp [Op.mapR] at hb
      exact ⟨e, .fill D rfl hw hl hB hn he (.inl ⟨_, rfl⟩) (fun l hl => (hw' l).1 (.inl hl)) (List.ne_nil_of_mem hm), by simpa [Exec.In, Exec.fp, he] using hm, by simp [Exec.Writes, acc?, he, Op.writes]⟩
    · have hz : z' ≠ [] := List.ne_nil_of_mem hm
      obtain ⟨e, ⟨fp, op⟩, he, name, hb⟩ := un (j := 3) (b0 := ⟨z', .write .weak 0⟩) (by simp [hz])
      simp only [Access.mk.injEq] at hb
      obtain ⟨rfl, hb⟩ := hb
      cases op <;> simp [Op.mapR] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨e, .fill D rfl hw hl hB hn he (.inr rfl) (fun l hl => (hw' l).1 (.inr hl)) hz, by simpa [Exec.In, Exec.fp, he] using hm, by simp [Exec.Writes, acc?, he, Op.writes]⟩
  all_goals (rcases j with _ | _ | j <;> (try simp at hj) <;> (try cases hj))

/-- **A stage's bytes are filled before they are read.** -/
theorem Stg.source (h : Stg k d runs P ts H c g β α κ e) (hκ : κ = 1 ∨ κ = 3 ∨ κ = 4) (hR : Rg β α (g % 3) p) (hg : β < 3 → g < its k c) : ∃ a, Stg k d runs P ts H c g β α 0 a ∧ H.In a (sm c p) ∧ H.Writes a := by
  have hα := hR.2.2.1
  have fq {m : Nat} {q : E} (hβ : β < 3) (hq : Waits (.qFull c (g % 3)) m q) (hj : g / 3 < m) : ∃ a, Stg k d runs P ts H c g β α 0 a ∧ H.In a (sm c p) ∧ H.Writes a := by
    rw [ite_eq_left hβ] at hα
    obtain rfl : α = 0 := by omega
    have hB : RdB k c β g (128 * hd k c g) := .inl ⟨hβ, hg hβ, rfl⟩
    obtain rfl | rfl | rfl : β = 0 ∨ β = 1 ∨ β = 2 := by omega
    · obtain ⟨u, xa, i, i0, a, v, n, h1, h2, h3, h4, h5, h6, D, -⟩ := W.heard_qcopy hq hj (b := 0) (by decide)
      rw [eq3] at h5
      exact W.fill_ev hX D h1 h3 (by simp [h2]) hB ⟨h4, by simp [fslot]; omega⟩ hR
    · obtain ⟨u, xa, i, a, y, h1, h2, h3, h4, h5, D, hy, hp⟩ := W.heard_q14 hq hj
      rw [eq3] at h4 h5
      obtain ⟨q', hq', -⟩ := W.turned_q D h1 h2 h5 ⟨h3, by omega⟩ hy
      obtain ⟨u, xa, i, i0, a, v, n, h1, h2, h3, h4, h5, h6, D, -⟩ := W.heard_scopy hq' (Nat.lt_succ_self _)
      rw [eq3] at h5
      exact W.fill_ev hX D h1 h3 (by simp [h2]) hB ⟨h4, by simp [fslot]; omega⟩ hR
    · obtain ⟨u, xa, i, i0, a, v, n, h1, h2, h3, h4, h5, h6, D, -⟩ := W.heard_qcopy hq hj (b := 1) (by decide)
      rw [eq3] at h5
      exact W.fill_ev hX D h1 h3 (by simp [h2]) hB ⟨h4, by simp [fslot]; omega⟩ hR
  have fs {q : E} (hβ : β = 1) (hq : Waits (.qScale c (g % 3)) (g / 3 + 1) q) : ∃ a, Stg k d runs P ts H c g β α 0 a ∧ H.In a (sm c p) ∧ H.Writes a := by
    subst hβ
    obtain rfl : α = 0 := by simpa using hα
    obtain ⟨u, xa, i, i0, a, v, n, h1, h2, h3, h4, h5, h6, D, -⟩ := W.heard_scopy hq (Nat.lt_succ_self _)
    rw [eq3] at h5 h6
    exact W.fill_ev hX D h1 h3 (by simp [h2]) (.inl ⟨by decide, h6, rfl⟩) ⟨h4, by simp [fslot]; omega⟩ hR
  have fks {q : E} (hβ : β = 4) (hq : Waits (.kScale c (g % 3)) (g / 3 + 1) q) : ∃ a, Stg k d runs P ts H c g β α 0 a ∧ H.In a (sm c p) ∧ H.Writes a := by
    subst hβ
    obtain ⟨u, xa, i, i', i0, a, v, n, h1, h2, h3, h4, h5, h6, h7, D, -⟩ := W.heard_kscopy hq (Nat.lt_succ_self _) (b := α) (by simpa using hα)
    rw [eq3] at h6 h7
    exact W.fill_ev hX D h1 h3 (by simp [h2]) (.inr ⟨by decide, i', h5, h6, rfl⟩) ⟨h4, by simp only [fslot]; simpa [Nat.add_assoc] using h7⟩ hR
  cases h with
  | fill => omega
  | turn => omega
  | load D h1 hw hb hB hn =>
    rcases hB with ⟨h3, hg', rfl⟩ | ⟨h3, i', hi, ho', rfl⟩
    · obtain ⟨q, hq, -⟩ := W.turned_q D h1 hw hg' ⟨hn.1, by omega⟩ rfl
      exact fs (by omega) hq
    · obtain ⟨q, hq, -⟩ := W.turned_k D h1 hw hi ho' ⟨hn.1, by omega⟩ rfl
      exact fks (by omega) hq
  | weigh D h1 hw hb hg' hn =>
    obtain ⟨q, hq, -⟩ := W.read_q D h1 hw hg' ⟨hn.1, by omega⟩ rfl
    exact fq (by omega) hq (by omega)
  | use D ha h1 hw hl hb hB hph hn he hne hf =>
    rcases hB with ⟨h3, hg', rfl⟩ | ⟨h3, i', hi, ho', rfl⟩
    · obtain ⟨q, hq, -⟩ := W.used_q D ha.1 h1 hw hl hg' ⟨hph, by omega⟩
      exact fq h3 hq (by omega)
    · obtain ⟨q, hq, -⟩ := W.used_k D ha.1 h1 hw hl hi ho' ⟨hph, by omega⟩
      have h5 := hR.2.1
      obtain rfl | rfl : β = 3 ∨ β = 4 := by omega
      · obtain ⟨u, xa, i, i2, i0, a, v, n, h1, h2, h3, h4, h5, h6, h7, D, -⟩ := W.heard_kcopy hq (Nat.lt_succ_self _) (b := α) (by simpa using hα)
        rw [eq3] at h6 h7
        exact W.fill_ev hX D h1 h3 (by simp [h2]) (.inr ⟨by decide, i2, h5, h6, rfl⟩) ⟨h4, by simp only [fslot]; simpa [Nat.add_assoc] using h7⟩ hR
      · obtain ⟨u, xa, i, i2, a, y, h1, h2, h3, h4, h5, h6, h7, D, hy, hp⟩ := W.heard_kown hq (Nat.lt_succ_self _) (b := 1) (by decide)
        rw [eq3] at h6 h7
        obtain ⟨q', hq', -⟩ := W.turned_k D h1 h2 h5 h6 ⟨h4, by omega⟩ hy
        exact fks rfl hq'

/-- A stage's byte. -/
theorem protect_shared {done : Prop} (hc : c < 148) (hp : p < 203520) : H.Protected' (sm c p) done := by
  have hs := W.sp_sm c p
  refine .of_plain (T := fun e => H.In e (sm c p) ∧ ∃ β α g κ, β < 5 ∧ α < (if β < 3 then 1 else 3) ∧ κ < 5 ∧ (β < 3 → g < its k c) ∧ Stg k d runs P ts H c g β α κ e ∧ Rg β α (g % 3) p) W.ha ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e hi _ hl
    exact ⟨hl, (W.shared_at hp hi hl).2⟩
  · intro w hi hl
    rw [W.init_val hi hl, sm_eq]; rfl
  · rintro e ⟨-, β, α, g, κ, -, -, -, -, h, -⟩
    exact (Stg.data W h).1
  · rintro e ⟨-, β, α, g, κ, -, -, -, -, h, -⟩ hw
    exact (Stg.data W h).2.1 hw
  · rintro a b ⟨hla, β, α, g, κ, hβ, hα, hκ, hg, h, hR⟩ ⟨hlb, β', α', g', κ', hβ', hα', hκ', hg', h', hR'⟩ hw hne hu
    obtain ⟨rfl, rfl, hs3⟩ := Rg.inj hR hR'
    have ha3 : α < 3 := by split at hα <;> omega
    have ha0 : β < 3 → α = 0 := fun h => by rw [ite_eq_left h] at hα; omega
    have hw' := (Stg.data W h).2.2.2 hw
    have hk4 {κ : Nat} {e : E} (h : Stg k d runs P ts H c g β α κ e) : (κ = 4 → β = 2) ∧ (κ = 1 ∨ κ = 2 ∨ κ = 3 → β ≠ 2) := by cases h <;> omega
    rcases Nat.lt_trichotomy g g' with hlt | rfl | hlt
    · exact .inl (Stg.lt W h h' hs3 hκ hκ' hc hβ ha3 ha0 hg hne (.inl hlt))
    · have k1 := hk4 h; have k2 := hk4 h'
      rcases Nat.lt_trichotomy κ κ' with hlt | rfl | hlt
      · exact .inl (Stg.lt W h h' rfl hκ hκ' hc hβ ha3 ha0 hg hne (by omega))
      · rcases Stg.inj W h h' hw' hla hlb with h | h
        · exact (hne h).elim
        · have := hu h.1; rw [h.2] at this; cases this
      · exact .inr (Stg.lt W h' h rfl hκ' hκ hc hβ ha3 ha0 hg hne.symm (by omega))
    · exact .inr (Stg.lt W h' h hs3.symm hκ' hκ hc hβ ha3 ha0 hg' hne.symm (.inl hlt))
  · rintro e ⟨hle, β, α, g, κ, hβ, hα, hκ, hg, h, hR⟩ hrd
    right
    have ha3 : α < 3 := by split at hα <;> omega
    have ha0 : β < 3 → α = 0 := fun h => by rw [ite_eq_left h] at hα; omega
    have hκ' := (Stg.data W h).2.2.1 hrd
    have h2 : κ = 4 → β = 2 := by cases h <;> omega
    obtain ⟨a, ha, hl, hw⟩ := Stg.source W hX h hκ' hR hg
    have hne : a ≠ e := by
      rintro rfl
      have h0 := (Stg.data W ha).2.2.1 hrd; omega
    exact ⟨a, ⟨hl, β, α, g, 0, hβ, hα, by decide, hg, ha, hR⟩, hw, hl, hne, Stg.lt W ha h rfl (by decide) hκ hc hβ ha3 ha0 hg hne (by omega)⟩
  · intro _ e hrem
    rw [hs.2]
    obtain ⟨hm, hl, -, hne⟩ := id hrem
    rw [hs.2] at hne
    have own {t : Thread k} {x : Entry} {i j : Nat} {y : Ev Loc} (D : Doo t x i j y e) (hc : t.1.val = c) : H.InLifetime c e := (hne (by rw [originCta, D.ev]; exact (W.cta_own D.ev).trans hc)).elim
    have unit_ {t : Thread k} {x : Entry} {i j : Nat} {y : Ev Loc} {i0 : E} {b : Access Loc E .unit} (D : Doo t x i j y i0) (he : H.ev e = .unit i0 b) (hc : t.1.val = c) : H.InLifetime c e := (hne (by rw [originCta, he]; exact (W.cta_own D.ev).trans hc)).elim
    obtain ⟨-, β, α, g, κ, -, -, -, -, h, -⟩ := W.shared_at hp hrem.not_init hl
    cases h with
    | fill D hc _ _ _ _ he => exact unit_ D he hc
    | load D hc => exact own D hc
    | turn D hc => exact own D hc
    | weigh D hc => exact own D hc
    | use D _ hc _ _ _ _ _ _ he => exact unit_ D he hc

/-! ## The host's bytes -/

/-- A byte of the host's: read alone, or the output's, which one store writes. -/
theorem protect_host (hk : (∃ i o, l = .heap i o) ∨ ∃ n j, l = .byte n none j) : H.Protected' l ((k.prog d).Complete runs) := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  have sp : H.space l ≠ .shared ∧ H.space l ≠ .tmem ∧ H.space l ≠ .local := by
    rw [show H.space l = d.V.spaceOf l by rw [hsp]; rfl]
    rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp [Vars.spaceOf]
    · simp only [Vars.spaceOf]; split <;> simp
  by_cases ho : OutByte k l
  · refine .of_plain (T := fun e => ∃ t x i g j h, Puts k d runs P ts H l e t x i g j h) W.ha ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro e hi _ hl
      rcases W.heap_at hi hl hk with ⟨-, -, h | h⟩ | h
      · exact (out_fixed W.set ho h).elim
      · exact (h ho).elim
      · exact h
    · intro w hi hl
      rw [W.init_val hi hl]; rcases init_host k d hk with ⟨n, h⟩ | h <;> rw [h] <;> rfl
    · rintro e ⟨t, x, i, g, j, h, hp⟩
      obtain ⟨fp, v, D⟩ := hp.do_; exact .write D.ev
    · rintro e ⟨t, x, i, g, j, h, hp⟩ -
      obtain ⟨fp, v, D⟩ := hp.do_; exact ⟨_, by simp [Exec.wv, acc?, D.ev]; rfl⟩
    · rintro a b ⟨t, x, i, g, j, h, hp⟩ ⟨t', x', i', g', j', h', hp'⟩ - hne -
      exact (hne (Puts.one W hp hp')).elim
    · rintro e ⟨t, x, i, g, j, h, hp⟩ hr
      obtain ⟨fp, v, D⟩ := hp.do_; simp [Exec.Reads, acc?, D.ev, Op.reads] at hr
    · intro _ e hr; exact (hr.2.2.1.elim sp.1 sp.2.1).elim
  · refine hX.read_only' W.ha (init_host k d hk) (by simp [sp.1, sp.2.1]) sp.2.2 fun hi hl => ?_
    rcases W.heap_at hi hl hk with ⟨h1, h2, -⟩ | ⟨_, _, _, _, _, _, h⟩
    · exact ⟨h2, h1⟩
    · exact (ho (Puts.out W h)).elim
end Play
end Lachesis.SparseScores.Pf
