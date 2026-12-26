import Kernels.MoeGemmSecond.CellOrder

/-! # Every cell is protected -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' β κ κ' q r : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Celt" => Cel k d runs P ts H

/-- A copy of scales writes numbers. -/
theorem cp_num {fp : Fp} {q : E} (he : H.ev e = .unit i0 ⟨fp, .copy q⟩) (D : Doo t x i 0 (.issue (.tcCp true)) i0) (hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p)) : ∃ n, H.wv e = .num n := by
  rcases W.evu he with ⟨t', i', x', r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, h', -⟩
  · obtain ⟨⟨r1, hs⟩, hev⟩ := D
    have h1 := hw.issue
    rw [hev] at h1
    simp only [Event.own.injEq, Prod.mk.injEq, Ev.issue.injEq] at h1
    obtain ⟨rfl, ⟨-, rfl⟩, -, rfl⟩ := h1
    have := hs.tag.symm.trans hw.seen.tag; cases this
    have hop := hw.op
    have hd := hw.seen.is
    have ho := W.off hw.seen
    unfold Is at hd; unfold Off at ho
    have hac := hw.acc
    have hr := hw.read; have hcp := hw.copy
    have hct := W.set.cta t
    generalize x.act = a at hd hac hop ho
    unfold Act.op at hop
    split at hop <;> simp at hop
    cases hac with
    | cpS => have := hr _ _ _ rfl; cases this
    | @cpW o col h w hh hw4 =>
      obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcp _ rfl
      simp only [Op.copy.injEq] at h5; subst h5
      cases hd with
      | cp hl hu =>
        obtain ⟨v, s, g1, g2, g3⟩ := hu h hh w hw4
        rw [g1] at h6
        simp [cpUnit] at h6; subst h6
        obtain ⟨fp2, op2⟩ := b2'
        have h10 := h9 _ _ _ rfl
        simp only at h8 h10; subst h8 h10
        have : H.wv e = H.rv q := by simp [Exec.wv, he, acc?]
        rw [this]
        refine fed_value W.ha (by simp [Exec.Reads, acc?, h7, Op.reads]) (by simp [Exec.obj, acc?, h7, Op.obj]) fun l hl => ?_
        obtain ⟨p, rfl, p1, p2⟩ := mem_by.1 (g3.1 l (by simpa [Exec.In, Exec.fp, h7] using hl))
        exact hf _ (by unfold ld; omega) p (by omega)
  · cases h'

/-- What a use of a cell is as an access. -/
theorem cel_data (h : Celt c r q e) (hu : IsUnit H e) (hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p)) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ H.proxy e ≠ .texture ∧ (∀ a, H.operand? e ≠ some (.map a)) := by
  obtain ⟨i9, b9, h9⟩ := hu
  have tx : H.proxy e ≠ .texture := unit_ne_texture (i := i9) (by simp [issueOf, h9])
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | @sum _ _ _ _ _ _ b D hw hl hc hg hn he hq hb hf =>
    obtain ⟨fp, op⟩ := b
    rcases hb with ⟨n, h⟩ | ⟨-, v, h⟩ <;> simp only at h <;> subst h
    · exact ⟨.unit_write he, fun _ => ⟨n, by simp [Exec.wv, acc?, he]⟩, tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
    · exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  | @scale _ _ _ _ _ _ b D hw hl hc hg hn he hq hb hf =>
    obtain ⟨fp, op⟩ := b
    obtain ⟨v, h⟩ := hb; simp only at h; subst h
    exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  | @cp _ _ _ _ _ _ _ b D hw hl hc hg hβ hn he hq hb hw4 hf' =>
    obtain ⟨fp, op⟩ := b
    obtain ⟨v, h⟩ := hb; simp only at h; subst h
    exact ⟨.copy he, fun _ => W.cp_num he D hf, tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  | load D hw hc hg hn he hq => exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩

theorem cel_kind (h : Celt c r q e) : IsUnit H e ∨ (∃ t x i j n v p, Doo t x i j (.acc ⟨cells (ld c) ++ cells (ld c + 1), .rmw .weak (.alloc n 16) none v⟩) e ∧ x.act = .alloc p ∧ 1 < j ∧ ln t = 0 ∧ t.1.val = ld c) ∨ ∃ t x i v p, Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc (c % 2) 0 16) none v⟩) e ∧ x.act = .dealloc p ∧ ln t = 0 ∧ t.1.val = c := by
  cases h with
  | grant D hq hj h0 hc => exact .inr (.inl ⟨_, _, _, _, _, _, _, D, hq, hj, h0, hc⟩)
  | free D hq h0 hc => exact .inr (.inr ⟨_, _, _, _, _, D, hq, h0, hc⟩)
  | sum D hw hl hc hg hn he => exact .inl ⟨_, _, he⟩
  | scale D hw hl hc hg hn he => exact .inl ⟨_, _, he⟩
  | cp D hw hl hc hg hβ hn he => exact .inl ⟨_, _, he⟩
  | load D hw hc hg hn he => exact .inl ⟨_, _, he⟩

variable (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) {done : Prop} (hL : done → Done k d runs F' z)
include hX hP

theorem cel_cause (hc : c < 148) (hr : r < 128) (ha : ¬H.IsInit a) (hb : ¬H.IsInit b) (hla : H.In a (.cell c r q)) (hlb : H.In b (.cell c r q)) (hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p)) (h : H.BaseCause a b) (hne : a ≠ b) : H.Cause a b := by
  have side {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.cell c r q)) : H.proxy e ≠ .texture ∧ ∀ a, H.operand? e ≠ some (.map a) := by
    have hC := (W.cel_at hP hi hl).2.2.2
    rcases W.cel_kind hC with hu | ⟨t, x, i, j, n, v, p, D, -⟩ | ⟨t, x, i, v, p, D, -⟩
    · exact (W.cel_data hC hu hf).2.2
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
  exact h.on_cell hla hlb (by rw [(W.space_ _).1]; rfl) hne (side ha hla).2 (side hb hlb).2 (side ha hla).1 (side hb hlb).1

/-- What a use of a cell reads was written, after the grant. -/
theorem cel_source (hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p)) (hi : ¬H.IsInit e) (hu : IsUnit H e) (hl : H.In e (.cell c r q)) (hr : H.Reads e) : ∃ a, IsUnit H a ∧ H.Writes a ∧ H.In a (.cell c r q) ∧ a ≠ e ∧ H.Cause a e := by
  obtain ⟨hc, hr1, hq1, hC⟩ := W.cel_at hP hi hl
  have fin {a : E} {i1 : E} {b1 : Access Loc E .unit} (he : H.ev a = .unit i1 b1) (hop : (∃ n, b1.op = .write .weak n) ∨ ∃ q, b1.op = .copy q) (hla : H.In a (.cell c r q)) (hne : ¬H.Reads a) (hp : H.BaseCause a e) : ∃ a, IsUnit H a ∧ H.Writes a ∧ H.In a (.cell c r q) ∧ a ≠ e ∧ H.Cause a e := by
    have hne' : a ≠ e := by rintro rfl; exact hne hr
    exact ⟨a, ⟨_, _, he⟩, by rcases hop with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Exec.Writes, acc?, he, h, Op.writes], hla, hne', W.cel_cause hX hP hc hr1 (by rintro ⟨_, _, h⟩; rw [he] at h; cases h) hi hla hl hf hp hne'⟩
  obtain ⟨i9, b9, h9⟩ := hu
  cases hC with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | @sum t x i i0 g j b D hw hl' hct hg hn he hq hb hfp =>
    obtain ⟨hpos, v, hop⟩ : (0 < j ∨ g % 16 ≠ 0) ∧ ∃ v, b.op = .read .weak (.feed .acc) v := by
      rcases hb with ⟨n, h⟩ | h
      · simp [Exec.Reads, acc?, he, h, Op.reads] at hr
      · exact h
    have hgg : 16 * (g / 16) / 16 = g / 16 := by omega
    obtain ⟨x1, i1, i2, a, b1, n, h1, h2, hlt, D', ha, hop', -, hla⟩ := W.sum_source hX D hw hl' hct hc (g := 16 * (g / 16)) (by omega) ⟨hn.1, by omega⟩ hr1 (q := q) (by rw [hgg]; exact hq)
    rw [hgg] at D'
    exact fin ha (.inl ⟨n, hop'⟩) hla (by simp [Exec.Reads, acc?, ha, hop', Op.reads]) (W.piped D' D ((W.idx D' D).1 hlt) ha he (by rw [hop, hop']; simp [Op.operand?, pipes]) nofun).reach
  | @scale t x i i0 g j b D hw hl' hct hg hn he hq hb hfp =>
    obtain ⟨v, hop⟩ := hb
    obtain ⟨β, hβ, hqβ⟩ : ∃ β, (β = 2 ∨ β = 3) ∧ colOfB β ≤ q ∧ q < colOfB β + 4 := by
      have : q < 264 := by
        rw [Exec.In, Exec.fp, he] at hl
        rcases hfp with h | h
        · have hl := (show Loc.cell c r q ∈ b.fp from hl); rw [h] at hl; unfold scaleA at hl; obtain ⟨r1, hr', h⟩ := List.mem_map.1 hl; rw [List.mem_range] at hr'; cases h; omega
        · have hl := (show Loc.cell c r q ∈ b.fp from hl); rw [h] at hl; unfold scaleB at hl; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl; obtain ⟨_, _, _, _, h⟩ := hl; cases h; omega
      by_cases h : q < 260
      · exact ⟨2, .inl rfl, by unfold colOfB; omega⟩
      · exact ⟨3, .inr rfl, by unfold colOfB; omega⟩
    obtain ⟨x1, i1, i2, a, b1, w, a1, h1, h2, D', ha, hop', -, -, hla⟩ := W.cp_source hX D hw hl' hct hc (g := 4 * (g / 4)) (by omega) (by omega) ⟨hn.1, by omega⟩ hβ hr1 hqβ
    exact fin ha (.inr ⟨a1, hop'⟩) hla (by simp [Exec.Reads, acc?, ha, hop', Op.reads]) (W.piped D' D (lt_at h1 hn.1 (by omega)) ha he (by rw [hop, hop']; simp [Op.operand?, pipes]) fun _ => ⟨_, hla, hl⟩).reach
  | cp D hw hl' hct hg hβ hn he hq hb hw4 hfp => obtain ⟨_, h⟩ := hb; simp [Exec.Reads, acc?, he, h, Op.reads] at hr
  | @load t x i i0 g o h v D hw hct hg hn he hq =>
    obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.tile_open D hct hw hg ⟨hn.1, by omega⟩
    obtain ⟨u, xa, ia, i2, sg, v', h1, h2, h3, h4, h5, D2, -, -⟩ := W.heard_tfull (j := g / 8 / 2) hq1 (by omega)
    have hgg : 16 * (g / 8) / 16 = g / 8 := by omega
    obtain ⟨x1, i1, i3, a, b1, n, h6, h7, hlt, D', ha, hop', -, hla⟩ := W.sum_source hX D2 h2 h3 h1 hc (g := 16 * (g / 8)) (by omega) ⟨h4, by omega⟩ hr1 (q := q) (by rw [hgg]; exact hq)
    exact fin ha (.inl ⟨n, hop'⟩) hla (by simp [Exec.Reads, acc?, ha, hop', Op.reads])
      (((W.worked (it := g / 8) D' h2 h3 rfl ⟨h6, by omega⟩ ha (by rw [hop']; rfl) hq1 (by omega) h1).path hp1).path (edge he rfl))

omit hX hP in
theorem cells_stage {rc : Rec} {fp : Fp} {v : Val} (hs : Seen k d runs P ts t i x rc) (hq : x.act = .alloc p) (hj : (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨fp, .rmw .weak (.alloc n 16) none v⟩)) : j = 3 := by
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd
  case allocLane => rcases j with _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast] at hj
  case allocEven blk _ _ _ _ => cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hj ⊢
  case allocOdd => rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hj

/-- A grant's cells were unheld. -/
theorem grant_cells (hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p)) {w : Val} (hc : c < 148) (hr : r < 128) (hq9 : q < 512) (D : Doo t x i j (.acc ⟨cells (ld c) ++ cells (ld c + 1), .rmw .weak (.alloc n 16) none w⟩) e) (hq : x.act = .alloc p) (hj : 1 < j) (h0 : ln t = 0) (hct : t.1.val = ld c) : w = .unheld := by
  have hlt := W.set.cta t
  have mem {l : Loc} (hl : H.In e l) : ∃ c' r' q', l = .cell c' r' q' ∧ ld c' = ld c ∧ c' < 148 ∧ r' < 128 := by
    have hl : l ∈ cells (ld c) ++ cells (ld c + 1) := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl
    rcases List.mem_append.1 hl with h | h <;> obtain ⟨r', hr', q', _, h⟩ := mem_cells.1 h
    · exact ⟨_, _, _, h, ld_idem c, by omega, hr'⟩
    · exact ⟨_, _, _, h, by unfold ld; omega, by unfold ld at hct ⊢; omega, hr'⟩
  have hr := W.ha.read_initial (r := e) (v := .unheld) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.cell (ld c) 0 0, by simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact List.mem_append_left _ (mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩)⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain ⟨c', r', q', rfl, -⟩ := mem hl'
      rw [W.init_val hy hl]; rfl)
    (fun {y l} hw hy hl hl' hne => by
      obtain ⟨c', r', q', rfl, h1, h2, h3⟩ := mem hl'
      obtain ⟨-, -, -, hC⟩ := W.cel_at hP hy hl
      have hX' := hX
      refine W.cel_cause hX hP h2 h3 (not_init_own D.ev) hy hl' hl hf ?_ hne.symm
      rcases W.cel_kind hC with hu | ⟨t', x', i', j', n', v', p', D', hq', hj', h0', hc'⟩ | ⟨t', x', i', v', p', D', hq', h0', hc'⟩
      · exact W.cel_first hC hu D hq (by rw [hct, h1])
      · exfalso
        obtain rfl := W.alloc_lane D D' hq hq' (by rw [hct, hc', h1]) h0 h0'
        obtain ⟨⟨rc, hs⟩, e1⟩ := id D; obtain ⟨⟨rc', hs'⟩, e2⟩ := id D'
        obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' ((W.grant_past D hq).2.trans (W.grant_past D' hq').2.symm)
        obtain ⟨m, m', b1, b2, -⟩ : ∃ j1 j2 : Nat, (rc.own[j]?).bind (·[j1]?) = some (Ev.acc ⟨cells (ld c) ++ cells (ld c + 1), .rmw .weak (.alloc n 16) none w⟩) ∧ (rc.own[j']?).bind (·[j2]?) = some (Ev.acc ⟨cells (ld c') ++ cells (ld c' + 1), .rmw .weak (.alloc n' 16) none v'⟩) ∧ True := by
          obtain ⟨m, _, b1, -⟩ := W.index_eq hs e1 e1
          obtain ⟨m', _, b2, -⟩ := W.index_eq hs e2 e2
          exact ⟨m, m', b1, b2, trivial⟩
        have hjj : j = j' := (W.cells_stage hs hq b1).trans (W.cells_stage hs hq b2).symm
        subst hjj
        exact hne (W.only hs (W.alloc_single hs hq b1 hj) e2 e1)
      · exact W.grant_free D hq D' hq' rfl (by rw [hct, hc', ld_idem, h1]))
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

omit hP in
/-- Who is past the pair's second meeting finds the cells granted. -/
theorem grant_ex (D : Doo t x i j y e) (hx : 51 < x.at_ k t.1) (hc : ld t.1 = ld c) : ∃ (a : E) (u : Thread k) (x' : Entry) (i' j' q' : Nat) (v' : Val) (m : Nat), Doo u x' i' j' (.acc ⟨cells (ld c) ++ cells (ld c + 1), .rmw .weak (.alloc m 16) none v'⟩) a ∧ 1 < j' ∧ x'.act = .alloc q' ∧ ln u = 0 ∧ u.1.val = ld c := by
  obtain ⟨yb, ib, w, b1, hib, hk, Db⟩ := W.meet_wait D (n := 1) (by decide) (by simpa [meetAt] using hx)
  obtain ⟨u, hu1, hu2⟩ := W.thread (ld c) 64 (by rw [← hc]; have := W.set.cta t; unfold ld; omega) (by decide)
  have hw : wp u = 2 := by change u.2.val / 32 = 2; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  obtain ⟨ya, ia, y2, a2, Da, hy2, hka, -, hp⟩ := W.meet_all Db (by decide) (u := u) (by rw [hu1, ld_idem, hc])
  obtain ⟨⟨_, hsa⟩, hea⟩ := Da
  obtain ⟨i', r, hlt, hs⟩ := W.past_ hsa (x' := ⟨0, 3, 3, .alloc 125⟩) (by unfold plan prog start; rw [hw]; simp) (by
    simp [meetAt] at hka; unfold Entry.key; simp only; unfold Entry.at_ Entry.key at hka; omega)
  have hd := hs.is
  unfold Is at hd
  obtain ⟨n, v, h2⟩ : ∃ n v, r.own[3]? = some [Ev.acc ⟨cells (ld c) ++ cells (ld c + 1), .rmw .weak (.alloc n 16) none v⟩] := by
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocEven _ hc hb => rw [hu1]; exact ⟨_, _, rfl⟩
    | allocOdd _ hc => rw [hu1] at hc; unfold ld at hc; omega
  obtain ⟨a, Da⟩ := W.do_ hX hs (j := 3) (p := 0) (by rw [h2]; rfl)
  exact ⟨a, u, _, i', 3, _, v, n, Da, by decide, rfl, h0, hu1⟩

omit hX hP in
/-- The issue of work on cells. -/
theorem cel_issue (h : Celt c r q e) (hu : IsUnit H e) : ∃ t x i i0 y b, Doo t x i 0 y i0 ∧ H.ev e = .unit i0 b ∧ ld t.1 = ld c ∧ 51 < x.at_ k t.1 := by
  have big (t : Thread k) {x : Entry} (h : x.ph = 1) : 51 < x.at_ k t.1 := by have := W.past_big (k := k) (d := d) t.1; unfold Entry.at_ Entry.key; rw [h]; omega
  obtain ⟨i9, b9, h9⟩ := hu
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | sum D hw hl hc hg hn he => exact ⟨_, _, _, _, _, _, D, he, by rw [hc, ld_idem], big _ hn.1⟩
  | scale D hw hl hc hg hn he => exact ⟨_, _, _, _, _, _, D, he, by rw [hc, ld_idem], big _ hn.1⟩
  | cp D hw hl hc hg hβ hn he => exact ⟨_, _, _, _, _, _, D, he, by rw [hc, ld_idem], big _ hn.1⟩
  | load D hw hc hg hn he => exact ⟨_, _, _, _, _, _, D, he, by rw [hc], big _ hn.1⟩

omit hX hP in
theorem grant_in {v : Val} (hr : r < 128) (hq : q < 512) (D : Doo t x i j (.acc ⟨cells (ld c) ++ cells (ld c + 1), .rmw .weak (.alloc n 16) none v⟩) a) : H.In a (.cell c r q) := by
  simp only [Exec.In, Exec.fp, D.ev, Ev.fp]
  have hcc : c = ld c ∨ c = ld c + 1 := by unfold ld; omega
  rcases hcc with h | h
  · exact List.mem_append_left _ (mem_cells.2 ⟨r, hr, q, hq, by rw [← h]⟩)
  · exact List.mem_append_right _ (mem_cells.2 ⟨r, hr, q, hq, by rw [← h]⟩)

omit hX hP in
theorem free_one' {p' : Nat} {v v' : Val} (D : Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc (c % 2) 0 16) none v⟩) a) (hq : x.act = .dealloc p) (h0 : ln t = 0) (hct : t.1.val = c) (D' : Doo u x' i' 2 (.acc ⟨cells c, .rmw .weak (.dealloc (c % 2) 0 16) none v'⟩) b) (hq' : x'.act = .dealloc p') (h0' : ln u = 0) (hct' : u.1.val = c) : a = b := by
  have e1 := W.free_past D hq; have e2 := W.free_past D' hq'
  obtain rfl : t = u := thr_ext (hct.trans hct'.symm) (e1.1.trans e2.1.symm) (h0.trans h0'.symm)
  obtain ⟨⟨rc, hs⟩, h1⟩ := D; obtain ⟨⟨rc', hs'⟩, h2⟩ := D'
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (e1.2.trans e2.2.symm)
  obtain ⟨m, m', b1, b2, b3⟩ := W.index_eq hs h1 h2
  refine b3 ?_
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd with
  | @dealloc _ _ _ _ _ blk =>
    cases blk <;> rcases m with _ | _ | m <;> rcases m' with _ | _ | m' <;> simp [met, h0, (cells_ne (l := pairAlloc t.1) nofun).symm] at b1 b2 ⊢

/-- What a free finds in its cells are numbers. -/
theorem free_cells (hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p)) {w : Val} (D : Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc (c % 2) 0 16) none w⟩) e) (hq : x.act = .dealloc p) (h0 : ln t = 0) (hc : t.1.val = c) : ∃ n, w = .num n := by
  have hr : ∃ n, H.rv e = .num n := by
    refine (W.ha.wf.rv_wf e (by simp [Exec.Reads, acc?, D.ev, Op.reads])).number fun y l hrf => ?_
    obtain ⟨hw, -, hyl, hl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hl' : l ∈ cells c := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl
    obtain ⟨r, hr, q, hq9, rfl⟩ := mem_cells.1 hl'
    -- the grant
    obtain ⟨a0, u, x', i', j', q', v', m', Da, hm, hq', h0', hc'⟩ := W.grant_ex hX D (by rw [(W.free_past D hq).2]; have := W.past_big (k := k) (d := d) t.1; omega) (by rw [hc])
    have hcc : c = ld c ∨ c = ld c + 1 := by unfold ld; omega
    have hc148 : c < 148 := by rw [← hc]; exact W.set.cta t
    have hla : H.In a0 (.cell c r q) := W.grant_in hr hq9 Da
    have hac : H.Cause a0 e := by
      have hne : a0 ≠ e := by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this
      exact W.cel_cause hX hP hc148 hr (not_init_own Da.ev) (not_init_own D.ev) hla hl hf (W.grant_free Da hq' D hq rfl (by rw [hc, hc', ld_idem])) hne
    by_cases hi : H.IsInit y
    · exact (W.ha.no_read_init hrf hi (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) hla (not_init_own Da.ev) (by rintro rfl; have := Da.ev.symm.trans D.ev; simp at this) hac).elim
    obtain ⟨-, -, -, hC⟩ := W.cel_at hP hi hyl
    rcases W.cel_kind hC with hu | ⟨t', x1, i1, j1, n', v1, p', D', hq1, hj1, h01, hc1⟩ | ⟨t', x1, i1, v1, p', D', hq1, h01, hc1⟩
    · obtain ⟨n, hn⟩ := (W.cel_data hC hu hf).2.1 hw
      rw [hn]; rfl
    · obtain rfl := W.grant_cells hX hP hf hc148 hr hq9 D' hq1 hj1 h01 hc1
      simp only [Exec.wv, acc?, D'.ev]; rfl
    · have : y = e := by
        by_contra hne
        exact hne (W.free_one' D' hq1 h01 hc1 D hq h0 hc)
      subst this
      exact (W.ha.rf_self hrf hi).elim
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

include hL in
/-- **Every cell is used well.** -/
theorem protect_cell (hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p)) (hc : c < 148) (hr : r < 128) (hq9 : q < 512) : H.Protected (.cell c r q) done := by
  have hsp : H.space (.cell c r q) = .tmem := by rw [(W.space_ _).1]; rfl
  have at_ {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.cell c r q)) := (W.cel_at hP hi hl).2.2.2
  have cs {a b : E} (ha : ¬H.IsInit a) (hb : ¬H.IsInit b) (hla : H.In a (.cell c r q)) (hlb : H.In b (.cell c r q)) (h : H.BaseCause a b) (hne : a ≠ b) : H.Cause a b := W.cel_cause hX hP hc hr ha hb hla hlb hf h hne
  refine ⟨fun {a b} hne hw _ hi hi' hl hl' hu => .inr ?_, fun {e w} hread hi ho hl hw hl' => ?_, fun hfed {e} hi _ hl op hop => ?_, fun {a b} hco hadj hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [hsp]; exact nofun, fun hd e hr => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · exact (W.cel_order hX (at_ hi hl) (at_ hi' hl') hl hl' hw hne hu hc hr).imp (fun h => cs hi hi' hl hl' h hne) fun h => .inl (cs hi' hi hl' hl h hne.symm)
  · have hu : IsUnit H e := by
      rcases W.cel_kind (at_ hi hl) with hu | ⟨t, x, i, j, n, v, p, D, -⟩ | ⟨t, x, i, v, p, D, -⟩
      · exact hu
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
    obtain ⟨a, hua, hwa, hla, hne, hca⟩ := W.cel_source hX hP hf hi hu hl hread
    have hia : ¬H.IsInit a := by obtain ⟨_, _, h⟩ := hua; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
    by_cases hiw : H.IsInit w
    · exact .inr (.inr ⟨a, hwa, hla, W.ha.wf.co_init _ _ hiw hwa ⟨_, hl', hla⟩ (by rintro rfl; exact hia hiw), hne, hca⟩)
    rcases W.cel_kind (at_ hiw hl') with huw | ⟨t, x, i, j, n, v, p, D, hq, hj, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · exact .inl ((W.cel_data (at_ hiw hl') huw hf).2.1 hw)
    · have hne' : w ≠ a := by rintro rfl; obtain ⟨_, _, h⟩ := hua; rw [D.ev] at h; cases h
      exact .inr (.inr ⟨a, hwa, hla, W.ha.co_of_cause hw hwa ⟨_, hl', hla⟩ hne' (cs hiw hia hl' hla (W.cel_first (at_ hia hla) hua D hq hct) hne'), hne, hca⟩)
    · have hne' : e ≠ w := by rintro rfl; obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
      exact .inr (.inl (cs hi hiw hl hl' (W.cel_last (at_ hi hl) hu D hq rfl hct) hne'))
  · rcases W.cel_kind (at_ hi hl) with hu | ⟨t, x, i, j, n, v, p, D, hq, hj, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨ho, -, hd⟩ := (W.cel_data (at_ hi hl) hu hf).1
      exact hd op hop fun hr => hfed.value W.ha hr ho
    · obtain rfl := W.grant_cells hX hP hf hc hr hq9 D hq hj h0 hct
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    · obtain ⟨n, rfl⟩ := W.free_cells hX hP hf D hq h0 hct
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  · -- a unit writes: before it is the grant, or a unit's number
    obtain ⟨hwa, -, -⟩ := W.ha.wf.co_wf _ _ hco
    have hub : IsUnit H b := by
      rcases W.cel_kind (at_ hi hl') with hu | ⟨t, x, i, j, n, v, p, D, -⟩ | ⟨t, x, i, v, p, D, -⟩
      · exact hu
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
    by_cases hia : H.IsInit a
    · exfalso
      obtain ⟨t, x, i, i0, y, b1, D, he, hct, hx⟩ := W.cel_issue (at_ hi hl') hub
      obtain ⟨a0, u, x', i', j', q', v', m', Da, hm, hq', h0', hc'⟩ := W.grant_ex hX D hx hct
      have hla := W.grant_in hr hq9 Da
      have hw0 : H.Writes a0 := by simp [Exec.Writes, acc?, Da.ev, Op.writes]
      have hi0 : ¬H.IsInit a0 := not_init_own Da.ev
      have hne : a0 ≠ b := by rintro rfl; rw [Da.ev] at he; cases he
      exact hadj a0 (W.ha.wf.co_init _ _ hia hw0 ⟨_, hl, hla⟩ (by rintro rfl; exact hi0 hia)) (W.ha.co_of_cause hw0 hwo.1 ⟨_, hla, hl'⟩ hne (cs hi0 hi hla hl' (W.cel_first (at_ hi hl') hub Da hq' hc') hne))
    rcases W.cel_kind (at_ hia hl) with hu | ⟨t, x, i, j, n, v, p, D, hq, hj, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨n, hn⟩ := (W.cel_data (at_ hia hl) hu hf).2.1 hwa
      rw [hn] at hobj; cases hobj
    · obtain rfl := W.grant_cells hX hP hf hc hr hq9 D hq hj h0 hct
      simp [Exec.wv, acc?, D.ev, Op.mapR, Upd.eval, Val.obj] at hobj
    · have hne : b ≠ a := by rintro rfl; exact W.ha.wf.co_irrefl _ hco
      exact W.ha.co_cycle hco (W.ha.co_of_cause hwo.1 hwa ⟨_, hl', hl⟩ hne (cs hi hia hl' hl (W.cel_last (at_ hi hl') hub D hq rfl hct) hne))
  · have hho : H.home (.cell c r q) = c := by rw [(W.space_ _).2]; rfl
    rw [hho]
    have hrl := hr.2.1; have hri := hr.not_init
    rcases W.cel_kind (at_ hri hrl) with hu | ⟨t, x, i, j, n, v, p, D, hq, hj, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨t, x, i, i0, y, b1, D, he, hct, hx⟩ := W.cel_issue (at_ hri hrl) hu
      exact W.life (hL hd) hX hct.symm hc D (by omega) (.inr (by simp [issueOf, he])) fun u x' i' w b hu' Db => W.cel_meet (at_ hri hrl) hu Db (by rw [hu'])
    · refine W.life (hL hd) hX (by rw [hct, ld_idem]) hc D (by rw [(W.grant_past D hq).2]; decide) (.inl rfl) fun u x' i' w b hu' Db => W.last_own Db D (by rw [(W.grant_past D hq).2]; have := W.past_big (k := k) (d := d) t.1; omega) (by rw [hct, hu', ld_idem])
    · refine (hr.2.2.2 ?_).elim
      rw [hho, originCta, D.ev]; exact (W.cta_own D.ev).trans hct
  · rcases W.cel_kind (at_ hi hl) with hu | ⟨t, x, i, j, n, v, p, D, hq, hj, h0, hct⟩ | ⟨t, x, i, v, p, D, hq, h0, hct⟩
    · obtain ⟨n, hn⟩ := (W.cel_data (at_ hi hl) hu hf).2.1 hw
      rw [hn]; rfl
    · obtain rfl := W.grant_cells hX hP hf hc hr hq9 D hq hj h0 hct
      simp only [Exec.wv, acc?, D.ev]; rfl
    · obtain ⟨n, rfl⟩ := W.free_cells hX hP hf D hq h0 hct
      simp only [Exec.wv, acc?, D.ev]; rfl
end Play
end Lachesis.MoeGemmSecond
