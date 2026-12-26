import Kernels.MoeGemmSecond.CellSafe

/-! # The cells are protected -/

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

theorem uacc_mma {s a q0 u j c l : Nat} {acc : Bool} {b : Access Loc Nat .unit} {c1 r1 q1 : Nat} (h : UAcc k d c l (.mma s a acc q0) u j b) (hl : Loc.cell c1 r1 q1 ∈ b.fp) : c1 = ld c + u := by
  have := h.place hl
  cases h with
  | mma hh hU hj =>
    obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
    have cell (h : Loc.cell c1 r1 q1 ∈ ds) : c1 = ld c + u := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; cases h; rfl
    rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
    · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
      rcases h with ⟨-, _, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
      · obtain ⟨o, h6, -⟩ := h _ hl; rw [sm_eq] at h6; cases h6
      · exact cell ((h _).1 hl)
      · rcases h with h | h <;> rw [h] at hl
        · unfold scaleA at hl; obtain ⟨_, -, h⟩ := List.mem_map.1 hl; cases h; rfl
        · unfold scaleB at hl; simp only [List.mem_flatMap, List.mem_map] at hl; obtain ⟨_, -, _, -, h⟩ := hl; cases h; rfl
    · obtain rfl := List.mem_singleton.1 hj; exact cell hl

theorem uacc_cp {o col u j c l : Nat} {b : Access Loc Nat .unit} {c1 r1 q1 : Nat} (h : UAcc k d c l (.cp o col) u j b) (hl : Loc.cell c1 r1 q1 ∈ b.fp) : u = 4 * (c1 - ld c) + r1 / 32 := by
  cases h with
  | cpS _ _ _ hs => obtain ⟨p, h, -⟩ := mem_by.1 (hs _ hl); rw [sm_eq] at h; cases h
  | cpW hh hq =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    obtain ⟨r2, hr2, j2, hj2, h⟩ := hl; cases h; omega

variable (hX : (k.prog d).Executes runs H)
include hX

/-- What an entry is when its work is known. -/
theorem act_of {rc : Rec} {a : AsyncOp} (hs : Seen k d runs P ts t i x rc) (hi : H.ev i0 = .own t (t, i) 0 (.issue a)) : x.act.op = some a := by
  obtain ⟨r1, j, hr, hj, -⟩ := W.own hi
  rw [W.in_runs hs.rec_] at hr; cases hr
  have hd := hs.is
  unfold Is at hd
  generalize x.act = a at hd
  cases hd
  case tcld => rcases j with _ | j <;> simp [met] at hj; exact congrArg some hj
  case cp => have := List.mem_of_getElem? hj; simp at this; exact congrArg some this.2.symm
  case mma => rcases j with _ | _ | j <;> simp at hj <;> exact congrArg some hj
  case commit => rcases j with _ | _ | j <;> simp at hj <;> exact congrArg some hj
  case load | store => rcases j with _ | j <;> simp at hj <;> exact congrArg some hj
  all_goals (exfalso; rcases j with _ | _ | j <;> simp [met] at hj)

/-- **Two uses of a cell, one a write, are in order.** -/
theorem cel_order (ha : Celt c r q a) (hb : Celt c r q b) (hla : H.In a (.cell c r q)) (hlb : H.In b (.cell c r q)) (hw : H.Writes a) (hne : a ≠ b) (hu : H.SameUnit a b → (H.operand? b).any (· != .acc)) (hc : c < 148) (hr : r < 128) : H.BaseCause a b ∨ H.BaseCause b a := by
  have same {t : Thread k} {x x' : Entry} {i i' : Nat} {a1 a2 : AsyncOp} {i0 i1 : E} {b1 b2 : Access Loc E .unit} (D : Doo t x i 0 (.issue a1) i0) (D' : Doo t x' i' 0 (.issue a2) i1) (hp : x.ph = x'.ph) (hn : x.n = x'.n) (h1 : H.ev a = .unit i0 b1) (h2 : H.ev b = .unit i1 b2) (hop : (∃ s, a1 = .mma s (256, 128)) ∨ a1 = .tcCp true) (hno : b2.op.operand?.any (· != .acc) = false) : False := by
    obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
    obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hp, hn])
    obtain ⟨u, u', j, j', b0, b0', g1, g2, f1, f2, hi⟩ := W.unit_same hs e1 h1 e2 h2
    have hop' := W.act_of hX hs e1
    have l1 : Loc.cell c r q ∈ b0.fp := by rw [← f1]; simpa [Exec.In, Exec.fp, h1] using hla
    have l2 : Loc.cell c r q ∈ b0'.fp := by rw [← f2]; simpa [Exec.In, Exec.fp, h2] using hlb
    have huu : u = u' := by
      rcases hop with ⟨s, rfl⟩ | rfl
      · unfold Act.op at hop'
        split at hop' <;> simp at hop'
        rename_i ha
        rw [ha] at g1 g2
        have := W.uacc_mma g1 l1; have := W.uacc_mma g2 l2; omega
      · unfold Act.op at hop'
        split at hop' <;> simp at hop'
        rename_i ha
        rw [ha] at g1 g2
        have := W.uacc_cp g1 l1; have := W.uacc_cp g2 l2; omega
    have := hi huu; subst this
    have := hu ⟨_, by simp [issueOf, h1]; rfl, by simp [issueOf, h2]⟩
    simp only [operand?, acc?, h2, Option.bind_some, hno] at this; cases this
  have pp {t t' : Thread k} {x x' : Entry} {i i' : Nat} {y y' : Ev Loc} {i0 i1 : E} (D : Doo t x i 0 y i0) (D' : Doo t' x' i' 0 y' i1) (hl : Lead t) (hl' : Lead t') (h1 : t.1.val = ld c) (h2 : t'.1.val = ld c) (hw : wp t = 1) (hw' : wp t' = 1) : t = t' := W.lead_ext hl hl' (h1.trans h2.symm) (hw.trans hw'.symm)
  have ov : H.Overlap a b := ⟨_, hla, hlb⟩
  cases ha with
  | @grant t x i j n v p D hq hj h0 hct =>
    cases hb with
    | @grant t' x' i' j' n' v' p' D' hq' hj' h0' hct' =>
      obtain rfl := W.alloc_lane D D' hq hq' (hct.trans hct'.symm) h0 h0'
      obtain ⟨⟨rc, hs⟩, e1⟩ := id D; obtain ⟨⟨rc', hs'⟩, e2⟩ := id D'
      obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' ((W.grant_past D hq).2.trans (W.grant_past D' hq').2.symm)
      rcases Nat.lt_trichotomy j j' with h | rfl | h
      · exact .inl (.of_po_acc (W.po e1 e2 (.inr ⟨rfl, h⟩)) e1 e2)
      · obtain ⟨m, m', b1, -⟩ := W.index_eq hs e1 e2
        exact (hne (W.only hs (W.alloc_single hs hq b1 hj) e1 e2)).elim
      · exact .inr (.of_po_acc (W.po e2 e1 (.inr ⟨rfl, h⟩)) e2 e1)
    | free D' hq' h0' hct' => exact .inl (W.grant_free D hq D' hq' rfl (by rw [hct, hct', ld_idem]))
    | sum D' hw' hl' hct' hg' hn' he' hq' hb' hf' => exact .inl (W.cel_first (r := r) (.sum D' hw' hl' hct' hg' hn' he' hq' hb' hf') ⟨_, _, he'⟩ D hq hct)
    | scale D' hw' hl' hct' hg' hn' he' hq' hb' hf' => exact .inl (W.cel_first (r := r) (.scale D' hw' hl' hct' hg' hn' he' hq' hb' hf') ⟨_, _, he'⟩ D hq hct)
    | cp D' hw' hl' hct' hg' hβ' hn' he' hq' hb' hw4' hf' => exact .inl (W.cel_first (r := r) (.cp D' hw' hl' hct' hg' hβ' hn' he' hq' hb' hw4' hf') ⟨_, _, he'⟩ D hq hct)
    | load D' hw' hct' hg' hn' he' hq' => exact .inl (W.cel_first (r := r) (.load D' hw' hct' hg' hn' he' hq') ⟨_, _, he'⟩ D hq hct)
  | @free t x i v p D hq h0 hct =>
    cases hb with
    | grant D' hq' hj' h0' hct' => exact .inr (W.grant_free D' hq' D hq rfl (by rw [hct, hct', ld_idem]))
    | @free t' x' i' v' p' D' hq' h0' hct' =>
      exfalso
      have e1 := W.free_past D hq; have e2 := W.free_past D' hq'
      obtain rfl : t = t' := thr_ext (hct.trans hct'.symm) (e1.1.trans e2.1.symm) (h0.trans h0'.symm)
      obtain ⟨⟨rc, hs⟩, h1⟩ := D; obtain ⟨⟨rc', hs'⟩, h2⟩ := D'
      obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (e1.2.trans e2.2.symm)
      obtain ⟨m, m', b1, b2, b3⟩ := W.index_eq hs h1 h2
      refine hne (b3 ?_)
      have hd := hs.is
      unfold Is at hd; rw [hq] at hd
      cases hd with
      | @dealloc _ _ _ _ _ blk =>
        cases blk <;> rcases m with _ | _ | m <;> rcases m' with _ | _ | m' <;> simp [met, h0, (cells_ne (l := pairAlloc t.1) nofun).symm] at b1 b2 ⊢
    | sum D' hw' hl' hct' hg' hn' he' hq' hb' hf' => exact .inr (W.cel_last (r := r) (.sum D' hw' hl' hct' hg' hn' he' hq' hb' hf') ⟨_, _, he'⟩ D hq rfl hct)
    | scale D' hw' hl' hct' hg' hn' he' hq' hb' hf' => exact .inr (W.cel_last (r := r) (.scale D' hw' hl' hct' hg' hn' he' hq' hb' hf') ⟨_, _, he'⟩ D hq rfl hct)
    | cp D' hw' hl' hct' hg' hβ' hn' he' hq' hb' hw4' hf' => exact .inr (W.cel_last (r := r) (.cp D' hw' hl' hct' hg' hβ' hn' he' hq' hb' hw4' hf') ⟨_, _, he'⟩ D hq rfl hct)
    | load D' hw' hct' hg' hn' he' hq' => exact .inr (W.cel_last (r := r) (.load D' hw' hct' hg' hn' he' hq') ⟨_, _, he'⟩ D hq rfl hct)
  | @sum t x i i0 g j b1 D hw1 hl hct hg hn he hq hb1 hf =>
    obtain ⟨n, hop⟩ : ∃ n, b1.op = .write .weak n := by
      rcases hb1 with h | ⟨-, v, h⟩
      · exact h
      · simp [Exec.Writes, acc?, he, h, Op.writes] at hw
    cases hb with
    | grant D' hq' hj' h0' hct' => exact .inr (W.cel_first (r := r) (.sum D hw1 hl hct hg hn he hq hb1 hf) ⟨_, _, he⟩ D' hq' hct')
    | free D' hq' h0' hct' => exact .inl (W.cel_last (r := r) (.sum D hw1 hl hct hg hn he hq hb1 hf) ⟨_, _, he⟩ D' hq' rfl hct')
    | @sum t' x' i' i0' g' j' b1' D' hw' hl' hct' hg' hn' he' hq' hb' hf' =>
      obtain rfl := pp D D' hl hl' hct hct' hw1 hw'
      have hacc : g / 16 % 2 = g' / 16 % 2 := by omega
      have hop' : b1'.op.operand? = none ∨ b1'.op.operand? = some .acc := by rcases hb' with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> simp [Op.operand?]
      have hop1 : b1.op.operand? = none := by rw [hop]; rfl
      rcases Nat.lt_trichotomy x.n x'.n with h | h | h
      · exact .inl (W.piped D D' (lt_at hn.1 hn'.1 h) he he' (by rcases hop' with h | h <;> rw [hop1, h, hacc] <;> simp [pipes]) nofun).reach
      · exact (same D D' (hn.1.trans hn'.1.symm) h he he' (.inl ⟨_, rfl⟩) (by rcases hop' with h | h <;> rw [h] <;> rfl)).elim
      · exact .inr (W.piped D' D (lt_at hn'.1 hn.1 h) he' he (by rcases hop' with h | h <;> rw [hop1, h, hacc] <;> simp [pipes]) nofun).reach
    | scale D' hw' hl' hct' hg' hn' he' hq' hb' hf' => omega
    | cp D' hw' hl' hct' hg' hβ' hn' he' hq' hb' hw4' hf' => unfold colOfB at hq'; omega
    | @load t' x' i' i0' g' o1 h1 v' D' hw' hct' hg' hn' he' hq' =>
      have ho : b1.op.obj = false := by rw [hop]; rfl
      have hpar : g / 16 % 2 = g' / 8 % 2 := by omega
      by_cases hle : g / 16 ≤ g' / 8
      · left
        obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.tile_open D' hct' hw' hg' ⟨hn'.1, by omega⟩
        rw [← hpar] at hq1
        exact ((W.worked (it := g / 16) D hw1 hl rfl ⟨hn.1, by omega⟩ he ho hq1 (by omega) hct).path hp1).path (edge he' rfl)
      · right
        obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := W.sum_open D rfl hw1 hct hg ⟨hn.1, by omega⟩
        obtain ⟨xa, ia, a1, y1, h2, h3, Da, hy, hp2⟩ := W.heard_tempty (u := t') (j := g' / 8 / 2) hq1 (by omega) (by rw [hct']) hw'
        have hb9 := W.past_big (k := k) (d := d) t'.1
        exact ((W.load_over D' hw' (by rw [hct']; exact hg') hn' he' Da hy (by unfold Entry.at_ Entry.key; rw [h2, h3]; omega)).path (hp2.trans hp1)).path (edge he ho)
  | scale D hw1 hl hct hg hn he hq hb1 hf => obtain ⟨_, h⟩ := hb1; simp [Exec.Writes, acc?, he, h, Op.writes] at hw
  | load D hw1 hct hg hn he hq => simp [Exec.Writes, acc?, he, Op.writes] at hw
  | @cp t x i i0 g β w b1 D hw1 hl hct hg hβ hn he hq hb1 hw4 hf =>
    obtain ⟨s1, hop⟩ := id hb1
    have hop1 : b1.op.operand? = none := by rw [hop]; rfl
    cases hb with
    | grant D' hq' hj' h0' hct' => exact .inr (W.cel_first (r := r) (.cp D hw1 hl hct hg hβ hn he hq hb1 hw4 hf) ⟨_, _, he⟩ D' hq' hct')
    | free D' hq' h0' hct' => exact .inl (W.cel_last (r := r) (.cp D hw1 hl hct hg hβ hn he hq hb1 hw4 hf) ⟨_, _, he⟩ D' hq' rfl hct')
    | sum D' hw' hl' hct' hg' hn' he' hq' hb' hf' => unfold colOfB at hq; omega
    | load D' hw' hct' hg' hn' he' hq' => unfold colOfB at hq; omega
    | @scale t' x' i' i0' g' j' b1' D' hw' hl' hct' hg' hn' he' hq' hb' hf' =>
      obtain rfl := pp D D' hl hl' hct hct' hw1 hw'
      obtain ⟨v', hop'⟩ := hb'
      have hop2 : b1'.op.operand? = some .tmem := by rw [hop']; rfl
      rcases Nat.lt_trichotomy x.n x'.n with h | h | h
      · exact .inl (W.piped D D' (lt_at hn.1 hn'.1 h) he he' (by rw [hop1, hop2]; rfl) fun _ => ov).reach
      · omega
      · exact .inr (W.piped D' D (lt_at hn'.1 hn.1 h) he' he (by rw [hop1, hop2]; rfl) nofun).reach
    | @cp t' x' i' i0' g' β' w' b1' D' hw' hl' hct' hg' hβ' hn' he' hq' hb' hw4' hf' =>
      obtain rfl := pp D D' hl hl' hct hct' hw1 hw'
      obtain ⟨s1', hop'⟩ := hb'
      have hop2 : b1'.op.operand? = none := by rw [hop']; rfl
      obtain rfl : β = β' := by unfold colOfB at hq hq'; omega
      have mid {e e' i0 i0' : E} {x x' : Entry} {i i' g g' : Nat} {b1 b1' : Access Loc E .unit} (D : Doo t x i 0 (.issue (.tcCp true)) i0) (D' : Doo t x' i' 0 (.issue (.tcCp true)) i0') (hn : x.ph = 1 ∧ x.n = 64 * g + 6 + β) (hn' : x'.ph = 1 ∧ x'.n = 64 * g' + 6 + β) (hg : g < 16 * its k c)
          (h : g < g') (he : H.ev e = .unit i0 b1) (he' : H.ev e' = .unit i0' b1') (hop1 : b1.op.operand? = none) (hop2 : b1'.op.operand? = none) (hf : b1.fp = (List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * w + r) (colOfB β + j)) : H.BasePath e e' := by
        obtain ⟨x1, i1, im, em, bm, v, h1, h2, Dm, hm, hopm, hin⟩ := W.scale_mid hX D' hw1 hl hct hg ⟨hn'.1, by omega⟩ hβ
        obtain ⟨r', q', h3, h4, h5, h6, h7⟩ := hin w hw4.1
        have hopm' : bm.op.operand? = some .tmem := by rw [hopm]; rfl
        refine (W.piped D Dm (lt_at hn.1 h1 (by omega)) he hm (by rw [hop1, hopm']; rfl) fun _ => ⟨_, ?_, h7⟩).trans (W.piped Dm D' (lt_at h1 hn'.1 (by omega)) hm he' (by rw [hop2, hopm']; rfl) nofun)
        simp only [Exec.In, Exec.fp, he, hf, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨r' - 32 * w, by omega, q' - colOfB β, by omega, by congr 1 <;> omega⟩
      obtain rfl : w = w' := by omega
      rcases Nat.lt_trichotomy g g' with h | rfl | h
      · exact .inl (mid D D' hn hn' hg.1 h he he' hop1 hop2 hf).reach
      · exact (same D D' (hn.1.trans hn'.1.symm) (hn.2.trans hn'.2.symm) he he' (.inr rfl) (by rw [hop2]; rfl)).elim
      · exact .inr (mid D' D hn' hn hg'.1 h he' he hop2 hop1 hf').reach
end Play
end Lachesis.MoeGemmSecond
