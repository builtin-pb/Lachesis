import Kernels.FA4Causal.CastTime

/-! # Which write a unit's read of a cell takes -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem rowCells_get {c w l a n j : Nat} : (rowCells c w l a n)[j]? = some x ↔ j < n ∧ x = .cell c (32 * (w % 4) + l) (a + j) := by
  unfold rowCells
  rw [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨y, h, rfl⟩
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    simp at h1 h2; subst h2; exact ⟨h1, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨j, by simp [h], rfl⟩

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h r s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f w : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B : Nat}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c

omit W in
theorem tim_ex (h : Celt c r p e) (hu : IsUnit H e) : ∃ T, Tim e T := by
  obtain ⟨i9, b9, h9⟩ := hu
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | score D he hc | prob D he hc | sum D he hc | ld D he hc | st D he hc | again D he hc | out D he hc => exact ⟨_, _, _, _, _, _, _, D, he, hc, rfl⟩

theorem tim_same (h : H.SameUnit a b) (hA : Tim a A) (hB : Tim b B) : A = B := by
  obtain ⟨t', x', i', op', i0', b1', D', he', hc', rfl⟩ := hA
  obtain ⟨t2, x2, i2, op2, i02, b12, D2, he2, hc2, rfl⟩ := hB
  obtain ⟨i3, h1, h2⟩ := h
  simp only [issueOf, he', he2, Option.some.injEq] at h1 h2
  subst h1; subst h2
  exact (W.tim_is D' (e := b) he2 hc' ⟨_, _, _, _, _, _, D2, he2, hc2, rfl⟩).symm

omit W in
theorem unit_self (h : IsUnit H e) : H.SameUnit e e := by obtain ⟨i, b, h⟩ := h; exact ⟨i, by simp [issueOf, h], by simp [issueOf, h]⟩

/-- The entry behind a work on a cell. -/
theorem cel_do (h : Celt c r p e) (he : H.ev e = .unit i0 b1) : ∃ t x i op, Doo t x i 0 (.issue op) i0 ∧ isTc x.act = true := by
  cases h with
  | grant D => rw [D.ev] at he; cases he
  | free D => rw [D.ev] at he; cases he
  | score D h _ _ hx | prob D h _ _ hx | sum D h _ _ hx | ld D h _ _ hx | st D h _ _ hx | out D h _ _ hx => rw [h] at he; cases he; exact ⟨_, _, _, _, D, congrArg (fun y : Entry => isTc y.act) hx⟩
  | @again _ _ _ _ _ _ _ _ _ _ _ w _ D h _ _ hx => rw [h] at he; cases he; exact ⟨_, _, _, _, D, (congrArg (fun y : Entry => isTc y.act) hx).trans (by cases w <;> rfl)⟩

/-- A work reads or writes. -/
theorem read_only (h : Celt c r p e) (hu : IsUnit H e) (hr : H.Reads e) : ¬H.Writes e := by
  obtain ⟨i9, b9, h9⟩ := hu
  have rw_ {i0 : E} {b1 : Access Loc E .unit} (he : H.ev e = .unit i0 b1) (h : (∃ v, b1.op = .write .weak v) ∨ ∃ o v, b1.op = .read .weak (.feed o) v) : ¬H.Writes e := by
    rcases h with ⟨v, h⟩ | ⟨o, v, h⟩
    · simp [Exec.Reads, acc?, he, h, Op.reads] at hr
    · simp [Exec.Writes, acc?, he, h, Op.writes]
  have ad {ac : Bool} {o : Op E .unit} (h : AddsTo ac o) : (∃ v, o = .write .weak v) ∨ ∃ a v, o = .read .weak (.feed a) v := h.imp (fun ⟨v, h⟩ => ⟨_, h⟩) fun ⟨_, v, h⟩ => ⟨_, v, h⟩
  cases h with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | score D he _ _ _ _ _ _ _ hb => exact rw_ he (ad hb)
  | prob D he _ _ _ _ _ _ _ _ hb => exact rw_ he (.inr ⟨_, _, hb⟩)
  | sum D he _ _ _ _ _ _ _ _ hb => exact rw_ he (ad hb)
  | ld D he => exact rw_ he (.inr ⟨_, _, rfl⟩)
  | st D he => exact rw_ he (.inl ⟨_, rfl⟩)
  | @again _ _ _ _ _ _ _ _ _ _ _ w b1 D he _ _ _ _ _ _ _ _ _ hb => cases w <;> obtain ⟨v, h⟩ := hb <;> [exact rw_ he (.inr ⟨_, _, h⟩); exact rw_ he (.inl ⟨_, h⟩)]
  | out D he => exact rw_ he (.inr ⟨_, _, rfl⟩)

/-- One unit writes a cell once. -/
theorem one_write (ha : Celt c r p a) (hla : H.In a (.cell c r p)) (hlb : H.In b (.cell c r p)) (hwa : H.Writes a) (hwb : H.Writes b) (hu : H.SameUnit a b) : a = b := by
  obtain ⟨i3, h1, h2⟩ := hu
  have wr {i0 : E} {b1 : Access Loc E .unit} {a : E} (hw : H.Writes a) (he : H.ev a = .unit i0 b1) : b1.op.writes = true := by simpa [Exec.Writes, acc?, he] using hw
  obtain ⟨b1, he1⟩ : ∃ b1, H.ev a = .unit i3 b1 := by unfold issueOf at h1; split at h1 <;> simp at h1; subst h1; exact ⟨_, by assumption⟩
  obtain ⟨b2, he2⟩ : ∃ b1, H.ev b = .unit i3 b1 := by unfold issueOf at h2; split at h2 <;> simp at h2; subst h2; exact ⟨_, by assumption⟩
  obtain ⟨t, x, i, op, D, hx⟩ := W.cel_do ha he1
  obtain ⟨t', i', n, j, rc, y, b0, g1, g2, g3, g4, g5, -, -, -, g6, g7, -⟩ := W.V.of_unit he1
  obtain ⟨j', b3, g8, g9, -, -, ⟨g10, -⟩, g11⟩ := g7 he2
  refine (g11 ?_).symm
  have g12 := D.ev.symm.trans g1
  simp only [Event.own.injEq, Prod.mk.injEq] at g12
  obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := g12
  obtain ⟨⟨r', hs⟩, -⟩ := D
  obtain rfl := Option.some.inj (hs.rec_.symm.trans g2)
  have i1 : Loc.cell c r p ∈ b0.fp := by rw [← g5]; simpa [Exec.In, Exec.fp, he1] using hla
  have i2 : Loc.cell c r p ∈ b3.fp := by rw [← g9]; simpa [Exec.In, Exec.fp, he2] using hlb
  have w1 : b0.op.writes = true := by rw [← g6]; exact wr hwa he1
  have w2 : b3.op.writes = true := by rw [← g10]; exact wr hwb he2
  have hd := hs.is
  unfold Is at hd
  have pr {c a : Nat} {A B : Fp} {tm ac : Bool} {U : List (Access Loc Nat .unit)} (hU : Product c a A B tm ac U) {j : Nat} {b : Access Loc Nat .unit} (h : U[j]? = some b) (hw : b.op.writes = true) : j = if ac then 3 else 2 := by
    obtain ⟨vA, vB, vC, ws, f, -, rfl, -⟩ := hU
    cases ac <;> rcases j with _ | _ | _ | _ | j <;> simp at h <;> first | rfl | (subst h; cases hw)
  have st {xs : List Loc} {vs : List Nat} {j : Nat} {b : Access Loc Nat .unit} (h : ((xs.zip vs).map fun (x, v) => (⟨[x], .write .weak (v : Nat)⟩ : Access Loc Nat .unit))[j]? = some b) (hl : Loc.cell c r p ∈ b.fp) : xs[j]? = some (.cell c r p) := by
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_zip_eq_some, Prod.exists] at h
    obtain ⟨x, v, ⟨h1, -⟩, rfl⟩ := h
    rw [h1, List.mem_singleton.1 hl]
  generalize x.act = ac at hd hx
  cases hd <;> first | (cases hx; done) | skip
  · rename_i vs hv
    rcases n with _ | n <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none] at g4 g8
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at g4
      obtain ⟨_, -, rfl⟩ := g4; cases w1
    · cases g4
  · rcases n with _ | n <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none] at g4 g8
    · obtain ⟨h1, h2⟩ := rowCells_get.1 (st g4 i1)
      obtain ⟨h3, h4⟩ := rowCells_get.1 (st g8 i2)
      simp only [Loc.cell.injEq] at h2 h4; omega
    · cases g4
  all_goals
    rename_i hU
    rcases n with _ | n <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none] at g4 g8
    · rw [pr hU g4 w1, pr hU g8 w2]
    · cases g4

variable (hP : ∀ t, P t = runs t)
include hP

/-- **A read takes the last write before it.** -/
theorem takes (he : Celt c r p e) (hue : IsUnit H e) (hre : H.Reads e) (hB : Tim e B) (ha : Celt c r p a) (hua : IsUnit H a) (hwa : H.Writes a) (hA : Tim a A) (hlt : A < B) (hla : H.In a (.cell c r p))
    (gap : ∀ w N, Celt c r p w → IsUnit H w → H.Writes w → Tim w N → N ≤ A ∨ B ≤ N) (hrf : H.rf w (.cell c r p) e) : w = a := by
  obtain ⟨hw, -, hl, hle⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have ni {e : E} (h : IsUnit H e) : ¬H.IsInit e := by obtain ⟨_, _, h⟩ := h; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
  have hae : ¬H.SameUnit a e := fun h => by have := W.tim_same h hA hB; omega
  have hne : a ≠ e := by rintro rfl; exact hae (unit_self hua)
  have h1 : H.Cause a e := by
    rcases W.time_order hP ha he hua hue hwa hae hA hB with ⟨-, h⟩ | ⟨h, -⟩
    · exact W.cel_cause hP (ni hua) (ni hue) hla hle h hne
    · omega
  by_contra hwn
  have ovr (h : H.Cause w a) : False := W.ha.no_read_overwritten hrf hwa hla (Ne.symm hwn) hne h1 (W.ha.co_of_cause hw hwa ⟨_, hl, hla⟩ hwn h)
  by_cases hi : H.IsInit w
  · exact W.ha.no_read_init hrf hi hwa hla (ni hua) hne h1
  have hC := (W.cel_at hP hi hl).2.2
  rcases W.cel_kind hP hC with huw | ⟨t, x, i, s, v, b, D, hx, h0, hct⟩ | ⟨t, x, i, s, v, D, hx, h0, hct⟩
  · obtain ⟨N, hN⟩ := tim_ex hC huw
    by_cases hsa : H.SameUnit w a
    · exact hwn (W.one_write hC hl hla hw hwa hsa)
    by_cases hse : H.SameUnit w e
    · obtain ⟨i3, h3, h4⟩ := hse
      exact (W.ha.time.2 _ _ _ hrf (.single (.inr (.inl ⟨⟨i3, h4, h3⟩, W.read_only he hue hre, hw⟩)))).elim
    have hwe : w ≠ e := by rintro rfl; exact hse (unit_self huw)
    rcases gap w N hC huw hw hN with h | h
    · rcases W.time_order hP hC ha huw hua hw hsa hN hA with ⟨-, h⟩ | ⟨h, -⟩
      · exact ovr (W.cel_cause hP hi (ni hua) hl hla h hwn)
      · omega
    · rcases W.time_order hP hC he huw hue hw hse hN hB with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact W.ha.not_cause_rf hrf (W.cel_cause hP (ni hue) hi hle hl h hwe.symm)
  · exact ovr (W.cel_cause hP hi (ni hua) hl hla (W.cel_first hP ha hua D hx hct) hwn)
  · exact W.ha.not_cause_rf hrf (W.cel_cause hP (ni hue) hi hle hl (W.cel_last hP he hue D hx rfl hct) (by rintro rfl; obtain ⟨_, _, h⟩ := hue; rw [D.ev] at h; cases h))
end Play
end Lachesis.FA4Causal
