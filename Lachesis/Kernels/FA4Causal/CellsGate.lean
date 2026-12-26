import Kernels.FA4Causal.CellsOrder

/-! # Barrier 2: the grant comes before all work, the freeing after it -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c : Nat} {Wo : World} {w l : Nat}
/-- Warps 0 to 12 meet at barrier 2 before the tiles, and warp 12 waits there behind them. -/
theorem bar2_in (hw : w ≤ 12) : ∃ p, (⟨0, 30, 1, .bar p 2 416 true⟩ : Entry) ∈ prog k q c Wo w l := by
  rcases show w < 8 ∨ (8 ≤ w ∧ w < 12) ∨ w = 12 by omega with h | h | rfl
  · refine ⟨1384, in_before (List.mem_append_right _ ?_)⟩
    rw [ite_eq_left h]; exact .tail _ (.head _)
  · refine ⟨4435, in_before (List.mem_append_right _ ?_)⟩
    rw [ite_eq_right (by omega), ite_eq_left h.2]; exact .tail _ (.head _)
  · refine ⟨747, in_before (List.mem_append_right _ ?_)⟩
    exact .tail _ (.head _)
theorem bar2_end : (⟨Wo.T + 1, 0, 1, .bar 1375 2 416 true⟩ : Entry) ∈ prog k q c Wo 12 l := in_fin (.tail _ (.head _))
end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H

omit W in
theorem _root_.Lachesis.FA4Causal.Rarely.bar {W : World} {w l : Nat} {x : Entry} (h : Rarely W w l x) {s n : Nat} {ws : Bool} (hx : x.act = .bar s 2 n ws) : n = 416 ∧ (x.place = (0, 30, 1) ∧ ws = true ∨ x.t = W.T + 1 ∧ (w < 12 → x.s = 1) ∧ (w = 12 → x.place = (W.T + 1, 0, 1) ∧ ws = true)) := by
  unfold Rarely at h; rw [hx] at h; exact h rfl
theorem rare_ (D : Doo t x i j y e) : Rarely (wld runs t) (wp t) (ln t) x.toEntry := by
  obtain ⟨⟨_, hs⟩, -⟩ := D; exact (rarely (W.wp_lt t)).all _ (W.ent hs.came)

variable (hP : ∀ t, P t = runs t)
include hP

/-- What stands at barrier 2 is an entry of it. -/
theorem entry2 (hr : (runs t)[i]? = some rc) (hA : AtBar t.1 2 rc) : ∃ x s n ws, Seen k q runs P ts F' t i x rc ∧ x.act = .bar s 2 n ws := by
  rcases W.seen_or hP hr with hq | ⟨x, hs⟩
  · exact (hq.no_bar hA).elim
  obtain ⟨st, h1, a, h2, h3⟩ := hA
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 h2
  have ha := hs.is.oacc (j := j) (j' := j') (by rw [hj]; exact hj')
  have nb {c' o n : Nat} (h : Loc.bar t.1 2 ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  have nc {c' : Nat} (h : Loc.bar t.1 2 ∈ cells c') : False := by obtain ⟨_, -, _, -, h⟩ := in_cells.1 h; cases h
  refine ⟨x, ?_⟩
  generalize hx : x.act = act at ha
  have two {l1 l2 : Loc} (h : l1 ∈ [l2]) : l1 = l2 := List.mem_singleton.1 h
  cases ha
  case barA => cases two h3; exact ⟨_, _, _, hs, rfl⟩
  case barW => cases two h3; exact ⟨_, _, _, hs, rfl⟩
  case stl hg =>
    exfalso
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h3
    obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte (hg.2 n _ hn); cases h
  case init | test | wait | arrive | told | handle | ld | st | stv | handleW => exact (nb h3).elim
  case grant | freeCells => exact (nc h3).elim
  all_goals cases two h3

/-- **Who is past barrier 2 comes after the arrivals of that round**, each thread's an entry of its own. -/
theorem gate2 {s : Nat} (hs : Seen k q runs P ts F' t i x rc) (hx : x.act = .bar s 2 416 true) (hev : H.ev e = .own t (t, i') j y) (hlt : i < i') (hu : u.1 = t.1) (hn : u.2.val < 416) :
    ∃ (vb vb' : Val) (b : E) (xa : Item) (ia : Nat) (ua : Val) (a : E) (s' n' : Nat) (ws : Bool), Doo t x i 3 (waitEv t.1 2 vb vb') b ∧ Doo u xa ia 2 (arrEv t.1 2 416 416 ua) a ∧ xa.act = .bar s' 2 n' ws ∧ H.BasePath a b ∧ pass t.1 2 (runs u) ia = pass t.1 2 (runs t) i := by
  have U := uses2 W.V W.L (W.clean 1 t.1) le_rfl
  obtain ⟨vb, vb', h2, h3⟩ : ∃ vb vb', rc.own[2]? = some [arrEv t.1 2 416 416 vb] ∧ (rc.own[3]?).bind (·[0]?) = some (waitEv t.1 2 vb vb') := by
    have hd := hs.is
    unfold Is at hd; rw [hx] at hd; cases hd; exact ⟨_, _, rfl, rfl⟩
  obtain ⟨b, Db⟩ := W.there hs hev (.inl hlt) h3
  obtain ⟨ia, ja, ra, ua, a, hra, hA, hpass, ha, -, hp⟩ := W.V.gate U rfl hs.rec_ (j := 2) h2 Db.ev (congrArg Fin.val hu) hn
  obtain ⟨xa, s', n', ws, hsa, hxa⟩ := W.entry2 hP hra (by rw [hu]; exact hA)
  have hja : ja = 2 := by
    obtain ⟨_, _, heq, hr1, j1, hj1⟩ := W.V.of_own ha
    cases heq
    rw [hra] at hr1; cases hr1
    have := hsa.is.oacc hj1
    rw [hxa] at this
    generalize hb : (⟨[.bar t.1 2], .rmw (.strong (.relaxed, .release) .cta) (.bar (416, none) 0 416 1) none ua⟩ : Access Loc Empty .thread) = bb at this
    cases this <;> first | rfl | (simp at hb; done)
  subst hja
  exact ⟨vb, vb', b, xa, ia, ua, a, s', n', ws, Db, ⟨⟨_, hsa⟩, ha⟩, hxa, hp, hpass⟩

/-- **The grant comes before all work.** -/
theorem grant_work {b1 : Access Loc Empty .thread} (D : Doo u x i j (.acc b1) a) (hx : x.act = .alloc s) (hc : t.1 = u.1) (hw : wp t ≤ 12) (D' : Doo t x' i' 0 (.issue op) i1) (hop : op.tcgen05 = true) {a1 a2 a3 : Nat}
    (hf : (⟨a1 + 1, a2, a3, .fence .tcAfter⟩ : Entry) ∈ prog k q t.1 (wld runs t) (wp t) (ln t)) (h2 : (⟨a1 + 1, a2, a3, .fence .tcAfter⟩ : Entry).lt x'.toEntry) : H.BaseCause a i1 := by
  obtain ⟨p, hb⟩ := bar2_in (k := k) (q := q) (c := t.1) (Wo := wld runs t) (l := ln t) hw
  have hlt : (⟨0, 30, 1, .bar p 2 416 true⟩ : Entry).lt x'.toEntry := by unfold Entry.lt at h2 ⊢; dsimp only at h2 ⊢; omega
  obtain ⟨⟨_, hs'⟩, hev⟩ := id D'
  obtain ⟨ib, mb', rb, hib, hsb⟩ := W.done_ hs'.came hb hlt
  have hr := W.rare_ D
  unfold Rarely at hr; rw [hx] at hr
  have hln : ln u < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨vb, vb', b, xa, ia, ua, aa, s', n', ws, Db, Da, hxa, hp, -⟩ := W.gate2 hP hsb rfl hev hib hc.symm (by have h1 : u.2.val / 32 = 12 := hr.1; omega)
  have hr' := (W.rare_ Da).bar hxa
  have hl : x.toEntry.lt xa.toEntry := by
    rcases hr'.2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact lt_place hr.2 h (by plc)
    · exact lt_place (y := xa.toEntry) hr.2 rfl (by plc)
  exact (BaseCause.of_po_acc (W.po_ D Da (.inl (W.lt_ D Da hl))) D.ev Da.ev).path (hp.trans (W.into_work Db rfl D' hop hf (lt_place rfl rfl (by plc)) h2))

open Classical in
/-- **What each thread does before it comes to barrier 2 at the end comes before the freeing.** -/
theorem work_free {y1 : Access Loc Empty .thread} (D' : Doo t x' i' j' (.acc y1) f) (hx : x'.act = .dealloc s) (hy : tcEv (.acc y1) = true) (hc : u.1 = t.1) (hn : u.2.val < 416)
    (hout : ∀ (xa : Item) (ia ja : Nat) (ya : Ev Loc) (a : E), Doo u xa ia ja ya a → tcEv ya = false → xa.t = (wld runs u).T + 1 → H.BaseCause e a) : H.BaseCause e f := by
  have hr := W.rare_ D'
  unfold Rarely at hr; rw [hx] at hr
  have he := bar2_end (k := k) (q := q) (c := t.1) (Wo := wld runs t) (l := ln t)
  rw [← hr.1] at he
  obtain ⟨⟨_, hs'⟩, hev⟩ := id D'
  obtain ⟨ib, mb', rb, hib, hsb⟩ := W.done_ hs'.came he (lt_place rfl hr.2 (by plc))
  obtain ⟨vb, vb', b, xa, ia, ua, a, s', n', ws, Db, Da, hxa, hp, hpass⟩ := W.gate2 hP hsb rfl hev hib hc hn
  have hr' := (W.rare_ Da).bar hxa
  -- it is the second round
  obtain ⟨p0, hb0⟩ := bar2_in (k := k) (q := q) (c := t.1) (Wo := wld runs t) (l := ln t) hr.1.le
  obtain ⟨i2, m2, r2, hi2, hs2⟩ := W.done_ hsb.came hb0 (lt_place rfl rfl (by plc))
  have at_ {t : Thread k} {i : Nat} {x : Item} {r : Rec} {p n : Nat} {w : Bool} (hs : Seen k q runs P ts F' t i x r) (h : x.act = .bar p 2 n w) : AtBar t.1 2 r := by
    have hd := hs.is
    unfold Is at hd; rw [h] at hd; cases hd
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (.head _)), _, .head _, .head _⟩
  have hpos : 0 < pass t.1 2 (runs t) ib := by
    have := cnt_lt (p := fun r => decide (AtBar t.1 2 r)) hs2.rec_ (by simpa using at_ hs2 rfl) hi2
    unfold pass; omega
  have hend : xa.t = (wld runs u).T + 1 := by
    rcases hr'.2 with ⟨h, -⟩ | ⟨h, -⟩
    swap; · exact h
    exfalso
    rw [← hpass] at hpos
    unfold pass at hpos
    obtain ⟨i3, r3, hi3, hr3, hA, -⟩ := cnt_last hpos
    obtain ⟨x3, s3, n3, w3, hs3, hx3⟩ := W.entry2 hP hr3 (by rw [hc]; simpa using hA)
    obtain ⟨⟨_, hsa⟩, -⟩ := id Da
    have hl := (W.lt_iff hs3.came hsa.came).1 hi3
    have hR : Rarely (wld runs u) (wp u) (ln u) x3.toEntry := (rarely (W.wp_lt u)).all _ (W.ent hs3.came)
    simp only [Entry.place, Prod.mk.injEq] at h
    unfold Entry.lt at hl
    rcases (hR.bar hx3).2 with ⟨h3, -⟩ | ⟨h3, -⟩
    · simp only [Entry.place, Prod.mk.injEq] at h3; omega
    · omega
  refine ((hout _ _ _ _ _ Da rfl hend).path hp).path (CausalPo.base ⟨W.po_ Db D' (.inl hib), not_allocator (Db.tc.trans rfl), .inr (.inr (.inr ?_))⟩)
  simp [Exec.allocator, D'.tc, hy, acc?, D'.ev]

/-- Events of a record's one stage at one place are one. -/
theorem one_ev {k1 : Nat} {y2 : Ev Loc} (hr : (runs t)[i]? = some rc) (h1 : H.ev a = .own t (t, i) k1 y) (h2 : H.ev b = .own t (t, i) k1 y2) (h : ∀ (st : List (Ev Loc)) (j1 j2 : Nat) , rc.own[k1]? = some st → st[j1]? = some y → st[j2]? = some y2 → j1 = j2) : a = b := by
  obtain ⟨name, hi, -, hn, -⟩ := id W.V.he
  obtain ⟨n1, j1, e1, e2, e3⟩ := Prog.own_name hn h1
  obtain ⟨n2, j2, e1', e2', e3'⟩ := Prog.own_name hn h2
  cases e1; cases e1'
  simp only [ownAt, hr, Option.bind_some] at e3 e3'
  obtain ⟨st, f1, f2⟩ := Option.bind_eq_some_iff.1 e3
  obtain ⟨st', f1', f2'⟩ := Option.bind_eq_some_iff.1 e3'
  rw [f1] at f1'; cases f1'
  obtain rfl := h _ _ _ f1 f2 f2'
  exact hi (e2.trans e2'.symm)
end Play
end Lachesis.FA4Causal
