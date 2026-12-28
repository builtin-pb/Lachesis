import Kernels.GemmListener.BuildSlot
import Kernels.GemmListener.Late

/-! # A slot's uses, one after another, whatever the threads were told

The two barriers of the slot make a `Slot`: so whatever is done for a later request comes after every reader's return (`Slot.late`).
-/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

/-- The readers of a cluster, by their block's rank and their number in it; a listener's place is its warp's first, whichever lane is elected. -/
abbrev Reader : Type := {p : Fin 4 × Fin 256 // (p.2.val / 32 = 1 → p.1.val = 0) ∧ (p.2.val / 32 = 3 → p.1.val % 2 = 1 ∧ p.2.val = 96)}
theorem reader_card : Fintype.card Reader = 802 := by
  rw [Fintype.card_subtype]; decide +kernel

/-- What the asking warp does before it asks for answer `v`. -/
def askW (v : Nat) : Entry := ⟨v + 1, 0, 740, m0 1 + v, .wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster, false⟩
def armE (l v : Nat) : Entry := ⟨v + 1, 0, 746, m0 1 + v, .arrive l (ansAt (v % 2)) 16 .release .cta, false⟩
/-- The first and the last thing that a reader does for answer `v`. -/
def gotE (k : KLaunch) (c w v : Nat) : Entry := readE k c w v 0 (.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta)
def retE (k : KLaunch) (c w v : Nat) : Entry := readE k c w v 4 (.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster)

/-- Thread `u` is reader `p` of the cluster whose first block is `L`. -/
def Is (L : Nat) (p : Reader) (u : Thread k) : Prop := u.1.val = bl k L p.1.1 ∧ u.2.val = if p.1.2.val = 96 then 96 + chosen k u.1 3 else p.1.2

section
variable (H) (T : Track k d runs st a N) (L s : Nat)
def AskP (l : Fin 32) (m : Nat) (e : E) : Prop := ∃ (u : Thread k) (i : Nat) (z : Val), u.1.val = L ∧ wp u = 1 ∧ ln u = l ∧ 2 * m + s < N u ∧ T.tag u i = some (askW (2 * m + s)) ∧ H.ev e = .own u (u, i) 1 (.acc ⟨mb L (backAt s), .read (.strong .relaxed .cluster) (.wait (.parity (odd m))) z⟩)
def GotP (p : Reader) (m : Nat) (e : E) : Prop := ∃ (u : Thread k) (i : Nat) (z : Val), Is L p u ∧ T.tag u i = some (gotE k u.1 (wp u) (2 * m + s)) ∧ H.ev e = .own u (u, i) 1 (.acc ⟨mb u.1 (ansAt s), .read (.strong .acquire .cta) (.wait (.parity (odd (m + 1)))) z⟩)
def RetP (p : Reader) (m : Nat) (e : E) : Prop := ∃ (u : Thread k) (i : Nat) (z : Val), Is L p u ∧ T.tag u i = some (retE k u.1 (wp u) (2 * m + s)) ∧ H.ev e = .own u (u, i) 0 (.acc ⟨mb L (backAt s), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 (0 : Nat)) (some .ret) z⟩)
def ArmP (z : E) (m : Nat) (e : E) : Prop := ∃ (u : Thread k) (i : Nat) (v : Val), u.1.val = L ∧ wp u = 1 ∧ ln u < 4 ∧ (∃ t j n, H.ev z = .own t (t, j) 0 (.acc ⟨mb (bl k L (ln u)) (ansAt s), .fresh n⟩)) ∧ T.tag u i = some (armE (ln u) (2 * m + s)) ∧
  H.ev e = .own u (u, i) 0 (.acc ⟨mb (bl k L (ln u)) (ansAt s), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 (16 : Nat)) (some .ret) v⟩)
end

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {t u : Thread k} {i i' j n c o L s m v : Nat} {x y : Entry} {r : Rec} {e e' f : E} {p : Reader} {z0 : Ev Loc}
include V

theorem Is.reads (hL : L < k.nctas) (h : Is L p u) : Ans.Reads k u.1 (wp u) (ln u) (el u) := by
  have h1 := chosen_lt (k := k) u.1 3
  have h2 := h.2
  have e : wp u = p.1.2.val / 32 := by change u.2.val / 32 = _; split at h2 <;> omega
  have hr : rk k u.1 = p.1.1 := by rw [h.1, V.set.rk_bl hL p.1.1.isLt]
  rw [Ans.Reads, e, hr]
  refine ⟨p.2.1, fun h3 => ⟨(p.2.2 h3).1, ?_⟩⟩
  rw [ite_eq_left (p.2.2 h3).2] at h2
  rw [el, e, h3]; change u.2.val % 32 = _; omega
omit V in
theorem Is.eq (h : Is L p t) (h' : Is L p u) : t = u := by
  have e : t.1 = u.1 := Fin.ext (h.1.trans h'.1.symm)
  exact Prod.ext e (Fin.ext (by rw [h.2, h'.2, e]))
/-- Every thread that reads answers is a reader of its cluster. -/
theorem is_of (hr : Ans.Reads k u.1 (wp u) (ln u) (el u)) (hL : World.clu u = L) : ∃ p, Is L p u := by
  have h1 := V.set.rk_lt u.1
  have h2 : u.1.val = bl k L (rk k u.1) := by rw [← hL]; unfold World.clu; rw [V.set.bl_bl u.1.isLt (by decide) h1, V.set.bl_rk u.1.isLt]
  have h3 := V.set.tid u
  have e : u.2.val = 32 * wp u + ln u := (Nat.div_add_mod _ _).symm
  by_cases hw : wp u = 3
  · obtain ⟨h4, h5⟩ := hr.2 hw
    exact ⟨⟨(⟨rk k u.1, h1⟩, ⟨96, by decide⟩), fun h : 96 / 32 = 1 => absurd h (by decide), fun _ => ⟨h4, rfl⟩⟩, h2, by rw [e, h5, el, hw]; rfl⟩
  · have hl := ln_lt u
    exact ⟨⟨(⟨rk k u.1, h1⟩, ⟨u.2, h3⟩), hr.1, fun h => (hw h).elim⟩, h2, by rw [ite_eq_right (by dsimp only; omega)]⟩

/-- What a thread does for an answer of its own is on its list. -/
theorem reads_on (h : Ans.Reads k u.1 (wp u) (ln u) (el u)) (hv : v < N u) : gotE k u.1 (wp u) v ∈ plan a N u ∧ readE k u.1 (wp u) v 1 (.answer (v % 2) v) ∈ plan a N u ∧ readE k u.1 (wp u) v 2 (.fence (.proxy (.sp .shared))) ∈ plan a N u ∧
    readE k u.1 (wp u) v 3 (.fence (.restricted (.sharedCta true))) ∈ plan a N u ∧ retE k u.1 (wp u) v ∈ plan a N u := by
  have := reads_mem (l := ln u) (W := el u) (a := a u) h hv
  simp only [reading, List.forall_mem_cons] at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
theorem asks_on (hw : wp u = 1) (hr : rk k u.1 = 0) (hv : v < N u) : askW v ∈ plan a N u ∧ (⟨v + 1, 0, 741, m0 1 + v, .fence (.restricted (.sharedCluster true)), false⟩ : Entry) ∈ plan a N u ∧ (⟨v + 1, 0, 754, m0 1 + v + 1, .fence (.thread .release .cta), true⟩ : Entry) ∈ plan a N u ∧ askE v ∈ plan a N u := by
  have := asks_mem (l := ln u) (W := el u) (a := a u) hr hv
  simp only [List.forall_mem_cons] at this
  unfold plan; unfold el at this ⊢; rw [hw] at this ⊢
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
/-- An entry for request `v` tells that the thread makes the square. -/
theorem lt_of_got (h : gotE k u.1 (wp u) v ∈ plan a N u) : v < N u := by
  have := (stands h).2; simp only [gotE, readE] at this
  rcases this.2.2 (by unfold ansAt; omega) (by unfold ansAt; omega) with ⟨-, v', hv', h⟩ | ⟨-, -, h⟩
  · have := congrArg Entry.v h; simp only [readE] at this; omega
  · unfold ansAt at h; omega
theorem lt_of_ret (h : retE k u.1 (wp u) v ∈ plan a N u) : Ans.Reads k u.1 (wp u) (ln u) (el u) ∧ v < N u := by
  have := only h; unfold Only at this; simp only [retE, readE] at this
  obtain ⟨h1, v', hv', h⟩ := this trivial (by unfold backAt; omega) (by unfold backAt; omega)
  have := congrArg Entry.v h; simp only at this; exact ⟨h1, by omega⟩

/-- The wait of an entry that a thread has gone past. -/
theorem wait_ev {b : Bool} {rd : Rd} {sc : Scope} (ht : T.tag u i = some x) (hx : x.act = .wait o b rd sc) (hf : Nears runs H u i') (hi : i < i') : ∃ z e, H.ev e = .own u (u, i) 1 (.acc ⟨mb u.1 o, .read (.strong rd sc) (.wait (.parity b)) z⟩) := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  obtain ⟨z0, z, rfl⟩ := Track.wait_rec ht hr hx
  obtain ⟨e, he⟩ := V.there hf hi hr (j := 1) (n := 0) rfl
  exact ⟨z, e, he⟩
theorem fence_ev {g : Fence} (ht : T.tag u i = some x) (hx : x.act = .fence g) (hf : Nears runs H u i') (hi : i < i') : ∃ e, H.ev e = .own u (u, i) 0 (.fence g) := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  obtain rfl := Track.fence_rec ht hr hx
  exact V.there hf hi hr (j := 0) (n := 0) rfl
omit V in
theorem slot_eq (hs : s < 2) : (2 * m + s) % 2 = s ∧ (2 * m + s) / 2 = m := by omega
omit V in
theorem got_act (hs : s < 2) : (gotE k c o (2 * m + s)).act = .wait (ansAt s) (odd (m + 1)) .acquire .cta := by simp only [gotE, readE, slot_eq hs]
omit V in
theorem ask_act (hs : s < 2) : (askW (2 * m + s)).act = .wait (backAt s) (odd m) .relaxed .cluster := by simp only [askW, slot_eq hs]
omit V in
theorem ret_act (hs : s < 2) : (retE k c o (2 * m + s)).act = .arrive 0 (backAt s) 0 .relaxed .cluster := by simp only [retE, readE, slot_eq hs]
omit V in
theorem arm_act {l : Nat} (hs : s < 2) : (armE l (2 * m + s)).act = .arrive l (ansAt s) 16 .release .cta := by simp only [armE, slot_eq hs]
/-- Two events of a stage of a wait, or of an arrival, are the same. -/
theorem wait_one {b : Bool} {rd : Rd} {sc : Scope} {z z' : Ev Loc} (ht : T.tag u i = some x) (hx : x.act = .wait o b rd sc) (h : H.ev e = .own u (u, i) 1 z) (h' : H.ev e' = .own u (u, i) 1 z') : e = e' := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  obtain ⟨z0, z, rfl⟩ := Track.wait_rec ht hr hx
  exact V.only hr rfl h h'
theorem arrive_one {r' tx : Nat} {wr : Wr} {sc : Scope} {z z' : Ev Loc} (ht : T.tag u i = some x) (hx : x.act = .arrive r' o tx wr sc) (h : H.ev e = .own u (u, i) 0 z) (h' : H.ev e' = .own u (u, i) 0 z') : e = e' := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  obtain ⟨z, rfl⟩ := Track.arrive_rec ht hr hx
  exact V.only hr rfl h h'

omit V in
/-- A returned wait comes before all that follows, if it acquires, and before what follows that is seen by others. -/
theorem before_wait {j' : Nat} {b : Access Loc Empty .thread} {z : Ev Loc} (V : View k d runs st H) (h : H.ev e = .own u (u, i) j (.acc b)) (hb : b.op.blocks = true) (h' : H.ev e' = .own u (u, i') j' z) (hi : i < i' ∨ i = i' ∧ j < j')
    (ha : b.op.acq = true ∨ H.Effect e' ∧ (¬H.WriteOnly e' ∨ H.strong e' = true)) : H.Before e e' :=
  .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, acc?, h, hb]), V.po h h' hi, ha.imp (fun h1 => by simp [Exec.acq, acc?, h, h1]) (And.imp_right (·.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)))⟩))

/-! ## The slot -/

/-- The word at `o` in block `c` was set up by `z`, for `cnt` arrivals. -/
def Zeroed (T : Track k d runs st a N) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c o cnt : Nat) (z : E) : Prop := ∃ (u : Thread k) (i : Nat) (x : Entry) (n : MbCount), u.1.val = c ∧ T.tag u i = some x ∧ x.act = .init o cnt ∧ n.1 = cnt ∧ H.ev z = .own u (u, i) 0 (.acc ⟨mb c o, .fresh n⟩)

include hh
theorem Zeroed.loose {z : E} {cnt : Nat} (ho : 208 ≤ o ∧ o < 240 ∧ o % 8 = 0) (h : Zeroed T H c o cnt z) : Ring.Loose H z cnt := by
  obtain ⟨u, i, x, n, rfl, h1, h2, h3, h4⟩ := h
  exact loose_at V hh ho h3 h1 h2 h4
omit V hh in
theorem Zeroed.fp {z : E} {cnt : Nat} (h : Zeroed T H c o cnt z) : H.fp z = mb c o := by
  obtain ⟨u, i, x, n, rfl, h1, h2, h3, h4⟩ := h; simp [Exec.fp, h4, Ev.fp]

/-- Once a thread has left the opening, all barriers of its cluster's slots are set up. -/
theorem zeroed (hf : H.ev f = .own t (t, i) j z0) (hy : T.tag t i = some y) (hv : 0 < y.v) (hz : tcEv z0 = false) {r cnt : Nat} (hr : r < 4) (hs : s < 2) (ho : o = ansAt s ∧ cnt = 1 ∨ o = backAt s ∧ cnt = 802) : ∃ z, Zeroed T H (bl k t.1 r) o cnt z := by
  obtain ⟨u, h1, h2, h3⟩ := V.thread (bl k t.1 r) 4 (chosen k (bl k t.1 r) 4) (V.set.bl_lt t.1.isLt hr) (by decide) (chosen_lt _ _)
  obtain ⟨x, hx, hxa⟩ : ∃ x ∈ slotInits (wp u), x.act = .init o cnt := by
    simp only [slotInits, List.mem_cons, List.not_mem_nil, or_false]
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr (.inl rfl), rfl⟩
    · exact ⟨_, .inr (.inr (.inl rfl)), rfl⟩
    · exact ⟨_, .inr (.inr (.inr rfl)), rfl⟩
  have hm : x ∈ plan a N u := by
    rw [h2] at hx
    unfold plan acts opening
    rw [h2]
    simp only [slotInits, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [setUp, inits4, ansAt, backAt]
  obtain ⟨i0, e, n, h4, h5, h6, -⟩ := opened V hh T hf hy hv hz (u := u) (by unfold World.clu; rw [h1, V.set.bl_bl t.1.isLt hr (by decide)]) hm hxa fun _ => by rw [h3, el, h2, h1]
  exact ⟨e, u, i0, x, n, h1, h4, hxa, h5, by rw [h6, h1]⟩
omit hh in
theorem finite : Set.Finite {e | ¬H.IsInit e} := V.he.finite_noninitial

omit hh in
/-- A wait of this kind reads its word, and returns with an answer. -/
theorem waits_at {rd : Rd} {sc : Scope} {b : Bool} {v : Val} {q z : E} (h : H.ev q = .own u (u, i) 1 (.acc ⟨mb c o, .read (.strong rd sc) (.wait (.parity b)) v⟩)) (hz : H.fp z = mb c o) : Ring.Plan.Reading H z q ∧ H.obj q ∧ ¬H.Writes q ∧ Ring.Waits H q (.parity b) :=
  ⟨⟨by simp [Exec.Reads, acc?, h, Op.mapR, Op.reads], not_init_own h, .inl (by simp [Exec.obj, acc?, h, Op.mapR, Op.obj]; rfl), fun l => by rw [Exec.In, Exec.In, hz]; simp [Exec.fp, h, Ev.fp]⟩, by simp [Exec.obj, acc?, h, Op.mapR, Op.obj]; rfl, by simp [Exec.Writes, acc?, h, Op.mapR, Op.writes], ⟨_, _, _, _, _, _, _, h⟩⟩

omit hh in
theorem got_prev {m' : Nat} {q : E} (hL : L < k.nctas) (hs : s < 2) (h : GotP H T L s p m q) (hm : m' < m) : ∃ q', GotP H T L s p m' q' ∧ H.po q' q ∧ H.Before q' q := by
  obtain ⟨u, i, z, hu, ht, he⟩ := h
  have hv := lt_of_got V (Track.mem ht)
  obtain ⟨i', hi, ht'⟩ := Track.Came.all V (.inl ht) (reads_on V (hu.reads V hL) (show 2 * m' + s < N u by omega)).1 (.inl (by simp only [gotE, readE]; omega)) rfl
  obtain ⟨z', q', hq⟩ := wait_ev V ht' (got_act hs) (.of he) hi
  exact ⟨q', ⟨u, i', z', hu, ht', hq⟩, V.po hq he (.inl hi), before_wait V hq rfl he (.inl hi) (.inl rfl)⟩
omit hh in
theorem ask_prev {m' : Nat} {q : E} {l : Fin 32} (hL : rk k L = 0) (hs : s < 2) (h : AskP H T L s l m q) (hm : m' < m) : ∃ q', AskP H T L s l m' q' ∧ H.po q' q := by
  obtain ⟨u, i, z, hu, hw, hl, hv, ht, he⟩ := h
  obtain ⟨i', hi, ht'⟩ := Track.Came.all V (.inl ht) (asks_on V hw (hu ▸ hL) (show 2 * m' + s < N u by omega)).1 (.inl (by simp only [askW]; omega)) rfl
  obtain ⟨z', q', hq⟩ := wait_ev V ht' (ask_act hs) (.of he) hi
  exact ⟨q', ⟨u, i', z', hu, hw, hl, by omega, ht', hu ▸ hq⟩, V.po hq he (.inl hi)⟩
omit hh in
theorem ret_got {q : E} (hL : L < k.nctas) (hs : s < 2) (h : RetP H T L s p m q) : ∃ q', GotP H T L s p m q' ∧ H.Before q' q := by
  obtain ⟨u, i, z, hu, ht, he⟩ := h
  obtain ⟨hr, hv⟩ := lt_of_ret V (Track.mem ht)
  obtain ⟨i', hi, ht'⟩ := Track.Came.all V (.inl ht) (reads_on V hr hv).1 (.inr ⟨rfl, .inr ⟨rfl, line5_lt (by decide)⟩⟩) rfl
  obtain ⟨z', q', hq⟩ := wait_ev V ht' (got_act hs) (.of he) hi
  exact ⟨q', ⟨u, i', z', hu, ht', hq⟩, before_wait V hq rfl he (.inl hi) (.inl rfl)⟩
omit hh in
theorem arm_ask {q z : E} (hL : rk k L = 0) (hs : s < 2) (h : ArmP H T L s z m q) : ∃ l q', AskP H T L s l m q' ∧ H.Before q' q := by
  obtain ⟨u, i, z, hu, hw, -, -, ht, he⟩ := h
  have hv : 2 * m + s < N u := by
    have := (stands (Track.mem ht)).2; simp only [armE] at this
    obtain ⟨-, -, -, v, hv, h⟩ := this.2.2.2 (by unfold ansAt; omega) (by unfold ansAt; omega)
    have := congrArg Entry.v h; simp only at this; omega
  obtain ⟨i', hi, ht'⟩ := Track.Came.all V (.inl ht) (asks_on V hw (hu ▸ hL) hv).1 (.inr ⟨rfl, .inr ⟨rfl, show 740 < 746 by decide⟩⟩) rfl
  obtain ⟨z', q', hq⟩ := wait_ev V ht' (ask_act hs) (.of he) hi
  have hww : H.Writes q := by simp [Exec.Writes, acc?, he, Op.mapR, Op.writes]
  exact ⟨⟨ln u, Nat.mod_lt _ (by decide)⟩, q', ⟨u, i', z', hu, hw, rfl, hv, ht', hu ▸ hq⟩, before_wait V hq rfl he (.inl hi) (.inr ⟨.inl hww, .inr (by simp [Exec.strong, scope?, acc?, he, Op.mapR, Op.scope?])⟩)⟩
omit hh in
/-- The asking lanes read each answer themselves before they ask again. -/
theorem ask_got {m' : Nat} {q : E} {l : Fin 32} (hL : rk k L = 0) (hL0 : bl k L 0 = L) (hs : s < 2) (h : AskP H T L s l m q) (hm : m' < m) : ∃ p q', GotP H T L s p m' q' ∧ H.Before q' q := by
  obtain ⟨u, i, z, hu, hw, hl, hv, ht, he⟩ := h
  have hr : Ans.Reads k u.1 (wp u) (ln u) (el u) := by rw [hw, hu]; exact ⟨fun _ => hL, nofun⟩
  obtain ⟨p, hp⟩ := is_of V hr (L := L) (by unfold World.clu; rw [hu, hL0])
  obtain ⟨i', hi, ht'⟩ := Track.Came.all V (.inl ht) (reads_on V hr (show 2 * m' + s < N u by omega)).1 (.inl (by simp only [askW, gotE, readE]; omega)) rfl
  obtain ⟨z', q', hq⟩ := wait_ev V ht' (got_act hs) (.of he) hi
  exact ⟨p, q', ⟨u, i', z', hp, ht', hq⟩, before_wait V hq rfl he (.inl hi) (.inl rfl)⟩

/-- A request's signal in the cluster's block `r`. -/
def SigP (H : Exec (ids (Thread k) Nat Nat Loc) E) (T : Track k d runs st a N) (L s r m : Nat) (e : E) : Prop := ∃ (u : Thread k) (i n : Nat) (i0 : E) (v : Val), u.1.val = L ∧ wp u = 1 ∧ T.tag u i = some (askE (2 * m + s)) ∧ H.ev i0 = .own u (u, i) 0 (.issue (.tryCancel n)) ∧
  H.ev e = .unit i0 (.signal (mb (bl k L r) (ansAt s)) (.mb 0 (-16)) v)

/-- Who updates the barrier at which the readers give back their use. -/
theorem back_upd {z b : E} {cnt : Nat} (hL0 : bl k L 0 = L) (hs : s < 2) (hz : Zeroed T H L (backAt s) cnt z) (h : Ring.MbUpdate H z b) : H.upd? b = some (.mb 1 0) ∧ ∃ p m, RetP H T L s p m b := by
  obtain ⟨hi, hr, hf, -, n0, x0, hu, -⟩ := h
  have hl : sm L (backAt s) ∈ mb L (backAt s) := mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
  have hb : 208 ≤ backAt s ∧ backAt s < 240 ∧ backAt s % 8 = 0 := by unfold backAt; omega
  cases upon_at V hh T hb hi (.inl hr) ((hf _).2 (by rw [Exec.In, hz.fp]; exact hl)) hl with
  | init _ _ _ _ _ he => simp [upd?, acc?, he, Op.mapR] at hu
  | wait _ _ _ he ho => obtain ⟨v, rfl | rfl⟩ := ho <;> simp [upd?, acc?, he, Op.mapR] at hu
  | signal _ _ ht hx hs' =>
    have h2 := only (Track.mem ht); unfold Only at h2; rw [hx] at h2
    obtain ⟨-, -, v', -, rfl⟩ := h2
    obtain rfl := Act.ask.inj hx
    unfold ansAt backAt at hs'; omega
  | @arrive u i x r tx wr sc v hc ht hx he =>
    have h1 := (stands (Track.mem ht)).2; rw [hx] at h1; simp only at h1
    obtain rfl := h1.2.2.1 (by unfold backAt; omega) (by unfold backAt; omega)
    have h2 := only (Track.mem ht); unfold Only at h2; rw [hx] at h2
    obtain ⟨hr, v', -, rfl⟩ := h2 rfl (by unfold backAt; omega) (by unfold backAt; omega)
    obtain ⟨-, h3, rfl, rfl, rfl⟩ := Act.arrive.inj hx
    have h4 : v' = 2 * (v' / 2) + s := by unfold backAt at h3; omega
    obtain ⟨p, hp⟩ := is_of V hr (L := L) hc
    exact ⟨by simp [upd?, acc?, he, Op.mapR], p, v' / 2, u, i, v, hp, by rw [ht, retE, ← h4], he⟩
/-- And the one at which they wait. -/
theorem ans_upd {z b : E} {r cnt : Nat} (hr4 : r < 4) (hL : L < k.nctas) (hL0 : bl k L 0 = L) (hs : s < 2) (hz : Zeroed T H (bl k L r) (ansAt s) cnt z) (h : Ring.MbUpdate H z b) :
    H.upd? b = some (.mb 1 16) ∧ (∃ m, ArmP H T L s z m b) ∨ H.upd? b = some (.mb 0 (-16)) ∧ ∃ m, SigP H T L s r m b := by
  obtain ⟨hi, hr, hf, -, n0, x0, hu, -⟩ := h
  have hl : sm (bl k L r) (ansAt s) ∈ mb (bl k L r) (ansAt s) := mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
  have hb : 208 ≤ ansAt s ∧ ansAt s < 240 ∧ ansAt s % 8 = 0 := by unfold ansAt; omega
  -- who is of the cluster's first block
  have first {u : Thread k} {r' : Nat} (hr' : r' < 4) (h0 : rk k u.1 = 0) (h : bl k u.1 r' = bl k L r) : u.1.val = L ∧ r' = r := by
    have e1 : u.1.val = bl k u.1 0 := by conv_lhs => rw [← V.set.bl_rk u.1.isLt, h0]
    refine ⟨?_, by rw [← V.set.rk_bl u.1.isLt hr', h, V.set.rk_bl hL hr4]⟩
    rw [e1, ← V.set.bl_bl u.1.isLt hr' (by decide), h, V.set.bl_bl hL hr4 (by decide), hL0]
  cases upon_at V hh T hb hi (.inl hr) ((hf _).2 (by rw [Exec.In, hz.fp]; exact hl)) hl with
  | init _ _ _ _ _ he => simp [upd?, acc?, he, Op.mapR] at hu
  | wait _ _ _ he ho => obtain ⟨v, rfl | rfl⟩ := ho <;> simp [upd?, acc?, he, Op.mapR] at hu
  | @signal u i x r' s' i0 o' v hc hr' ht hx hs' hi0 he =>
    right
    have h2 := only (Track.mem ht); unfold Only at h2; rw [hx] at h2
    obtain ⟨hw, h0, v', -, rfl⟩ := h2
    obtain rfl := Act.ask.inj hx
    have h4 : v' = 2 * (v' / 2) + s := by unfold ansAt at hs'; omega
    obtain ⟨h5, rfl⟩ := first hr' h0 hc
    obtain ⟨r1, hr1⟩ := Track.tag_rec ht
    obtain ⟨n, w, rfl⟩ := Track.ask_rec ht hr1 rfl
    obtain ⟨_, j, r2, h6, h7, h8⟩ := V.he.own_at hi0
    cases h6; rw [hr1] at h7; cases h7
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at h8
    obtain ⟨_, -, h8⟩ := h8; cases h8
    exact ⟨by simp [upd?, acc?, he, Access.signal], v' / 2, u, i, n, i0, v, h5, hw, by rw [ht, ← h4], hi0, he⟩
  | @arrive u i x r' tx wr sc v hc ht hx he =>
    left
    have h1 := (stands (Track.mem ht)).2; rw [hx] at h1; simp only at h1
    obtain ⟨hw, h0, hl4, v', hv, rfl⟩ := h1.2.2.2 (by unfold ansAt; omega) (by unfold ansAt; omega)
    obtain ⟨rfl, h3, rfl, rfl, rfl⟩ := Act.arrive.inj hx
    have h4 : v' = 2 * (v' / 2) + s := by unfold ansAt at h3; omega
    obtain ⟨h5, h6⟩ := first hl4 h0 hc
    refine ⟨by simp [upd?, acc?, he, Op.mapR], v' / 2, u, i, v, h5, hw, hl4, ?_, by rw [ht, armE, ← h4, hw], by rw [he, h6]⟩
    obtain ⟨t, j, _, n, h7, -, -, -, h8⟩ := hz
    exact ⟨t, j, n, by rw [h6]; exact h8⟩

/-- **Two words of a slot, and who comes to them**: at `zb` its readers give back their use, at `zr p` reader `p` waits. -/
noncomputable def slot (T : Track k d runs st a N) (hL : L < k.nctas) (hL0 : bl k L 0 = L) (hs : s < 2) {zb : E} (hb : Zeroed T H L (backAt s) 802 zb) {zr : Reader → E} (hr : ∀ p : Reader, Zeroed T H (bl k L p.1.1) (ansAt s) 1 (zr p)) : Slot H Reader (Fin 32) :=
  have hrk : rk k L = 0 := by have := V.set.rk_bl hL (r := 0) (by decide); rwa [hL0] at this
  { zb, zr, ask := AskP H T L s, arm := ArmP H T L s, got := GotP H T L s, ret := RetP H T L s
    back := by rw [reader_card]; exact hb.loose V hh (by unfold backAt; omega)
    ans := fun p => (hr p).loose V hh (by unfold ansAt; omega)
    ret_all := fun h _ => by
      obtain ⟨h1, h2⟩ := back_upd V hh hL0 hs hb h
      exact ⟨by simp [Ring.arrivals, h1], h2⟩
    ret_one := fun ⟨u, i, z, hu, ht, he⟩ ⟨u', i', z', hu', ht', he'⟩ => by
      obtain rfl := hu.eq hu'
      obtain rfl := Track.tag_eq V ht ht'
      exact arrive_one V ht (ret_act hs) he he'
    arm_all := fun {p b} h hn => by
      rcases ans_upd V hh p.1.1.isLt hL hL0 hs (hr p) h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact ⟨by simp [Ring.arrivals, h1], h2⟩
      · simp [Ring.arrivals, h1] at hn
    arm_one := fun ⟨u, i, z, hu, hw, hl, ⟨_, _, _, hz⟩, ht, he⟩ ⟨u', i', z', hu', hw', hl', ⟨_, _, _, hz'⟩, ht', he'⟩ => by
      have h1 : bl k L (ln u) = bl k L (ln u') := by
        have := hz.symm.trans hz'
        simp only [Event.own.injEq, Ev.acc.injEq, Access.mk.injEq] at this
        have h9 : sm (bl k L (ln u)) (ansAt s) ∈ mb (bl k L (ln u')) (ansAt s) := this.2.2.2.1 ▸ mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
        obtain ⟨_, h9, -⟩ := mem_by.1 h9
        exact (sm_inj h9).1
      obtain rfl : u = u' := thread_ext (hu.trans hu'.symm) (hw.trans hw'.symm) (by rw [← V.set.rk_bl hL hl, h1, V.set.rk_bl hL hl'])
      obtain rfl := Track.tag_eq V ht ht'
      exact arrive_one V ht (arm_act hs) he he'
    ask_wait := fun h => by
      obtain ⟨u, i, z, hu, hw, hl, hv, ht, he⟩ := id h
      obtain ⟨h1, h2, h3, h4⟩ := waits_at V he hb.fp
      exact ⟨h1, h2, h3, h4, fun hm => (ask_prev V hrk hs h (Nat.sub_lt hm Nat.one_pos))⟩
    got_wait := fun {p _ _} h => by
      obtain ⟨u, i, z, hu, ht, he⟩ := id h
      obtain ⟨h1, h2, h3, h4⟩ := waits_at V he (by rw [(hr p).fp, hu.1])
      exact ⟨h1, h2, h3, h4, fun hm => by obtain ⟨q, h5, h6, -⟩ := got_prev V hL hs h (Nat.sub_lt hm Nat.one_pos); exact ⟨q, h5, h6⟩⟩
    ret_after := ret_got V hL hs
    arm_after := arm_ask V hrk hs
    got_after := fun h hm => by obtain ⟨q, h1, -, h2⟩ := got_prev V hL hs h hm; exact ⟨q, h1, h2⟩
    ask_after := ask_got V hrk hL0 hs }
end
end Lachesis.GemmListener
