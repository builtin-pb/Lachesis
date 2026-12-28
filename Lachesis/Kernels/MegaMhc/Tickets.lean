import Kernels.MegaMhc.Drained
import Kernels.MegaMhc.Shared
import Kernels.MegaMhc.Records

/-! # The tickets of a block

A warp that takes Norm's work draws a ticket: its lane 0 adds one to a word of the block's shared array, that warp 0 has zeroed before the first barrier, and a shuffle tells the warp what the addition read. So the draws of a block read 0, 1, 2, … each once (`Ways.ticket_all`), what a warp is told is what its draw read (`Ways.ticket`), no two warps hear one ticket (`Ways.ticket_one`), and no ticket is large (`Ways.ticket_small`), since each warp stops at its first ticket past the tasks. -/

namespace Lachesis.MegaMhc
open Front Flow Exec Who

/-- The legs that begin with a ticket, and those of lane 0, which draws it. -/
def Tag.ticket : Tag → Bool | .tick .. | .tickEnd _ => true | _ => false
def Tag.draws : Tag → Bool | .tick _ c => Nat.blt c 2 | .tickEnd b => b | _ => false

set_option maxRecDepth 100000 in
theorem draw_items : (Tag.all.all fun t => decide (t.log.items.filterMap (fun it => match it.place with | some (.sm _ _ o _) => bif Nat.beq o 226588 then some (it.o, it.pc, it.args) else none | _ => none) =
    bif t.draws then [(3, 3910, [.lit 227612, .lit 1])] else bif decide (t = .first 0 true) then [(30, 63, [.lit 227612, .lit 0])] else [])) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem shuffle_items : (Tag.all.all fun t => decide (t.log.items.filterMap (fun it => bif Nat.beq it.pc 3911 then some (it.o, it.on, it.args) else none) =
    bif t.ticket then [(bif t.draws then 4 else 3, none, [bif t.draws then .var 1024 else .lit 0, .lit 0, .lit 31, .lit 4294967295])] else [])) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem shuffle_owes : (Tag.all.all fun t => !t.ticket || (t.log.owes.any fun w => decide (w = (bif t.draws then 4 else 3, .same (.var (1000 + 8 * bif t.draws then 4 else 3)) (.var 15)))) &&
    t.log.items.all fun it => !it.asked.isSome || Nat.blt 4 it.o) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem items_in : (Tag.all.all fun t => t.log.items.all fun it => Nat.blt it.o t.log.len) = true := by decide +kernel
theorem Tag.item_in {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) : it.o < t.log.len := by simpa using List.all_eq_true.1 (List.all_eq_true.1 items_in t (mem_all t h)) it hi
theorem line_3910 : lines 3910 = (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .shared) 4 (.alu (.add 32)) 3519 (.shared 227612) [.imm 1]) := by decide +kernel
theorem line_3911 : lines 3911 = (none, .shfl .idx 3520 3521 (.reg 3519) (.imm 0) (.imm 31) (.imm 4294967295)) := by decide +kernel
theorem line_63 : lines 63 = (none, .st .weak (.sp .shared) 4 (.shared 227612) [.imm 0]) := by decide +kernel

theorem Tag.draws_ticket {t : Tag} (h : t.draws = true) : t.ticket = true := by cases t <;> first | rfl | cases h

theorem ticket_at {u : Who} {j : Nat} {x : Tag × Spot} (h : u.At j x) (ht : x.1.ticket = true) :
    u.ticks ∧ ∃ n, j = u.tickAt n ∧ x.2.tk = u.tk n ∧ u.fine n = true ∧ x.1.draws = decide (u.l = 0) := by
  obtain ⟨t, a⟩ := x
  cases t <;> first | cases ht | skip
  · obtain ⟨h1, n, h2, h3, h4, h5, h6⟩ := h
    dsimp only at h6 ⊢
    subst h6
    refine ⟨h1, n, h2, rfl, (Bool.and_eq_true_iff.1 h3).1, ?_⟩
    rw [Tag.draws, h5]
    unfold Who.pair
    by_cases hl : u.l = 0
    · simp only [hl, ite_true]; split <;> rfl
    · simp only [hl, ite_false]; (repeat' split) <;> rfl
  · obtain ⟨h1, h2, n, h3, h4, h5, h6⟩ := h
    dsimp only at h6 ⊢
    subst h6
    exact ⟨h1, n, h3, rfl, h4, h2⟩

section
variable {S : Launches} {X : Run S}

/-- The one event of a step that has one. -/
theorem Run.From.own {e : X.E} {u : Threads S} {i : Nat} (h : X.From e u i) {z : Ev Loc} (hr : (X.all u)[i]? = some ⟨[[z]], []⟩) : X.H.ev e = .own u (u, i) 0 z := by
  rcases h with ⟨k, z', h⟩ | ⟨i0, b, z', h, h0⟩
  · obtain ⟨r', n, hr', hz⟩ := Run.own_pos h
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    rcases k with _ | k <;> [skip; simp at hz]
    rcases n with _ | n <;> [skip; simp at hz]
    cases hz; exact h
  · obtain ⟨u', i', n, j', r', b0, z', name, h1, h2, h3, -⟩ := Run.unit_pos h
    rw [h0] at h3
    injection h3 with h3 h6 _ _
    subst h3; cases h6
    obtain rfl := Option.some.inj (hr.symm.trans h1)
    simp at h2

variable (W : Ways X)
theorem smw_byte (κ : Fin S.launches.length) (c o n : Nat) : (smw ⟨S, κ⟩ c o n).map (sid S).byte = smw ⟨S, κ⟩ c o n := by
  rw [List.map_map]; exact List.map_congr_left fun q _ => byte_sm (k := ⟨S, κ⟩) _ _

theorem smw_same {κ κ' : Fin S.launches.length} {c c' o n : Nat} (h : κ = κ') (hc : c = c') : smw ⟨S, κ⟩ c o n = smw ⟨S, κ'⟩ c' o n := by subst h hc; rfl

/-- **The `n`-th draw of a warp**, by its lane 0. -/
def Ways.Draw (u : Threads S) (n : Nat) (e : X.E) : Prop :=
  ∃ j x v, j + (W.who u).skip = (W.who u).tickAt n ∧ W.tag u j = some x ∧ x.1.draws = true ∧
    X.H.ev e = .own u (u, W.base u j + 3) 0 (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226588 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩)
/-- The store that zeroes the word. -/
def Ways.Zeroes (u : Threads S) (e : X.E) : Prop :=
  (W.who u).w = 0 ∧ (W.who u).el = true ∧ X.H.ev e = .own u (u, W.base u (1 - (W.who u).skip) + 30) 0 (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226588 4, .write .weak 0⟩)

theorem Tag.word_item {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {wr : Bool} {n : Nat} {r : Rel} (hp : it.place = some (.sm wr n 226588 r)) :
    t.draws = true ∧ it.o = 3 ∧ it.pc = 3910 ∧ it.args = [.lit 227612, .lit 1] ∨ t = .first 0 true ∧ it.o = 30 ∧ it.pc = 63 ∧ it.args = [.lit 227612, .lit 0] := by
  have h1 := of_decide_eq_true (List.all_eq_true.1 draw_items t (Tag.mem_all t h))
  have h2 : (it.o, it.pc, it.args) ∈ t.log.items.filterMap (fun it => match it.place with | some (.sm _ _ o _) => bif Nat.beq o 226588 then some (it.o, it.pc, it.args) else none | _ => none) := List.mem_filterMap.2 ⟨it, hi, by rw [hp]; rfl⟩
  rw [h1] at h2
  cases hd : t.draws <;> rw [hd] at h2
  · right
    by_cases hf : t = .first 0 true
    · rw [decide_eq_true hf] at h2; simpa [hf] using h2
    · rw [decide_eq_false hf] at h2; cases h2
  · left; simpa using h2
theorem Tag.item_word {t : Tag} (h : t.ok = true) (hd : t.draws = true ∨ t = .first 0 true) : ∃ it ∈ t.log.items, it.on = none ∧ (t.draws = true ∧ it.o = 3 ∧ it.pc = 3910 ∧ it.args = [.lit 227612, .lit 1] ∨ t = .first 0 true ∧ it.o = 30 ∧ it.pc = 63 ∧ it.args = [.lit 227612, .lit 0]) := by
  have h1 := of_decide_eq_true (List.all_eq_true.1 draw_items t (Tag.mem_all t h))
  obtain ⟨y, hy⟩ : ∃ y, y ∈ t.log.items.filterMap (fun it => match it.place with | some (.sm _ _ o _) => bif Nat.beq o 226588 then some (it.o, it.pc, it.args) else none | _ => none) := by
    rw [h1]
    rcases hd with hd | rfl
    · rw [hd]; exact ⟨_, List.mem_singleton.2 rfl⟩
    · exact ⟨_, List.mem_singleton.2 rfl⟩
  obtain ⟨it, hit, h2⟩ := List.mem_filterMap.1 hy
  split at h2
  · next wr n o r hp =>
    cases ho : Nat.beq o 226588 <;> rw [ho] at h2
    · cases h2
    obtain rfl := Nat.eq_of_beq_eq_true ho
    exact ⟨it, hit, by unfold Item.place at hp; cases hon : it.on with | none => rfl | some => simp [hon] at hp, Tag.word_item h hit hp⟩
  · cases h2

theorem Ways.draw_rec {u : Threads S} {j : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (hd : x.1.draws = true) (hi : W.base u j + 3 < (X.all u).length) (hh : X.Here u (W.base u j + 3)) :
    ∃ v p, (X.all u)[W.base u j + 3]? = some ⟨[[.acc ⟨smw ⟨S, u.1⟩ u.2.1 226588 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩]], []⟩ ∧ (W.st u (W.base u j + 4)).regs 3519 = some (v.loaded 4 p) := by
  obtain ⟨it, hit, hon, ⟨-, ho, hp, ha⟩ | ⟨h, -⟩⟩ := Tag.item_word (W.tag_ok u hx) (.inl hd)
  · rw [← ho] at hi hh ⊢
    have I := (W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le hh)).item it hit le_rfl hi
    have A := I.at_ (W.coded u) (W.next u hi) hon
    rw [hp, line_3910, ha] at A
    obtain ⟨v, p, e, h⟩ := At.atom_shared (X.setup u.1) (o := 226588) A rfl (by decide) (by decide)
    exact ⟨v, p, by rw [List.getElem?_eq_getElem hi, e]; rfl, by rw [show W.base u j + 4 = W.base u j + it.o + 1 by omega]; exact h⟩
  · rw [h] at hd; cases hd
theorem Ways.zero_rec {u : Threads S} {j : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (hd : x.1 = .first 0 true) (hi : W.base u j + 30 < (X.all u).length) (hh : X.Here u (W.base u j + 30)) :
    (X.all u)[W.base u j + 30]? = some ⟨[[.acc ⟨smw ⟨S, u.1⟩ u.2.1 226588 4, .write .weak 0⟩]], []⟩ := by
  obtain ⟨it, hit, hon, ⟨h, -⟩ | ⟨-, ho, hp, ha⟩⟩ := Tag.item_word (W.tag_ok u hx) (.inr hd)
  · rw [hd] at h; cases h
  · rw [← ho] at hi hh ⊢
    have I := (W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le hh)).item it hit le_rfl hi
    have A := I.at_ (W.coded u) (W.next u hi) hon
    rw [hp, line_63, ha] at A
    rw [List.getElem?_eq_getElem hi, At.st_shared (X.setup u.1) (o := 226588) (ys := [0]) A (by decide) (by decide) (by decide) (by decide)]; rfl

deriving instance DecidableEq for Rel
set_option maxRecDepth 100000 in
private theorem places_low : (Tag.all.all fun t => t.log.items.all fun it => match it.place with
    | some (.sm _ n o r) => Nat.beq o 226588 || decide (r ∈ Rel.none :: rels) && Nat.ble n r.size.2 && Nat.ble (o + match r with | .none => n | _ => r.size.1) 226588
    | some (.fill b o _ _) | some (.save b o _) => Nat.ble (o + b.box) 226588 && Nat.beq (b.box % 128) 0
    | some (.mma _ _ o _ _) => Nat.ble (o + 12288) 226588
    | _ => true) = true := by decide +kernel
theorem put_lt {b : Buf} {o v n : Nat} (hv : v < n) (hn : n % 128 = 0) : put b o v < o + n := by
  obtain ⟨r, h1, h2⟩ := put_near (b := b) (o := o) (u := v); rw [h2]; omega
theorem Tag.sm_low {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {wr : Bool} {n o v w l : Nat} {r : Rel} (hp : it.place = some (.sm wr n o r)) (ho : o ≠ 226588) (hw : w < 24) (hl : l < 32) (hv : v < n) : o + r.at w l + v < 226588 := by
  have H := List.all_eq_true.1 (List.all_eq_true.1 places_low t (Tag.mem_all t h)) it hi
  rw [hp] at H
  simp only [Bool.or_eq_true, Nat.beq_eq, ho, false_or, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  have h4 : r.at w l + r.size.2 ≤ r.size.1 := (Rel.eval (ρ := fun | 1 => l | 3 => w | _ => 0) h1 rfl rfl hl hw (c := 0) (by norm_num)).2
  cases r with
  | none => simp only [Rel.at] at *; omega
  | _ => simp only at h3; omega
theorem Tag.box_low {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {b : Buf} {o v : Nat} {x : Box} (hp : (∃ q, it.place = some (.fill b o q x)) ∨ it.place = some (.save b o x)) (hv : v < b.box) : put b o v < 226588 := by
  have H := List.all_eq_true.1 (List.all_eq_true.1 places_low t (Tag.mem_all t h)) it hi
  rcases hp with ⟨q, hp⟩ | hp <;> rw [hp] at H <;> simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at H <;> exact (put_lt hv H.2).trans_le H.1

/-- What touches the word, by its place. -/
theorem SharedUse.at_ticket {u : Who} (f : u.Fits) {t : Tag} (ht : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {p : Place} (hp : it.place = some p) {wr : Bool} {o : Nat} (h : SharedUse u t p wr o) (ho : 226588 ≤ o) : p = .sm true 4 226588 .none := by
  by_contra hne
  have hw := f.w
  have hl := f.l
  suffices o < 226588 by omega
  cases h with
  | setTicket _ hp => exact (hne hp).elim
  | ticket _ hp => exact (hne hp).elim
  | barrier _ ho => omega
  | setBase _ _ _ _ ho => omega
  | getBase _ _ _ _ ho => omega
  | residual _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.box_low ht hi (.inl ⟨_, hp⟩) hv
  | x _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.box_low ht hi (.inl ⟨_, hp⟩) hv
  | fn _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.box_low ht hi (.inl ⟨_, hp⟩) hv
  | coef _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.box_low ht hi (.inl ⟨_, hp⟩) hv
  | newResidual _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.box_low ht hi (.inr hp) hv
  | y _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.box_low ht hi (.inr hp) hv
  | @mul q k h i s m j _ _ hk hq _ hm ho =>
    rw [ho]; refine (put_lt (n := 12288) (by omega) (by norm_num)).trans_le (by omega)
  | row _ _ hq hv ho => rw [hq] at hp; rw [ho]; exact Tag.sm_low ht hi hp (by omega) hw hl hv
  | rowX _ _ hq hv ho => rw [hq] at hp; rw [ho]; exact Tag.sm_low ht hi hp (by omega) hw hl hv
  | prePost _ hb _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.sm_low ht hi hp (by rcases hb with rfl | rfl <;> simp only [Buf.slots] <;> omega) hw hl hv
  | comb _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.sm_low ht hi hp (by omega) hw hl hv
  | sum _ hh hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.sm_low ht hi hp (by omega) hw hl hv
  | drain _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.sm_low ht hi hp (by omega) hw hl hv
  | lane _ _ hq _ hv ho => rw [hq] at hp; rw [ho]; exact Tag.sm_low ht hi hp (by omega) hw hl hv

/-- **Whatever is done to the word** is a draw or the store that zeroes it. -/
theorem Ways.ticket_word {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {c : Nat} {l : (sid S).Loc} (hl : l ∈ smw ⟨S, κ⟩ c 226588 4) (hin : X.H.In e l) :
    ∃ u : Threads S, u.1 = κ ∧ u.2.1.val = c ∧ ((∃ n, W.Draw u n e) ∨ W.Zeroes u e) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  have hq := List.mem_range.1 hq
  obtain ⟨t, j, x, it, p, wr, hc, U, H⟩ := W.shared hi hm hin
  have hp := H.at_ticket (W.fits _) (W.tag_ok _ U.tag) U.item U.place (by omega)
  subst hp
  obtain ⟨i0, k, z, h3⟩ := U.step.step
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h3
  have hi' := (List.getElem?_eq_some_iff.1 hr).1
  refine ⟨⟨κ, t⟩, rfl, hc, ?_⟩
  rcases Tag.word_item (W.tag_ok _ U.tag) U.item U.place with ⟨hd, ho, -, -⟩ | ⟨hd, ho, -, -⟩ <;> have S0 := U.step <;> rw [ho] at S0 h3 hi'
  · obtain ⟨v, p, h4, -⟩ := W.draw_rec U.tag hd hi' (Run.here h3)
    obtain ⟨-, n, h5, -⟩ := ticket_at U.who (Tag.draws_ticket hd)
    exact .inl ⟨n, j, x, v, h5, U.tag, hd, S0.own h4⟩
  · have h4 := W.zero_rec U.tag hd hi' (Run.here h3)
    have h5 := U.who
    obtain ⟨t', a⟩ := x
    dsimp only at hd
    subst hd
    obtain ⟨h6, h7, h8, -⟩ := h5
    have h9 : (W.who ⟨κ, t⟩).w = 0 := by omega
    obtain rfl : j = 1 - (W.who ⟨κ, t⟩).skip := by omega
    exact .inr ⟨h9, (h8 (by omega)).symm, S0.own h4⟩

variable {W}
theorem Ways.Draw.acc {u : Threads S} {n : Nat} {e : X.E} (h : W.Draw u n e) : Adds X.H (smw ⟨S, u.1⟩ u.2.1 226588 4) e 1 ∧ X.H.fp e = smw ⟨S, u.1⟩ u.2.1 226588 4 ∧ X.H.IsMemOp e ∧ ¬X.H.IsInit e := by
  obtain ⟨j, x, v, -, -, -, h⟩ := h
  have hf : X.H.fp e = smw ⟨S, u.1⟩ u.2.1 226588 4 := (Exec.fp_own h).trans (smw_byte _ _ _ _)
  obtain ⟨h1, h2⟩ := Adds.own h hf
  exact ⟨h1, hf, .inl h1.reads, h1.reads.not_init⟩
/-- The draws of a block are morally strong with each other. -/
theorem Ways.Draw.strong {u u' : Threads S} {n n' : Nat} {e e' : X.E} (h : W.Draw u n e) (h' : W.Draw u' n' e') (hκ : u.1 = u'.1) (hc : u.2.1.val = u'.2.1.val) : X.H.MorallyStrong e e' := by
  obtain ⟨j, x, v, -, -, -, h⟩ := h
  obtain ⟨j', x', v', -, -, -, h'⟩ := h'
  obtain ⟨κ, c, t⟩ := u
  obtain ⟨κ', c', t'⟩ := u'
  dsimp only at hκ hc h h' ⊢
  subst hκ
  obtain rfl := Fin.ext hc
  exact .of_cta h h' ((Run.cta_own h).trans (Run.cta_own h').symm) rfl rfl

theorem Ways.draw_one {u u' : Threads S} {n n' : Nat} {e : X.E} (h : W.Draw u n e) (h' : W.Draw u' n' e) : u = u' ∧ n = n' := by
  obtain ⟨j, x, v, h1, h2, h3, h4⟩ := h
  obtain ⟨j', x', v', h1', h2', h3', h4'⟩ := h'
  rw [h4] at h4'
  injection h4' with e1 e2
  subst e1
  have e2 := (Prod.mk.inj e2).2
  have len : ∀ {t : Tag}, t.ok = true → t.draws = true → 3 < t.log.len := fun ht hd => by
    obtain ⟨it, hit, -, ⟨-, ho, -⟩ | ⟨h, -⟩⟩ := Tag.item_word ht (.inl hd)
    · exact ho ▸ Tag.item_in ht hit
    · rw [h] at hd; cases hd
  obtain ⟨rfl, -⟩ := W.leg_one u h2 h2' (len (W.tag_ok u h2) h3) (len (W.tag_ok u h2') h3') e2
  exact ⟨rfl, by unfold Who.tickAt at h1 h1'; omega⟩

/-- A draw comes after the first barrier of its block, and so after the store that zeroes the word. -/
theorem Ways.Draw.zeroed {u : Threads S} {n : Nat} {e : X.E} (h : W.Draw u n e) : ∃ (v : Threads S) (z : X.E), v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ W.Zeroes v z ∧ z ≠ e ∧ X.H.Cause z e := by
  obtain ⟨j, x, w, h1, h2, h3, h4⟩ := h
  have hs := W.skip_le u
  have hg : W.gate u < W.base u j + 3 := by
    have : W.base u (6 - (W.who u).skip) ≤ W.base u j := Route.base_mono _ (by unfold Who.tickAt at h1; omega)
    unfold Ways.gate; omega
  obtain ⟨q0, k0, y0, h5, h6, h7⟩ := W.opened h4 hg
  obtain ⟨v, e1, e2, e3, e4⟩ := W.maker_there (κ := u.1) u.2.1 (w := 0) (by omega)
  obtain ⟨⟨h8, h9⟩, h10⟩ := h7 v e1 e2
  have hsv := W.skip_le v
  have hx : W.tag v (1 - (W.who v).skip) = some (.first 0 true, (W.who v).start) := by
    unfold Guide.tag
    rw [show 1 - (W.who v).skip + (W.who v).skip = 1 by omega]
    change some ((W.who v).early 1, _) = _
    simp [Who.early, e3, e4]
  have hl : W.base v (1 - (W.who v).skip) + 30 < W.gate v := by
    have k1 := W.base_next v hx
    dsimp only at k1
    have k2 : W.base v (1 - (W.who v).skip + 1) ≤ W.gate v := Route.base_mono _ (by omega)
    obtain ⟨it, hit, -, ⟨h, -⟩ | ⟨-, ho, -⟩⟩ := Tag.item_word (t := .first 0 true) (by rfl) (.inr rfl)
    · cases h
    · have k3 : it.o < _ := Tag.item_in (by rfl) hit
      omega
  have hr := W.zero_rec hx rfl (hl.trans_le h8) (h9.mono hl.le)
  obtain ⟨z, hz⟩ := h9 _ hl 0 0 _ (by unfold ownAt; rw [hr]; rfl)
  have hb : X.H.BasePath z e := (h10 hz hl (by simp [Exec.tcgen05, hz])).trans (Run.path h5 h4 (.inl hg) (.inl h6) (.inl (by simp [Exec.tcgen05, h4])))
  refine ⟨v, z, e1, e2, ⟨e3, e4, hz⟩, X.ha.base_ne hb, X.ha.base_cause hb (proxy_own hz (by simp)) (proxy_own h4 (by simp)) ?_⟩
  rw [address_own hz, address_own h4]
  obtain ⟨κ, c, t⟩ := u
  obtain ⟨κ', c', t'⟩ := v
  dsimp only at e1 e2 ⊢
  subst e1
  obtain rfl := Fin.ext e2
  rfl

theorem Ways.zero_one {u u' : Threads S} {e e' : X.E} (h : W.Zeroes u e) (h' : W.Zeroes u' e') (hκ : u.1 = u'.1) (hc : u.2.1.val = u'.2.1.val) : e = e' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain rfl := W.maker_one hκ hc (h1.trans h1'.symm) h2 h2'
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h3
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨x, hx⟩ : ∃ x, W.tag u (1 - (W.who u).skip) = some x := ⟨((W.who u).early 1, (W.who u).start), by
    unfold Guide.tag; rw [show 1 - (W.who u).skip + (W.who u).skip = 1 by have := W.skip_le u; omega]; rfl⟩
  have hd : x.1 = .first 0 true := by
    unfold Guide.tag at hx; rw [show 1 - (W.who u).skip + (W.who u).skip = 1 by have := W.skip_le u; omega] at hx
    cases hx; simp [Who.early, h1, h2]
  exact (Run.own_one u (W.zero_rec hx hd hi (Run.here h3)) rfl h3 h3').1

variable (W)
theorem Ways.draws_finite (κ : Fin S.launches.length) (c : Nat) : {e | ∃ (u : Threads S) (n : Nat), u.1 = κ ∧ u.2.1.val = c ∧ W.Draw u n e}.Finite :=
  X.he.finite_own fun e ⟨u, n, _, _, j, x, v, _, _, _, h⟩ => ⟨_, _, _, _, h⟩
/-- The draws of a block. -/
noncomputable def Ways.drawers (κ : Fin S.launches.length) (c : Nat) : Finset X.E := (W.draws_finite κ c).toFinset
theorem Ways.mem_drawers {κ : Fin S.launches.length} {c : Nat} {e : X.E} : e ∈ W.drawers κ c ↔ ∃ (u : Threads S) (n : Nat), u.1 = κ ∧ u.2.1.val = c ∧ W.Draw u n e := by simp [Ways.drawers]

theorem Ways.ticket_tally {κ : Fin S.launches.length} {c : Nat} (ne : (W.drawers κ c).Nonempty) : Tally X.H (smw ⟨S, κ⟩ c 226588 4) (W.drawers κ c) (fun _ => 1) 0 := by
  obtain ⟨e0, h0⟩ := ne
  obtain ⟨u0, n0, rfl, rfl, D0⟩ := W.mem_drawers.1 h0
  obtain ⟨v, z, e1, e2, Z, -⟩ := D0.zeroed
  have fpz : X.H.fp z = smw ⟨S, u0.1⟩ u0.2.1 226588 4 := by
    rw [Exec.fp_own Z.2.2, ← smw_same e1 e2]; exact smw_byte _ _ _ _
  refine Tally.store (z := z) X.ha (by simp) ?_ (by norm_num) (by simp [Exec.Writes, Exec.acc?, Z.2.2, Op.mapR, Op.writes]) (by rintro ⟨_, _, h⟩; rw [Z.2.2] at h; cases h) fpz (by simp [Exec.wv, Exec.acc?, Z.2.2, Op.mapR])
    (fun w l ww hl iw => ?_) (fun a ha => ?_) (fun a ha b hb => ?_) fun a ha => ?_
  · intro l hl; obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    rw [X.he.space, show S.prog.space (sm ⟨S, u0.1⟩ u0.2.1 (226588 + q)) = .shared from Setup.space_sm (k := ⟨S, u0.1⟩) _ _]; rfl
  · by_cases hi : X.H.IsInit w
    · exact .inr (.inl hi)
    obtain ⟨u, h1, h2, ⟨n, h3⟩ | h3⟩ := W.ticket_word hi (.inr ww) hl iw
    · exact .inl (W.mem_drawers.2 ⟨u, n, h1, h2, h3⟩)
    · exact .inr (.inr (Ways.zero_one h3 Z (h1.trans e1.symm) (h2.trans e2.symm)))
  · obtain ⟨u, n, h1, h2, h3⟩ := W.mem_drawers.1 ha
    rw [← smw_same h1 h2]; exact h3.acc.1
  · obtain ⟨u, n, h1, h2, h3⟩ := W.mem_drawers.1 ha
    obtain ⟨u', n', h1', h2', h3'⟩ := W.mem_drawers.1 hb
    exact (h3.strong h3' (h1.trans h1'.symm) (h2.trans h2'.symm)).atomic
  · obtain ⟨u, n, h1, h2, h3⟩ := W.mem_drawers.1 ha
    obtain ⟨v', z', e1', e2', Z', h4⟩ := h3.zeroed
    obtain rfl := Ways.zero_one Z Z' ((e1.trans h1.symm).trans e1'.symm) ((e2.trans h2.symm).trans e2'.symm)
    exact h4

theorem Tag.shuffle {t : Tag} (h : t.ok = true) (ht : t.ticket = true) : (∃ it ∈ t.log.items, it.pc = 3911 ∧ it.o = (bif t.draws then 4 else 3) ∧ it.on = none ∧ it.args = [bif t.draws then .var 1024 else .lit 0, .lit 0, .lit 31, .lit 4294967295]) ∧
    ((bif t.draws then 4 else 3, .same (.var (1000 + 8 * bif t.draws then 4 else 3)) (.var 15)) : Nat × Owe) ∈ t.log.owes := by
  constructor
  · have h1 := of_decide_eq_true (List.all_eq_true.1 shuffle_items t (Tag.mem_all t h))
    rw [ht] at h1
    obtain ⟨y, hy, hym⟩ : ∃ y, y ∈ t.log.items.filterMap (fun it => bif Nat.beq it.pc 3911 then some (it.o, it.on, it.args) else none) ∧ y = (bif t.draws then 4 else 3, none, [bif t.draws then .var 1024 else .lit 0, .lit 0, .lit 31, .lit 4294967295]) := by
      rw [h1]; exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
    subst hym
    obtain ⟨it, hit, h2⟩ := List.mem_filterMap.1 hy
    cases hp : Nat.beq it.pc 3911 <;> rw [hp] at h2
    · cases h2
    · simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h2
      exact ⟨it, hit, Nat.eq_of_beq_eq_true hp, h2.1, h2.2.1, h2.2.2⟩
  · have h1 := List.all_eq_true.1 shuffle_owes t (Tag.mem_all t h)
    rw [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true] at h1
    obtain ⟨⟨w, hw, h2⟩, -⟩ := h1
    exact of_decide_eq_true h2 ▸ hw
theorem Tag.shuffled {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) (hp : it.pc = 3911) : t.ticket = true ∧ it.o = (bif t.draws then 4 else 3) ∧ it.on = none ∧ it.args = [bif t.draws then .var 1024 else .lit 0, .lit 0, .lit 31, .lit 4294967295] := by
  have h1 := of_decide_eq_true (List.all_eq_true.1 shuffle_items t (Tag.mem_all t h))
  have h2 : (it.o, it.on, it.args) ∈ t.log.items.filterMap (fun it => bif Nat.beq it.pc 3911 then some (it.o, it.on, it.args) else none) := List.mem_filterMap.2 ⟨it, hi, by rw [hp]; rfl⟩
  rw [h1] at h2
  cases ht : t.ticket <;> rw [ht] at h2
  · cases h2
  · have h2 := List.mem_singleton.1 h2
    simp only [Prod.mk.injEq] at h2
    exact ⟨rfl, h2.1, h2.2.1, h2.2.2⟩

/-- **What a warp is told is what its draw read**, for each lane past the shuffle. -/
theorem Ways.drawn {v : Threads S} {j n : Nat} {x : Tag × Spot} (hx : W.tag v j = some x) (ht : x.1.ticket = true) (hj : j + (W.who v).skip = (W.who v).tickAt n) {i : Nat} (hl : i ≤ (X.all v).length) (hu : X.Here v i) (hi : W.base v j + (bif x.1.draws then 4 else 3) < i) :
    ∃ (u : Threads S) (d : X.E), Mate v u ∧ W.Draw u n d ∧ ∃ m, X.H.rv d = .num m ∧ (W.who v).tk n = m % 2 ^ 32 := by
  obtain ⟨⟨it, hit, hpc, ho, hon, hargs⟩, how⟩ := Tag.shuffle (W.tag_ok v hx) ht
  rw [← ho] at hi how
  have hq := hi.trans_le hl
  have K := W.leg v hx (m := it.o) (by omega) (W.paid v _ hq.le (hu.mono hi.le))
  have I := K.item it hit le_rfl hq
  have hP := W.paid v _ hq.le (hu.mono hi.le)
  have A := I.at_ (W.coded v) (W.next v hq) hon
  rw [hpc, line_3911, hargs] at A
  have M := At.shfl (X.setup v.1) (by decide) A (by rfl) (j := 0) (shfl_idx (j := 0) (Nat.mod_lt _ (by norm_num)) (by norm_num))
  obtain ⟨ins, a0, b0, rest, hrec, hins⟩ := Guide.goes_well (W := W.toGuide) hq (hu.mono hi) hP (fun v _ i' hi' hh _ => W.paid v i' hi'.le hh) M nofun
  -- lane 0 at the same meeting
  have hme : ownAt X.all v (W.base v j + it.o) 0 0 = some (.meet (meetOf v (W.st v (W.base v j + it.o)).meets) { site := (W.st v (W.base v j + it.o)).pc, arg := (Term.eval (W.val v j) (bif x.1.draws then Term.var 1024 else Term.lit 0) % 2 ^ 32) } ins) := by rw [Guide.own_rec (X := X) hq, hrec]; rfl
  obtain ⟨b, hb⟩ := Guide.own_ev (hu.mono hi) (k := 1) (j := 0) (z := .acc ⟨[meetOf v (W.st v (W.base v j + it.o)).meets], .read .weak (.wait (.reached 32)) b0⟩) (by rw [Guide.own_rec (X := X) hq, hrec]; rfl)
  obtain ⟨o', ho', t, ht1, ht2, ht3, i', k', j', y, hm', e', z', he'⟩ := X.all_offered hme hb 0
  have hu' := Run.here he'
  obtain ⟨ra, na, hra, hna⟩ := Run.own_pos he'
  have hia := (List.getElem?_eq_some_iff.1 hra).1
  have hmv : Warp.MeetR (X.all v)[W.base v j + it.o] (meetOf v (W.st v (W.base v j + it.o)).meets) _ ins := ⟨0, 0, by rw [hrec]; rfl⟩
  have hmu : Warp.MeetR (X.all ⟨v.1, t⟩)[i'] (meetOf v (W.st v (W.base v j + it.o)).meets) o' y := ⟨k', j', by rw [← Guide.own_rec hia]; exact hm'⟩
  obtain ⟨m, hmeets⟩ := W.mate_of hia hmu
  have hPa := W.paid ⟨v.1, t⟩ i' hia.le hu'
  have hsite := (W.one_line m hq hia hP hPa hmv hmu hmeets.symm).1
  obtain ⟨j1, x1, hx1, it1, hs1, rfl, I1, -, hsite1, hst1, hme1⟩ := W.meets_in ⟨v.1, t⟩ hia hPa hmu
  have hpc1 : it1.pc = 3911 := hsite1.symm.trans (hsite.symm.trans (I.pc.trans hpc))
  have hit1 := (List.mem_filter.1 hs1).1
  obtain ⟨hk1, ho1, hon1, ha1⟩ := Tag.shuffled (W.tag_ok _ hx1) hit1 hpc1
  have hl : (W.who ⟨v.1, t⟩).l = 0 := (W.isL _).trans ht3
  obtain ⟨-, n1, hn1, -, -, hd1⟩ := ticket_at (Who.at_of (W.fits _).w hx1) hk1
  rw [hl] at hd1
  -- the same turn
  have hm := W.who_mate m
  obtain ⟨hvt, n0, hn0, htk, -, -⟩ := ticket_at (Who.at_of (W.fits v).w hx) ht
  have h2 : 2 ≤ (W.who v).w := by rcases hvt with h | h <;> omega
  obtain ⟨j2, x2, hx2, it2, hs2, he2, I2, -, -, hst2, hme2⟩ := W.meets_in v hq hP hmv
  obtain ⟨rfl, hoo⟩ := W.leg_one v hx hx2 (Tag.item_in (W.tag_ok v hx) hit) (Tag.item_in (W.tag_ok v hx2) (List.mem_filter.1 hs2).1) he2
  obtain rfl := Option.some.inj (hx.symm.trans hx2)
  have hx0 : (W.who v).sched (j + (W.who v).skip) = some x := hx
  have hsi := Who.sites_alike hm h2 (j + (W.who v).skip)
  rw [hx0] at hsi
  obtain ⟨y, hy, hsy⟩ := Option.map_eq_some_iff.1 hsi.symm
  rw [he2] at hmeets I2
  rw [show it2.pc = 3911 from I2.pc.symm.trans (by rw [← hoo]; exact I.pc.trans hpc)] at hst2
  have z1 := (Tag.ticket_site (W.tag_ok _ hx1) (hpc1 ▸ hst1)).1
  have z2 := (Tag.ticket_site (W.tag_ok v hx) hst2).1
  have hpa := (W.toGuide.count v hx (Tag.item_in (W.tag_ok v hx) hit).le hq.le hP)
  rw [hoo] at hpa
  rw [hme1, hpa, Who.past_alike hm h2, z1, z2] at hmeets
  obtain ⟨e1, -⟩ := Who.past_in hx1 hy (by rw [z1] at hst1; exact (List.getElem?_eq_some_iff.1 hst1).1) (by rw [z2] at hst2; rw [hsy]; exact (List.getElem?_eq_some_iff.1 hst2).1) hmeets
  have hnn : n1 = n := by
    have ht := Who.turns_alike hm h2
    unfold Who.tickAt at hn1 hj
    rw [hm.w] at hn1
    omega
  subst hnn
  -- its draw
  have hd : x1.1.draws = true := by simpa using hd1
  rw [hd] at ha1 ho1
  have hb3 : W.base ⟨v.1, t⟩ j1 + it1.o = W.base ⟨v.1, t⟩ j1 + 3 + 1 := by rw [ho1]; rfl
  have hh3 := hu'.mono (show W.base ⟨v.1, t⟩ j1 + 3 ≤ _ by omega)
  obtain ⟨w, p, h4, h5⟩ := W.draw_rec hx1 hd (by omega) hh3
  obtain ⟨d, hd4⟩ := Guide.own_ev (hu'.mono (show W.base ⟨v.1, t⟩ j1 + 3 + 1 ≤ _ by omega)) (k := 0) (j := 0) (z := .acc ⟨smw ⟨S, v.1⟩ t.1 226588 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) w⟩) (by unfold ownAt; rw [h4]; rfl)
  refine ⟨_, d, m, ⟨j1, x1, w, hn1, hx1, hd, hd4⟩, ?_⟩
  have hrv : X.H.rv d = w := by simp [Exec.rv, Exec.acc?, hd4, Op.mapR]
  obtain ⟨m0, hm0⟩ : ∃ m, X.H.rv d = .num m := by
    have hmem : d ∈ W.drawers v.1 t.1.val := W.mem_drawers.2 ⟨⟨v.1, t⟩, n1, rfl, rfl, ⟨j1, x1, w, hn1, hx1, hd, hd4⟩⟩
    exact ⟨_, (W.ticket_tally ⟨d, hmem⟩).value X.ha hmem⟩
  -- what lane 0 offers
  have hp1 := W.next ⟨v.1, t⟩ hia
  have A1 := I1.at_ (W.coded _) hp1 hon1
  rw [hpc1, line_3911, ha1] at A1
  have M1 := At.shfl (X.setup v.1) (by decide) A1 (by rfl) (j := 0) (shfl_idx (j := 0) (Nat.mod_lt _ (by norm_num)) (by norm_num))
  have harg := M1.arg (fun ins rest h => by split at h <;> [rw [h.1]; rw [h]] <;> simp) hmu
  have hdst : (lines 3911).2.dsts = [3520, 3521] := by rw [line_3911]; rfl
  have hins0 : (W.st v (W.base v j + it.o + 1)).regs 3520 = some o'.arg := by rw [ho'] at hins; exact hins.2.1
  have h3910 : (W.st ⟨v.1, t⟩ (W.base ⟨v.1, t⟩ j1 + 3)).pc = 3910 := by
    obtain ⟨it3, hit3, -, ⟨-, ho3, hp3, -⟩ | ⟨h, -⟩⟩ := Tag.item_word (W.tag_ok _ hx1) (.inl hd)
    · have := ((W.leg ⟨v.1, t⟩ hx1 (m := it3.o) (by omega) (W.paid _ _ (by omega) (ho3 ▸ hh3))).item it3 hit3 le_rfl (by omega)).pc
      rw [ho3] at this; exact this.trans hp3
    · rw [h] at hd; cases hd
  have hdraw := W.val_told (u := ⟨v.1, t⟩) hx1 (o := 3) (k := 0) (d := 3519) (by omega) (by rw [h3910, line_3910]; rfl) h5
  have htold := W.val_told (u := v) hx (o := it.o) (k := 0) (by omega) (by rw [show (W.st v (W.base v j + it.o)).pc = 3911 from I.pc.trans hpc, hdst]; rfl) hins0
  have hpaid := W.paid v (W.base v j + it.o + 1) hq (hu.mono hi) j (it.o + 1) (by change W.base v j + _ ≤ _; omega) _ (W.toGuide.route_some v hx) _ how (Nat.lt_succ_self _)
  change W.val v j (1000 + 8 * it.o) = W.val v j 15 at hpaid
  rw [Nat.add_zero, hpaid, W.val_low v hx rfl] at htold
  change x.2.tk = _ at htold
  have hdraw : W.val ⟨v.1, t⟩ j1 1024 = _ := hdraw
  have h15 : n0 = n1 := by unfold Who.tickAt at hn0 hj; omega
  refine ⟨m0, hm0, ?_⟩
  rw [← h15, ← htk, htold, harg]
  change W.val ⟨v.1, t⟩ j1 1024 % _ = _
  rw [hdraw, ← hrv, hm0]
  exact Nat.mod_mod _ _

variable {W}
theorem Ways.draw_two {u : Threads S} {n : Nat} {d d' : X.E} (h : W.Draw u n d) (h' : W.Draw u n d') : d = d' := by
  obtain ⟨j, x, v, h1, h2, h3, h4⟩ := h
  obtain ⟨j', x', v', h1', h2', h3', h4'⟩ := h'
  obtain rfl : j = j' := by omega
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h4
  obtain ⟨v, p, h5, -⟩ := W.draw_rec h2 h3 (List.getElem?_eq_some_iff.1 hr).1 (Run.here h4)
  exact (Run.own_one u h5 rfl h4 h4').1

/-- Lane 0 draws. -/
theorem Ways.Draw.lane {u : Threads S} {n : Nat} {d : X.E} (h : W.Draw u n d) : (W.who u).ticks ∧ (W.who u).l = 0 ∧ (W.who u).fine n = true := by
  obtain ⟨j, x, v, h1, h2, h3, -⟩ := h
  obtain ⟨h4, n', h5, -, h6, h7⟩ := ticket_at (Who.at_of (W.fits u).w h2) (Tag.draws_ticket h3)
  obtain rfl : n = n' := by unfold Who.tickAt at h1 h5; omega
  exact ⟨h4, by simpa [h3] using h7.symm, h6⟩

theorem Ways.Draw.mate {u u' : Threads S} {n n' : Nat} {d d' : X.E} (h : W.Draw u n d) (h' : W.Draw u' n' d') (m : Mate u u') : u = u' := by
  have h1 := h.lane.2.1; have h2 := h'.lane.2.1
  rw [W.isL] at h1 h2
  obtain ⟨κ, c, t⟩ := u; obtain ⟨κ', c', t'⟩ := u'
  obtain ⟨e1, e2, e3⟩ := m
  dsimp only at e1 e2 e3 h1 h2
  subst e1
  obtain rfl := Fin.ext e2
  obtain rfl : t = t' := Fin.ext (by omega)
  rfl

/-- A lane that draws again was told a good ticket before. -/
theorem Ways.Draw.next {u : Threads S} {n n' : Nat} {d d' : X.E} (h : W.Draw u n d) (h' : W.Draw u n' d') (hn : n < n') {m : Nat} (hm : X.H.rv d = .num m) : (W.who u).tk n = m % 2 ^ 32 ∧ (W.who u).good ((W.who u).tk n) = true := by
  have hf := Who.fine_le (show n + 1 ≤ n' from hn) h'.lane.2.2
  refine ⟨?_, (Bool.and_eq_true_iff.1 hf).2⟩
  obtain ⟨j, x, v, h1, h2, h3, h4⟩ := id h
  obtain ⟨j', x', v', h1', h2', h3', h4'⟩ := h'
  have hb := W.toGuide.base_next u h2
  have hlen : 4 < x.1.log.len := by
    obtain ⟨⟨it, hit, -, ho, -⟩, -⟩ := Tag.shuffle (W.tag_ok u h2) (Tag.draws_ticket h3)
    rw [h3] at ho
    have := Tag.item_in (W.tag_ok u h2) hit; rw [ho] at this; exact this
  have hj : W.base u (j + 1) ≤ W.base u j' := Route.base_mono _ (by unfold Who.tickAt at h1 h1'; omega)
  obtain ⟨u1, d1, m1, h5, m', h6, h7⟩ := W.drawn h2 (Tag.draws_ticket h3) h1 (by obtain ⟨r, -, hr, -⟩ := Run.own_pos h4'; exact (List.getElem?_eq_some_iff.1 hr).1.le) (Run.here h4') (by rw [h3]; change _ + 4 < _; omega)
  obtain rfl := Ways.Draw.mate h h5 m1
  obtain rfl := Ways.draw_two h h5
  rw [hm] at h6; cases h6; exact h7

variable (W)
open Classical in
/-- A draw returns how many came before it. -/
theorem Ways.draw_rank {κ : Fin S.launches.length} {c : Nat} {d : X.E} (h : d ∈ W.drawers κ c) : X.H.rv d = .num (((W.drawers κ c).filter (X.H.co · d)).card % 2 ^ 32) := by
  rw [(W.ticket_tally ⟨d, h⟩).value X.ha h]; simp

/-- **A block's warps draw some two million tickets at most.** -/
theorem Ways.draws_few (κ : Fin S.launches.length) (c : Nat) : (W.drawers κ c).card ≤ 2 ^ 21 + 24 := by
  by_contra hc
  have hne : (W.drawers κ c).Nonempty := Finset.card_pos.1 (by omega)
  have T := W.ticket_tally hne
  have H : ∀ k : Fin 24, ∃ u n d, u.1 = κ ∧ u.2.1.val = c ∧ W.Draw u n d ∧ X.H.rv d = .num (2 ^ 21 + k.val) := fun k => by
    obtain ⟨d, hd, e⟩ := CountedOver.card_surj X.ha T.counted (k := 2 ^ 21 + k.val) (by omega)
    obtain ⟨u, n, h1, h2, h3⟩ := W.mem_drawers.1 hd
    refine ⟨u, n, d, h1, h2, h3, ?_⟩
    rw [W.draw_rank hd, e, Nat.mod_eq_of_lt (by omega)]
  choose u n d h1 h2 h3 h4 using H
  obtain ⟨k, k', hk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 24 => (⟨(u k).2.2.val / 32 - 4, by
    have := (h3 k).lane.1; have h := (W.fits (u k)).w; rw [W.isW] at h; omega⟩ : Fin 20)) (by simp)
  have hw : (u k).2.2.val / 32 = (u k').2.2.val / 32 := by
    have a := (h3 k).lane.1; have b := (h3 k').lane.1
    unfold Who.ticks at a b
    rw [W.isW] at a b
    have := Fin.val_eq_of_eq he
    dsimp only at this; omega
  have hu : u k = u k' := (h3 k).mate (h3 k') ⟨(h1 k').trans (h1 k).symm, (h2 k').trans (h2 k).symm, hw.symm⟩
  have key : ∀ k k' : Fin 24, u k = u k' → ¬n k < n k' := fun k k' hu hn => by
    obtain ⟨a, b⟩ := (h3 k).next (hu ▸ h3 k') hn (h4 k)
    rw [a, Nat.mod_eq_of_lt (by omega)] at b
    have b := of_decide_eq_true b
    have := (W.fits (u k)).rows
    unfold Who.task Who.tasks at b
    have := (W.fits (u k)).b
    have h1 : 524288 ≤ (2 ^ 21 + k.val) / 4 := by omega
    have h2 : (2 ^ 21 + k.val) / 4 < 524300 := by omega
    have h3 := Nat.mod_lt (2 ^ 21 + k.val) (show 0 < 4 by omega)
    generalize (2 ^ 21 + k.val) / 4 = q at b h1 h2
    generalize (2 ^ 21 + k.val) % 4 = q' at b h3
    rw [Nat.mod_eq_of_lt (by omega)] at b
    omega
  have h5 := key k k' hu; have h6 := key k' k hu.symm
  obtain ⟨hn⟩ : Nonempty (n k = n k') := ⟨by omega⟩
  have h7 := h3 k'
  rw [← hu, ← hn] at h7
  have h8 := (h4 k).symm.trans ((congrArg X.H.rv (Ways.draw_two (h3 k) h7)).trans (h4 k'))
  exact hk (Fin.ext (by injection h8; omega))

/-- That a thread has gone past the shuffle by which its warp hears its `n`-th ticket. -/
def Ways.Hears (v : Threads S) (n : Nat) : Prop := ∃ i j x, i ≤ (X.all v).length ∧ X.Here v i ∧ W.tag v j = some x ∧ x.1.ticket = true ∧ j + (W.who v).skip = (W.who v).tickAt n ∧ W.base v j + (bif x.1.draws then 4 else 3) < i

/-- **A ticket is the number of a draw**: what a warp hears is what its lane 0 drew, which is how many the block drew before. -/
theorem Ways.ticket {v : Threads S} {n : Nat} (h : W.Hears v n) :
    ∃ (u : Threads S) (d : X.E), Mate v u ∧ W.Draw u n d ∧ X.H.rv d = .num ((W.who v).tk n) ∧ (W.who v).tk n < (W.drawers v.1 v.2.1).card := by
  classical
  obtain ⟨i, j, x, hl, hh, h1, h2, h3, h4⟩ := h
  obtain ⟨u, d, m, h5, r, h6, h7⟩ := W.drawn h1 h2 h3 hl hh h4
  have hd : d ∈ W.drawers v.1 v.2.1 := W.mem_drawers.2 ⟨u, n, m.launch, m.cta, h5⟩
  have T := W.ticket_tally ⟨d, hd⟩
  have hr := W.draw_rank hd
  have hl := CountedFp.card_lt X.ha hd
  have hf := W.draws_few v.1 v.2.1
  rw [Nat.mod_eq_of_lt (by omega)] at hr
  rw [hr] at h6; cases h6
  rw [Nat.mod_eq_of_lt (by omega)] at h7
  exact ⟨u, d, m, h5, by rw [h7]; exact hr, by rw [h7]; exact hl⟩

theorem Ways.ticket_small {v : Threads S} {n : Nat} (h : W.Hears v n) : (W.who v).tk n < 2 ^ 24 := by
  obtain ⟨-, -, -, -, -, h⟩ := W.ticket h
  have := W.draws_few v.1 v.2.1
  omega

/-- **No two warps of a block hear one ticket, nor does one warp twice.** -/
theorem Ways.ticket_one {v v' : Threads S} {n n' : Nat} (h : W.Hears v n) (h' : W.Hears v' n') (hκ : v'.1 = v.1) (hc : v'.2.1.val = v.2.1.val) (ht : (W.who v).tk n = (W.who v').tk n') : Mate v v' ∧ n = n' := by
  classical
  obtain ⟨u, d, m, h5, h6, h7⟩ := W.ticket h
  obtain ⟨u', d', m', h5', h6', h7'⟩ := W.ticket h'
  have hd : d ∈ W.drawers v.1 v.2.1 := W.mem_drawers.2 ⟨u, n, m.launch, m.cta, h5⟩
  have hd' : d' ∈ W.drawers v.1 v.2.1 := W.mem_drawers.2 ⟨u', n', m'.launch.trans hκ, m'.cta.trans hc, h5'⟩
  have T := W.ticket_tally ⟨d, hd⟩
  have hf := W.draws_few v.1 v.2.1
  have hr := W.draw_rank hd; have hr' := W.draw_rank hd'
  have hl := CountedFp.card_lt X.ha hd; have hl' := CountedFp.card_lt X.ha hd'
  rw [Nat.mod_eq_of_lt (by omega)] at hr hr'
  rw [h6] at hr; rw [h6', ← ht] at hr'
  injection hr with a; injection hr' with b
  obtain rfl : d = d' := by
    rcases CountedOver.compare X.ha T.counted hd hd' with e | e | e
    · have := CountedOver.increasing X.ha T.counted hd hd' e; omega
    · exact e
    · have := CountedOver.increasing X.ha T.counted hd' hd e; omega
  obtain ⟨rfl, rfl⟩ := W.draw_one h5 h5'
  exact ⟨⟨hκ, hc, m'.warp.symm.trans m.warp⟩, rfl⟩

/-- **Each number below the count of the draws is drawn.** -/
theorem Ways.ticket_all (κ : Fin S.launches.length) (c : Nat) {r : Nat} (hr : r < (W.drawers κ c).card) : ∃ u n d, u.1 = κ ∧ u.2.1.val = c ∧ W.Draw u n d ∧ X.H.rv d = .num r := by
  classical
  have T := W.ticket_tally (Finset.card_pos.1 (by omega) : (W.drawers κ c).Nonempty)
  obtain ⟨d, hd, e⟩ := CountedOver.card_surj X.ha T.counted hr
  obtain ⟨u, n, h1, h2, h3⟩ := W.mem_drawers.1 hd
  have := W.draws_few κ c
  exact ⟨u, n, d, h1, h2, h3, by rw [W.draw_rank hd, e, Nat.mod_eq_of_lt (by omega)]⟩

variable {W}
/-- A thread at a poll for Norm has heard its ticket. -/
theorem Ways.Asks.hears {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} (h : W.Asks u j x it .ofNorm) (hl : W.base u j + it.o ≤ (X.all u).length) (hh : X.Here u (W.base u j + it.o)) :
    ∃ n, W.Hears u n ∧ x.2.tk = (W.who u).tk n ∧ j + (W.who u).skip = (W.who u).tickAt n ∧ (W.who u).fine (n + 1) = true := by
  have ha := Who.at_of (W.fits u).w h.tag
  have h1 := h.asks
  obtain ⟨t, a⟩ := x
  cases t <;> first | cases h1 | skip
  obtain ⟨-, n, h2, h3, -, -, h4⟩ := ha
  dsimp only at h4
  subst h4
  have h5 := List.all_eq_true.1 shuffle_owes _ (Tag.mem_all _ (W.tag_ok u h.tag))
  rw [Bool.or_eq_true, Bool.and_eq_true] at h5
  have h6 := List.all_eq_true.1 (h5.resolve_left Bool.false_ne_true).2 it h.item
  rw [h.line] at h6
  have h6 : 4 < it.o := by simpa using h6
  exact ⟨n, ⟨_, j, _, hl, hh, h.tag, rfl, h2, by cases Tag.draws _ <;> dsimp only [cond] <;> omega⟩, rfl, h2, h3⟩

theorem Ways.Asks.small {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {c : Which} (h : W.Asks u j x it c) (hl : W.base u j + it.o ≤ (X.all u).length) (hh : X.Here u (W.base u j + it.o)) : x.2.tk < 2 ^ 24 := by
  have h1 := h.asks
  have ha := Who.at_of (W.fits u).w h.tag
  obtain ⟨t, a⟩ := x
  cases t <;> first | cases h1 | skip
  · obtain ⟨-, -, -, -, n, -, -, h4⟩ := ha
    dsimp only at h4; subst h4; exact Nat.two_pow_pos 24
  · obtain ⟨n, h2, h3, -⟩ := h.hears hl hh
    rw [h3]; exact W.ticket_small h2
end
end Lachesis.MegaMhc
