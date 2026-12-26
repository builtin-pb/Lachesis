import Kernels.GemmSgl.WalkArith

/-! # The asking warp, line by line

Written by `scripts/asking.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers at the head of a round. -/
abbrev askHead {k : KLaunch} (t : Thread k) (v : Nat) : Regs :=
  [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (566, (v % 2)), (567, (v / 2 % 2))]

/-- The registers behind the last round. -/
abbrev askEnd (V : Nat) : Regs :=
  [(562, (1 - V / 2 % 2)), (563, (V % 2))]

theorem ask_a (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat}
    (cont : Go k d t a n 696 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (584, 16)] F) :
    Go k d t a (n + 18) 678 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (566, (v % 2)), (567, (v / 2 % 2))] (⟨(v + 1), 0, 683, m, .wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 687, m, .arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 692, m, .wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 693, m, .fence (.restricted (.sharedCluster true)), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 678) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 679) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 680) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 681) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 682) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 683) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 684) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 685) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 686) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 687) (r := 0) (o := (8 * (v % 2) + 320)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v577 =>  ?_
  refine Go.alu (pc := 688) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 689) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 690) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 691) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 692) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 693) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 694) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 695) (ns := [16]) (w := 16) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (584, 16)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_b1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ln t < 4)
    (cont : ∀ u701 z701 : Nat, Go k d t a n 702 (m + 1) 2 { q with fl := u701 != 0 } [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (590, z701), (591, u701)] F) :
    Go k d t a (n + 6) 696 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (584, 16)] (⟨(v + 1), 0, 698, m, .arrive (ln t) (ansAt (v % 2)) 16 .release .cta, false⟩ :: ⟨(v + 1), 0, 701, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 696) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.mapaYes (pc := 697) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) h rfl rfl rfl (ind_ne.2 hl) rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arriveYes (pc := 698) (r := (ln t)) (o := (8 * (v % 2) + 208)) (tx := 16) h rfl rfl rfl (ind_ne.2 hl) rfl (by omega) (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v587 =>  ?_
  refine Go.alu (pc := 699) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 700) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 701) h rfl rfl rfl (by omega) rfl fun u701 z701 =>  ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (590, z701), (591, u701)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u701 z701

theorem ask_b0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ¬ln t < 4)
    (cont : ∀ u701 z701 : Nat, Go k d t a n 702 (m + 1) 2 { q with fl := u701 != 0 } [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (590, z701), (591, u701)] F) :
    Go k d t a (n + 6) 696 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (584, 16)] (⟨(v + 1), 0, 701, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 696) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.past (pc := 697) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.past (pc := 698) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 699) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 700) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 701) h rfl rfl rfl (by omega) rfl fun u701 z701 =>  ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (590, z701), (591, u701)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u701 z701

theorem ask_c1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 710 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1))] F) :
    Go k d t a (n + 8) 702 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (590, z), (591, u)] (⟨(v + 1), 0, 706, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 709, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 702) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 703) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 704) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 705) h rfl rfl rfl rfl ?_
  refine Go.fence (pc := 706) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.alu (pc := 707) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 708) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.ask (pc := 709) (s := v % 2) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (dA rfl (by omega) (by omega) (by decide) (by unfold ansAt; omega)) (by omega) ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_c0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 710 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 702 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (575, 0), (578, ((v % 2) + 1)), (579, (8 * (v % 2))), (580, (adr (rk k t.1) (8 * (v % 2)))), (583, (adr (rk k t.1) (8 * (v % 2) + 208))), (590, z), (591, u)] (⟨(v + 1), 0, 706, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 709, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 702) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 703) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 704) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 705) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 678 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - (v + 1) / 2 % 2)), (563, ((v + 1) % 2)), (564, ((v + 1) % 2)), (565, ((v + 1) / 2 % 2)), (566, ((v + 1) % 2)), (567, ((v + 1) / 2 % 2))] F) :
    Go k d t a (n + 39) 710 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1))] (⟨(v + 1), 0, 721, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 724, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 733, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 735, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 739, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 710) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 711) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 712) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 713) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 714) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 715) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 716) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 717) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 718) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 719) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 720) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 721) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 722) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 723) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 724) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 725) h rfl rfl rfl ?_
  refine Go.alu (pc := 726) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 727) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 728) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 729) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 730) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 731) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 732) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 733) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - (v + 1) / 2 % 2)), (563, ((v + 1) % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1)), (595, (ind (v % 2 = 1))), (601, (adr (rk k t.1) (8 * (v % 2)))), (609, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 734) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 735) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 736) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 737) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 738) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 739) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v617 =>  ?_
  refine Go.alu (pc := 740) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 741) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 742) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 743) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 744) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 745) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 746) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 747) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 748) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - (v + 1) / 2 % 2)), (563, ((v + 1) % 2)), (564, ((v + 1) % 2)), (565, ((v + 1) / 2 % 2)), (566, ((v + 1) % 2)), (567, ((v + 1) / 2 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 749 m 2 q [(562, (1 - (v + 1) / 2 % 2)), (563, ((v + 1) % 2))] F) :
    Go k d t a (n + 39) 710 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - v / 2 % 2)), (563, (v % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1))] (⟨(v + 1), 0, 721, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 724, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 733, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 735, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 739, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 710) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 711) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 712) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 713) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 714) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 715) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 716) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 717) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 718) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 719) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 720) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 721) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 722) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 723) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 724) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 725) h rfl rfl rfl ?_
  refine Go.alu (pc := 726) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 727) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 728) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 729) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 730) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 731) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 732) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 733) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, (1 - (v + 1) / 2 % 2)), (563, ((v + 1) % 2)), (564, (v % 2)), (565, (v / 2 % 2)), (567, (v / 2 % 2)), (578, ((v % 2) + 1)), (595, (ind (v % 2 = 1))), (601, (adr (rk k t.1) (8 * (v % 2)))), (609, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 734) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 735) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 736) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 737) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 738) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 739) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v617 =>  ?_
  refine Go.alu (pc := 740) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 741) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 742) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 743) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 744) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 745) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 746) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 747) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 748) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(562, (1 - (v + 1) / 2 % 2)), (563, ((v + 1) % 2))]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_e (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {V : Nat} :
    Go k d t a 18 749 m 2 q [(562, (1 - V / 2 % 2)), (563, (V % 2))] (⟨(V + 1), 0, 754, m, .wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 763, m, .wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 749) (ns := [(V % 2), 3]) (w := (8 * (V % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 750) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 751) (ns := [(adr (rk k t.1) 0), (8 * (V % 2))]) (w := (adr (rk k t.1) (8 * (V % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 752) (ns := [(adr (rk k t.1) (8 * (V % 2))), 224]) (w := (adr (rk k t.1) (8 * (V % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 753) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 754) (r := (rk k t.1)) (o := (8 * (V % 2) + 224)) (u := (1 - V / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 755) (ns := [(V % 2), 1]) (w := ((V % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 756) (ns := [((V % 2) + 1), 2]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 757) (ns := [0, ((V % 2) + 1), (ind (V % 2 = 1))]) (w := ((V + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 758) (ns := [1, 0, (ind (V % 2 = 1))]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 759) (ns := [(1 - V / 2 % 2), (ind (V % 2 = 1))]) (w := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 760) (ns := [((V + 1) % 2), 3]) (w := (8 * ((V + 1) % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 761) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 2))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 762) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 2))), 224]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 763) (r := (rk k t.1)) (o := (8 * ((V + 1) % 2) + 224)) (u := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 764) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1781) h rfl rfl) (by omega)

theorem ask_in (h : Setup k d) 
    (cont : Go k d t a n 678 m 2 q [(127, (ln t)), (561, (ind (ln t < 4))), (562, 1), (563, 0), (564, 0), (565, 0), (566, 0), (567, 0)] F) :
    Go k d t a (n + 13) 346 m 2 q [(16, 1), (23, 0), (127, (ln t)), (283, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [1, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 669) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 670) (ns := [(ln t), 4]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 671) (ns := [1, 0, (ind (ln t < 4))]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 672) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 673) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 674) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 675) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 676) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 677) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(127, (ln t)), (561, (ind (ln t < 4))), (562, 1), (563, 0), (564, 0), (565, 0), (566, 0), (567, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmSgl
