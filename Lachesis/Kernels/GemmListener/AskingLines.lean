import Kernels.GemmListener.WalkArith

/-! # The asking warp, line by line

Written by `scripts/asking.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers at the head of a round. -/
abbrev askHead {k : KLaunch} (t : Thread k) (v : Nat) : Regs :=
  [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (587, (v % 2)), (588, (v / 2 % 2))]

/-- The registers behind the last round. -/
abbrev askEnd (V : Nat) : Regs :=
  [(583, (1 - V / 2 % 2)), (584, (V % 2))]

theorem ask_a (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat}
    (cont : Go k d t a n 717 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (596, 0), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (605, 16)] F) :
    Go k d t a (n + 18) 699 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (587, (v % 2)), (588, (v / 2 % 2))] (⟨(v + 1), 0, 704, m, .wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 708, m, .arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 713, m, .wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 714, m, .fence (.restricted (.sharedCluster true)), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 699) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 700) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 701) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 702) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 703) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 704) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 705) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 706) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 707) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 708) (r := 0) (o := (8 * (v % 2) + 320)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v598 =>  ?_
  refine Go.alu (pc := 709) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 710) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 711) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 712) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 713) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 714) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 715) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 716) (ns := [16]) (w := 16) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (596, 0), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (605, 16)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_b1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ln t < 4)
    (cont : ∀ u722 z722 : Nat, Go k d t a n 723 (m + 1) 2 { q with fl := u722 != 0 } [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (610, 0), (611, z722), (612, u722)] F) :
    Go k d t a (n + 6) 717 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (596, 0), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (605, 16)] (⟨(v + 1), 0, 719, m, .arrive (ln t) (ansAt (v % 2)) 16 .release .cta, false⟩ :: ⟨(v + 1), 0, 722, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 717) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.mapaYes (pc := 718) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) h rfl rfl rfl (ind_ne.2 hl) rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arriveYes (pc := 719) (r := (ln t)) (o := (8 * (v % 2) + 208)) (tx := 16) h rfl rfl rfl (ind_ne.2 hl) rfl (by omega) (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v608 =>  ?_
  refine Go.alu (pc := 720) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 721) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 722) h rfl rfl rfl (by omega) rfl fun u722 z722 =>  ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (610, 0), (611, z722), (612, u722)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u722 z722

theorem ask_b0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ¬ln t < 4)
    (cont : ∀ u722 z722 : Nat, Go k d t a n 723 (m + 1) 2 { q with fl := u722 != 0 } [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (610, 0), (611, z722), (612, u722)] F) :
    Go k d t a (n + 6) 717 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (596, 0), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (605, 16)] (⟨(v + 1), 0, 722, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 717) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.past (pc := 718) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.past (pc := 719) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 720) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 721) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 722) h rfl rfl rfl (by omega) rfl fun u722 z722 =>  ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (610, 0), (611, z722), (612, u722)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u722 z722

theorem ask_c1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 731 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1))] F) :
    Go k d t a (n + 8) 723 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (610, 0), (611, z), (612, u)] (⟨(v + 1), 0, 727, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 730, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 723) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 724) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 726) h rfl rfl rfl rfl ?_
  refine Go.fence (pc := 727) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.alu (pc := 728) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 729) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.ask (pc := 730) (s := v % 2) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (dA rfl (by omega) (by omega) (by decide) (by unfold ansAt; omega)) (by omega) ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_c0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 731 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 723 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (600, (8 * (v % 2))), (601, (adr (rk k t.1) (8 * (v % 2)))), (604, (adr (rk k t.1) (8 * (v % 2) + 208))), (610, 0), (611, z), (612, u)] (⟨(v + 1), 0, 727, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 730, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 723) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 724) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 726) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 699 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - (v + 1) / 2 % 2)), (584, ((v + 1) % 2)), (585, ((v + 1) % 2)), (586, ((v + 1) / 2 % 2)), (587, ((v + 1) % 2)), (588, ((v + 1) / 2 % 2))] F) :
    Go k d t a (n + 39) 731 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1))] (⟨(v + 1), 0, 742, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 745, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 754, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 756, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 760, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 731) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 732) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 733) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 734) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 735) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 736) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 737) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 738) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 739) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 740) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 741) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 742) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 743) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 744) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 745) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 746) h rfl rfl rfl ?_
  refine Go.alu (pc := 747) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 748) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 749) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 750) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 751) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 752) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 753) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 754) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - (v + 1) / 2 % 2)), (584, ((v + 1) % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (616, (ind (v % 2 = 1))), (622, (adr (rk k t.1) (8 * (v % 2)))), (630, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 755) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 756) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 757) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 758) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 759) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 760) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v638 =>  ?_
  refine Go.alu (pc := 761) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 762) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 763) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 764) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 765) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 766) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 767) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 768) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 769) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - (v + 1) / 2 % 2)), (584, ((v + 1) % 2)), (585, ((v + 1) % 2)), (586, ((v + 1) / 2 % 2)), (587, ((v + 1) % 2)), (588, ((v + 1) / 2 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 770 m 2 q [(583, (1 - (v + 1) / 2 % 2)), (584, ((v + 1) % 2))] F) :
    Go k d t a (n + 39) 731 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - v / 2 % 2)), (584, (v % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1))] (⟨(v + 1), 0, 742, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 745, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 754, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 756, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 760, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 731) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 732) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 733) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 734) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 735) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 736) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 737) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 738) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 739) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 740) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 741) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 742) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 743) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 744) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 745) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 746) h rfl rfl rfl ?_
  refine Go.alu (pc := 747) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 748) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 749) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 750) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 751) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 752) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 753) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 754) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, (1 - (v + 1) / 2 % 2)), (584, ((v + 1) % 2)), (585, (v % 2)), (586, (v / 2 % 2)), (588, (v / 2 % 2)), (599, ((v % 2) + 1)), (616, (ind (v % 2 = 1))), (622, (adr (rk k t.1) (8 * (v % 2)))), (630, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 755) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 756) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 757) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 758) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 759) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 760) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v638 =>  ?_
  refine Go.alu (pc := 761) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 762) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 763) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 764) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 765) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 766) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 767) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 768) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 769) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(583, (1 - (v + 1) / 2 % 2)), (584, ((v + 1) % 2))]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_e (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {V : Nat} :
    Go k d t a 18 770 m 2 q [(583, (1 - V / 2 % 2)), (584, (V % 2))] (⟨(V + 1), 0, 775, m, .wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 784, m, .wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 770) (ns := [(V % 2), 3]) (w := (8 * (V % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 771) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 772) (ns := [(adr (rk k t.1) 0), (8 * (V % 2))]) (w := (adr (rk k t.1) (8 * (V % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 773) (ns := [(adr (rk k t.1) (8 * (V % 2))), 224]) (w := (adr (rk k t.1) (8 * (V % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 774) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 775) (r := (rk k t.1)) (o := (8 * (V % 2) + 224)) (u := (1 - V / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 776) (ns := [(V % 2), 1]) (w := ((V % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 777) (ns := [((V % 2) + 1), 2]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 778) (ns := [0, ((V % 2) + 1), (ind (V % 2 = 1))]) (w := ((V + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 779) (ns := [1, 0, (ind (V % 2 = 1))]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 780) (ns := [(1 - V / 2 % 2), (ind (V % 2 = 1))]) (w := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 781) (ns := [((V + 1) % 2), 3]) (w := (8 * ((V + 1) % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 782) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 2))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 783) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 2))), 224]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 784) (r := (rk k t.1)) (o := (8 * ((V + 1) % 2) + 224)) (u := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 785) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1950) h rfl rfl) (by omega)

theorem ask_in (h : Setup k d) 
    (cont : Go k d t a n 699 m 2 q [(130, (ln t)), (582, (ind (ln t < 4))), (583, 1), (584, 0), (585, 0), (586, 0), (587, 0), (588, 0)] F) :
    Go k d t a (n + 13) 360 m 2 q [(16, 1), (23, 0), (130, (ln t)), (296, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [1, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 690) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 691) (ns := [(ln t), 4]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 692) (ns := [1, 0, (ind (ln t < 4))]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 693) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 694) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 695) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 696) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 697) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 698) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(130, (ln t)), (582, (ind (ln t < 4))), (583, 1), (584, 0), (585, 0), (586, 0), (587, 0), (588, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmListener
