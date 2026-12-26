import Kernels.Gemm.WalkArith

/-! # The asking warp, line by line

Written by `scripts/asking.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers at the head of a round. -/
abbrev askHead {k : KLaunch} (t : Thread k) (v : Nat) : Regs :=
  [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (623, (v % 2)), (624, (v / 2 % 2))]

/-- The registers behind the last round. -/
abbrev askEnd (V : Nat) : Regs :=
  [(619, (1 - V / 2 % 2)), (620, (V % 2))]

theorem ask_a (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat}
    (cont : Go k d t a n 756 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (641, 16)] F) :
    Go k d t a (n + 18) 738 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (623, (v % 2)), (624, (v / 2 % 2))] (⟨(v + 1), 0, 743, m, .wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 747, m, .arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 752, m, .wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 753, m, .fence (.restricted (.sharedCluster true)), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 738) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 739) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 740) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 741) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 742) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 743) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 744) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 745) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 746) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 747) (r := 0) (o := (8 * (v % 2) + 320)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v634 =>  ?_
  refine Go.alu (pc := 748) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 749) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 750) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 751) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 752) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 753) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 754) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 755) (ns := [16]) (w := 16) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (641, 16)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_b1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ln t < 4)
    (cont : ∀ u761 z761 : Nat, Go k d t a n 762 (m + 1) 2 { q with fl := u761 != 0 } [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (647, z761), (648, u761)] F) :
    Go k d t a (n + 6) 756 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (641, 16)] (⟨(v + 1), 0, 758, m, .arrive (ln t) (ansAt (v % 2)) 16 .release .cta, false⟩ :: ⟨(v + 1), 0, 761, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 756) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.mapaYes (pc := 757) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) h rfl rfl rfl (ind_ne.2 hl) rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arriveYes (pc := 758) (r := (ln t)) (o := (8 * (v % 2) + 208)) (tx := 16) h rfl rfl rfl (ind_ne.2 hl) rfl (by omega) (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v644 =>  ?_
  refine Go.alu (pc := 759) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 760) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 761) h rfl rfl rfl (by omega) rfl fun u761 z761 =>  ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (647, z761), (648, u761)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u761 z761

theorem ask_b0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ¬ln t < 4)
    (cont : ∀ u761 z761 : Nat, Go k d t a n 762 (m + 1) 2 { q with fl := u761 != 0 } [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (647, z761), (648, u761)] F) :
    Go k d t a (n + 6) 756 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (641, 16)] (⟨(v + 1), 0, 761, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 756) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.past (pc := 757) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.past (pc := 758) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 759) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 760) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 761) h rfl rfl rfl (by omega) rfl fun u761 z761 =>  ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (647, z761), (648, u761)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u761 z761

theorem ask_c1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 770 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1))] F) :
    Go k d t a (n + 8) 762 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (647, z), (648, u)] (⟨(v + 1), 0, 766, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 769, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 762) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 763) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 764) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 765) h rfl rfl rfl rfl ?_
  refine Go.fence (pc := 766) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.alu (pc := 767) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 768) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.ask (pc := 769) (s := v % 2) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (dA rfl (by omega) (by omega) (by decide) (by unfold ansAt; omega)) (by omega) ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_c0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 770 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 762 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (632, 0), (635, ((v % 2) + 1)), (636, (8 * (v % 2))), (637, (adr (rk k t.1) (8 * (v % 2)))), (640, (adr (rk k t.1) (8 * (v % 2) + 208))), (647, z), (648, u)] (⟨(v + 1), 0, 766, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 769, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 762) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 763) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 764) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 765) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 738 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - (v + 1) / 2 % 2)), (620, ((v + 1) % 2)), (621, ((v + 1) % 2)), (622, ((v + 1) / 2 % 2)), (623, ((v + 1) % 2)), (624, ((v + 1) / 2 % 2))] F) :
    Go k d t a (n + 39) 770 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1))] (⟨(v + 1), 0, 781, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 784, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 793, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 795, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 799, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 770) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 771) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 772) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 773) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 774) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 775) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 776) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 777) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 778) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 779) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 780) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 781) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 782) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 783) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 784) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 785) h rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 787) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 788) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 789) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 790) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 791) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 792) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 793) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - (v + 1) / 2 % 2)), (620, ((v + 1) % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1)), (652, (ind (v % 2 = 1))), (658, (adr (rk k t.1) (8 * (v % 2)))), (666, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 794) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 795) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 796) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 797) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 798) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 799) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v674 =>  ?_
  refine Go.alu (pc := 800) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 801) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 802) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 803) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 804) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 805) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 806) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 807) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 808) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - (v + 1) / 2 % 2)), (620, ((v + 1) % 2)), (621, ((v + 1) % 2)), (622, ((v + 1) / 2 % 2)), (623, ((v + 1) % 2)), (624, ((v + 1) / 2 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 809 m 2 q [(619, (1 - (v + 1) / 2 % 2)), (620, ((v + 1) % 2))] F) :
    Go k d t a (n + 39) 770 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - v / 2 % 2)), (620, (v % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1))] (⟨(v + 1), 0, 781, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 784, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 793, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 795, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 799, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 770) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 771) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 772) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 773) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 774) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 775) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 776) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 777) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 778) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 779) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 780) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 781) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 782) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 783) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 784) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 785) h rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 787) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 788) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 789) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 790) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 791) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 792) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 793) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, (1 - (v + 1) / 2 % 2)), (620, ((v + 1) % 2)), (621, (v % 2)), (622, (v / 2 % 2)), (624, (v / 2 % 2)), (635, ((v % 2) + 1)), (652, (ind (v % 2 = 1))), (658, (adr (rk k t.1) (8 * (v % 2)))), (666, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 794) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 795) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 796) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 797) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 798) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 799) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v674 =>  ?_
  refine Go.alu (pc := 800) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 801) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 802) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 803) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 804) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 805) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 806) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 807) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 808) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(619, (1 - (v + 1) / 2 % 2)), (620, ((v + 1) % 2))]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_e (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {V : Nat} :
    Go k d t a 18 809 m 2 q [(619, (1 - V / 2 % 2)), (620, (V % 2))] (⟨(V + 1), 0, 814, m, .wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 823, m, .wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 809) (ns := [(V % 2), 3]) (w := (8 * (V % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 810) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 811) (ns := [(adr (rk k t.1) 0), (8 * (V % 2))]) (w := (adr (rk k t.1) (8 * (V % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 812) (ns := [(adr (rk k t.1) (8 * (V % 2))), 224]) (w := (adr (rk k t.1) (8 * (V % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 813) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 814) (r := (rk k t.1)) (o := (8 * (V % 2) + 224)) (u := (1 - V / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 815) (ns := [(V % 2), 1]) (w := ((V % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 816) (ns := [((V % 2) + 1), 2]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [0, ((V % 2) + 1), (ind (V % 2 = 1))]) (w := ((V + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 818) (ns := [1, 0, (ind (V % 2 = 1))]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 819) (ns := [(1 - V / 2 % 2), (ind (V % 2 = 1))]) (w := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 820) (ns := [((V + 1) % 2), 3]) (w := (8 * ((V + 1) % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 821) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 2))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 822) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 2))), 224]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 823) (r := (rk k t.1)) (o := (8 * ((V + 1) % 2) + 224)) (u := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 824) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1874) h rfl rfl) (by omega)

theorem ask_in (h : Setup k d) 
    (cont : Go k d t a n 738 m 2 q [(132, (ln t)), (618, (ind (ln t < 4))), (619, 1), (620, 0), (621, 0), (622, 0), (623, 0), (624, 0)] F) :
    Go k d t a (n + 13) 381 m 2 q [(16, 1), (23, 0), (132, (ln t)), (318, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.taken (pc := 381) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [1, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 729) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 730) (ns := [(ln t), 4]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 731) (ns := [1, 0, (ind (ln t < 4))]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 732) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 733) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 734) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 735) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 736) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 737) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(132, (ln t)), (618, (ind (ln t < 4))), (619, 1), (620, 0), (621, 0), (622, 0), (623, 0), (624, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.Gemm
