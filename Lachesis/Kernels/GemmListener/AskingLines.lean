import Kernels.GemmListener.WalkArith

/-! # The asking warp, line by line

Written by `scripts/asking.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers at the head of a round. -/
abbrev askHead {k : KLaunch} (t : Thread k) (v : Nat) : Regs :=
  [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (614, (v % 2)), (615, (v / 2 % 2))]

/-- The registers behind the last round. -/
abbrev askEnd (V : Nat) : Regs :=
  [(610, (1 - V / 2 % 2)), (611, (V % 2))]

theorem ask_a (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat}
    (cont : Go k d t a n 744 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (623, 0), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (632, 16)] F) :
    Go k d t a (n + 18) 726 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (614, (v % 2)), (615, (v / 2 % 2))] (⟨(v + 1), 0, 731, m, .wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 735, m, .arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 740, m, .wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 741, m, .fence (.restricted (.sharedCluster true)), false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 726) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 727) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 728) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 729) (ns := [(adr (rk k t.1) (8 * (v % 2))), 304]) (w := (adr (rk k t.1) (8 * (v % 2) + 304))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 730) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 731) (r := (rk k t.1)) (o := (8 * (v % 2) + 304)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 732) (ns := [(adr (rk k t.1) (8 * (v % 2))), 320]) (w := (adr (rk k t.1) (8 * (v % 2) + 320))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 733) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 734) (r := (rk k t.1)) (o := (8 * (v % 2) + 320)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 735) (r := 0) (o := (8 * (v % 2) + 320)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v625 =>  ?_
  refine Go.alu (pc := 736) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 737) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 738) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 739) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 740) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) (u := (1 - v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 741) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 742) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 743) (ns := [16]) (w := 16) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (623, 0), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (632, 16)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_b1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ln t < 4)
    (cont : ∀ u749 z749 : Nat, Go k d t a n 750 (m + 1) 2 { q with fl := u749 != 0 } [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (637, 0), (638, z749), (639, u749)] F) :
    Go k d t a (n + 6) 744 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (623, 0), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (632, 16)] (⟨(v + 1), 0, 746, m, .arrive (ln t) (ansAt (v % 2)) 16 .release .cta, false⟩ :: ⟨(v + 1), 0, 749, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 744) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.mapaYes (pc := 745) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) h rfl rfl rfl (ind_ne.2 hl) rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arriveYes (pc := 746) (r := (ln t)) (o := (8 * (v % 2) + 208)) (tx := 16) h rfl rfl rfl (ind_ne.2 hl) rfl (by omega) (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v635 =>  ?_
  refine Go.alu (pc := 747) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 748) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 749) h rfl rfl rfl (by omega) rfl fun u749 z749 =>  ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (637, 0), (638, z749), (639, u749)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u749 z749

theorem ask_b0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hl : ¬ln t < 4)
    (cont : ∀ u749 z749 : Nat, Go k d t a n 750 (m + 1) 2 { q with fl := u749 != 0 } [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (637, 0), (638, z749), (639, u749)] F) :
    Go k d t a (n + 6) 744 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (623, 0), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (632, 16)] (⟨(v + 1), 0, 749, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 744) (ns := [(ind (ln t < 4)), 1]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.past (pc := 745) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.past (pc := 746) h rfl rfl rfl (ind_zero hl) ?_
  refine Go.alu (pc := 747) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 748) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 749) h rfl rfl rfl (by omega) rfl fun u749 z749 =>  ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (637, 0), (638, z749), (639, u749)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u749 z749

theorem ask_c1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 758 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1))] F) :
    Go k d t a (n + 8) 750 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (637, 0), (638, z), (639, u)] (⟨(v + 1), 0, 754, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 757, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 750) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 751) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 752) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 753) h rfl rfl rfl rfl ?_
  refine Go.fence (pc := 754) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.alu (pc := 755) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 756) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.ask (pc := 757) (s := v % 2) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (dA rfl (by omega) (by omega) (by decide) (by unfold ansAt; omega)) (by omega) ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_c0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v z u : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 758 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 750 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (627, (8 * (v % 2))), (628, (adr (rk k t.1) (8 * (v % 2)))), (631, (adr (rk k t.1) (8 * (v % 2) + 208))), (637, 0), (638, z), (639, u)] (⟨(v + 1), 0, 754, m, .fence (.thread .release .cta), true⟩ :: ⟨(v + 1), 0, 757, m, .ask (v % 2), true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 750) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 751) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 752) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 753) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d1 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 726 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - (v + 1) / 2 % 2)), (611, ((v + 1) % 2)), (612, ((v + 1) % 2)), (613, ((v + 1) / 2 % 2)), (614, ((v + 1) % 2)), (615, ((v + 1) / 2 % 2))] F) :
    Go k d t a (n + 39) 758 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1))] (⟨(v + 1), 0, 769, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 772, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 781, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 783, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 787, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 758) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 759) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 760) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 761) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 762) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 763) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 764) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 765) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 766) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 767) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 768) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 769) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 770) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 771) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 772) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 773) h rfl rfl rfl ?_
  refine Go.alu (pc := 774) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 775) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 776) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 777) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 778) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 779) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 780) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 781) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - (v + 1) / 2 % 2)), (611, ((v + 1) % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (643, (ind (v % 2 = 1))), (649, (adr (rk k t.1) (8 * (v % 2)))), (657, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 782) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 783) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 784) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 785) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 786) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 787) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v665 =>  ?_
  refine Go.alu (pc := 788) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 789) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 791) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 792) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 793) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 794) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 795) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 796) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - (v + 1) / 2 % 2)), (611, ((v + 1) % 2)), (612, ((v + 1) % 2)), (613, ((v + 1) / 2 % 2)), (614, ((v + 1) % 2)), (615, ((v + 1) / 2 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_d0 (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 797 m 2 q [(610, (1 - (v + 1) / 2 % 2)), (611, ((v + 1) % 2))] F) :
    Go k d t a (n + 39) 758 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - v / 2 % 2)), (611, (v % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1))] (⟨(v + 1), 0, 769, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 772, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 781, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 783, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 787, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 758) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 759) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 760) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 761) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 762) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 763) (ns := [(1 - v / 2 % 2), (ind (v % 2 = 1))]) (w := (1 - (v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 764) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 765) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 766) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 767) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 768) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 769) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 770) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 771) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 772) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 773) h rfl rfl rfl ?_
  refine Go.alu (pc := 774) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 775) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 776) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 777) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 778) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 779) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 780) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 781) h rfl rfl rfl (by omega) nofun ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, (1 - (v + 1) / 2 % 2)), (611, ((v + 1) % 2)), (612, (v % 2)), (613, (v / 2 % 2)), (615, (v / 2 % 2)), (626, ((v % 2) + 1)), (643, (ind (v % 2 = 1))), (649, (adr (rk k t.1) (8 * (v % 2)))), (657, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 782) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 783) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 784) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 785) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 786) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 787) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v665 =>  ?_
  refine Go.alu (pc := 788) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 789) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 791) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 792) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 793) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 794) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 795) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 796) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(610, (1 - (v + 1) / 2 % 2)), (611, ((v + 1) % 2))]) ⟨rfl, rfl, trivial⟩ ?_
  exact cont

theorem ask_e (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {V : Nat} :
    Go k d t a 18 797 m 2 q [(610, (1 - V / 2 % 2)), (611, (V % 2))] (⟨(V + 1), 0, 802, m, .wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta, false⟩ :: ⟨(V + 1), 0, 811, m, .wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 797) (ns := [(V % 2), 3]) (w := (8 * (V % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 798) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 799) (ns := [(adr (rk k t.1) 0), (8 * (V % 2))]) (w := (adr (rk k t.1) (8 * (V % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 800) (ns := [(adr (rk k t.1) (8 * (V % 2))), 224]) (w := (adr (rk k t.1) (8 * (V % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 801) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 802) (r := (rk k t.1)) (o := (8 * (V % 2) + 224)) (u := (1 - V / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 803) (ns := [(V % 2), 1]) (w := ((V % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 804) (ns := [((V % 2) + 1), 2]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 805) (ns := [0, ((V % 2) + 1), (ind (V % 2 = 1))]) (w := ((V + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 806) (ns := [1, 0, (ind (V % 2 = 1))]) (w := (ind (V % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 807) (ns := [(1 - V / 2 % 2), (ind (V % 2 = 1))]) (w := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 808) (ns := [((V + 1) % 2), 3]) (w := (8 * ((V + 1) % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 809) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 2))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 810) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 2))), 224]) (w := (adr (rk k t.1) (8 * ((V + 1) % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 811) (r := (rk k t.1)) (o := (8 * ((V + 1) % 2) + 224)) (u := (1 - (V + 1) / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 812) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)

theorem ask_in (h : Setup k d) 
    (cont : Go k d t a n 726 m 2 q [(133, (ln t)), (609, (ind (ln t < 4))), (610, 1), (611, 0), (612, 0), (613, 0), (614, 0), (615, 0)] F) :
    Go k d t a (n + 13) 363 m 2 q [(16, 1), (23, 0), (133, (ln t)), (299, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [1, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 717) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 718) (ns := [(ln t), 4]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 719) (ns := [1, 0, (ind (ln t < 4))]) (w := (ind (ln t < 4))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 720) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 721) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 722) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 723) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 724) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 725) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(133, (ln t)), (609, (ind (ln t < 4))), (610, 1), (611, 0), (612, 0), (613, 0), (614, 0), (615, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.GemmListener
