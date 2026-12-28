import Kernels.TopK.N4

/-! # The step that ends in the counts sent round -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit [Behind] in
theorem own_wd {r o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : O6 k d h hρ r l := by
  obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact .inl ⟨_, by omega, rfl⟩
/-- What the last step writes held bytes. -/
theorem Grp.last {L : Nat} {M : Mem} (hM : Grp k d h hρ L M) (l : Loc) (hl : (∃ r < 8, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0) ∨ Mine k ρ l) : (M l).plain := by
  rcases hl with ⟨r, hr, hl⟩ | hl
  · have hne {nm : String} (hnm : srVar.name ≠ nm) {l : Loc} (hl : l ∈ wv (blk h hρ r) nm 0) : (M l).plain := by
      obtain ⟨_, _, rfl⟩ := wv_mem.1 hl
      exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o _ e => hnm (by simp only [sr, Loc.byte.injEq] at e; exact e.1.symm)
    have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn
    rcases hl with hl | hl
    · exact hne (fun e => nn.2.1.2.2.2.2.2.2.2.1 e.symm) hl
    · exact hne (fun e => nn.2.2.1.2.2.2.2.2.2.1 e.symm) hl
  · exact hM.mine l hl
/-- The blocks' memories put together, when each has sent its counts. -/
theorem sn_en {L pv rm : Nat} {M' : Mem} {Ms : Nat → Mem} (hS : ∀ r < 8, Sn k d h hρ L r pv rm (Ms r)) (h1 : ∀ r < 8, ∀ l, O6 k d h hρ r l → M' l = Ms r l) (hp : ∀ l, (∃ r < 8, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0) ∨ Mine k ρ l → (M' l).plain) : En k d h hρ L pv rm M' := by
  have own {r o v : Nat} (hr : r < 8) (ho : 32 ≤ o) (hv : Holds4 (Ms r) (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := fun j hj => by rw [h1 r hr _ (.inl ⟨_, by omega, rfl⟩)]; exact hv j hj
  refine ⟨fun r hr => ?_, fun r hr j hj i hi => ?_, hp⟩
  · have hp := (hS r hr).pk
    exact ⟨own hr (by omega) hp.na, own hr (by omega) hp.ne, hp.chosen.keep fun _ _ _ => own hr (by omega), hp.tied.keep fun _ _ _ => own hr (by omega)⟩
  · rw [h1 j hj _ (.inr ⟨r, hr, wv_mem.2 ⟨i, hi, rfl⟩⟩)]; exact (hS j hj).cn r hr i hi
omit h hρ in
omit [Behind] in
/-- What held bytes holds bytes after the step. -/
theorem glued {O : Nat → Loc → Prop} {M M' : Mem} {Ms : Nat → Mem} (h1 : ∀ r < 8, ∀ l, O r l → (M' l).plain ∧ M' l = Ms r l) (h2 : ∀ l, (∀ r < 8, ¬O r l) → (M l).plain → M' l = M l) {l : Loc} (hp : (M l).plain) : (M' l).plain := by
  by_cases hx : ∃ r < 8, O r l
  · obtain ⟨r, hr, hx⟩ := hx; exact (h1 r hr l hx).1
  · rw [h2 l (fun r hr h => hx ⟨r, hr, h⟩) hp]; exact hp

/-- **SINGLE1's step where the pivot's part holds one key.** -/
theorem same_row {L F B N n rm : Nat} {lo hi : Nat → Nat} {a : Nat → Nat → SgA} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 4 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : Grp k d h hρ L M)
    (hlo : ∀ r < 8, ∀ j < 8, Holds4 M (blk h hρ r) (148352 + 4 * j) (lo j)) (hhi : ∀ r < 8, ∀ j < 8, Holds4 M (blk h hρ r) (148384 + 4 * j) (hi j)) (hlt : ∀ j < 8, lo j < 2 ^ 32 ∧ hi j < 2 ^ 32) (heq : m8 min lo = m8 max hi)
    (ha : ∀ r < 8, ∀ q < 1024, (a r q).s = st L r ∧ (a r q).n = ln L r ∧ (a r q).ab = rm ∧ (a r q).g = sg L r ∧ (a r q).pb = 0 ∧ (a r q).i = 0) (hrm : rm ≤ 2048) (htot : pre (nA k d ρ L (m8 min lo)) 8 ≤ 2047)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = sg0 k d h hρ r F q (a r q))
    (next : ∀ M' Ts', En k d h hρ L (m8 min lo) rm M' → (∀ r < 8, ∀ q < 1024, Ts' r q = ((T12662 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L (m8 min lo) r) (tE k d ρ L (m8 min lo) rm r)).next []).next []) → Row h hρ (N + 3) (B + 348) false n M' Ts') :
    Row h hρ (N + 3) (B + 348) false (n + 1) M Ts := by
  refine own_row h hρ (fun r M' T' => Sn k d h hρ L r (m8 min lo) rm M' ∧ ∀ q < 1024, T' q = T12662 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L (m8 min lo) r) (tE k d ρ L (m8 min lo) rm r)) hM hst (fun r hr => ?_) (fun r hr M' T' hF => ⟨5816, fun q hq => by rw [hF.2 q hq]; exact arrY⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · refine Cta.same h hρ (a := a r) (B := B) (N := N) hF hr hL2 (fun j hj => ⟨hlo r hr j hj, (hlt j hj).1⟩) (fun j hj => ⟨hhi r hr j hj, (hlt j hj).2⟩) heq (ha r hr) hrm (hM.s3 h hρ hr) ?_ (hM.o6 h hρ hr) (fun o ho => ⟨.inl ⟨o, ho, rfl⟩, rd6_sr h hρ hr o⟩) (fun R hR l hl => .inr ⟨R, hR, hl⟩) (hT r hr) fun M' T' hp _ hS hT' => ⟨hp, hS, hT'⟩
    have : nA k d ρ L (m8 min lo) r ≤ pre (nA k d ρ L (m8 min lo)) 8 := by have h1 := pre_succ (f := nA k d ρ L (m8 min lo)) (n := r); have := pre_mono (f := nA k d ρ L (m8 min lo)) (show r + 1 ≤ 8 by omega); omega
    exact Nat.le_trans this htot
  · exact next M' Ts'' (sn_en h hρ (fun r hr => (hFn r hr).1) (fun r hr l hl => (h1 r hr l hl).2) fun l hl => glued h1 h2 (hM.last h hρ l hl)) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2 q hq]

/-- **SINGLE1's step where it holds more**: nothing is stored; on to the sum of the first round's counts. -/
theorem differ_row {L F B N n : Nat} {lo hi : Nat → Nat} {a : Nat → Nat → SgA} (hp0 : ∀ r < 8, ∀ q < 1024, (a r q).pb = 0 ∧ (a r q).i = 0) {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 1 ≤ F) (hM : Grp k d h hρ L M)
    (hlo : ∀ r < 8, ∀ j < 8, Holds4 M (blk h hρ r) (148352 + 4 * j) (lo j)) (hhi : ∀ r < 8, ∀ j < 8, Holds4 M (blk h hρ r) (148384 + 4 * j) (hi j)) (hlt : ∀ j < 8, lo j < 2 ^ 32 ∧ hi j < 2 ^ 32) (hne : m8 min lo ≠ m8 max hi)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = sg0 k d h hρ r F q (a r q))
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ l, (M l).plain → M' l = M l) → (∀ r < 8, ∀ q < 1024, Ts' r q = (((rsA (tb h hρ r q) ((a r q).rs r q) 0 (a r q).p (a r q).rm 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) ((a r q).rs r q).nl).next []).next []).next []) → Row h hρ (N + 2) (B + 20) false n M' Ts') :
    Row h hρ (N + 2) (B + 20) false (n + 1) M Ts := by
  refine own_row h hρ (fun r M' T' => (∀ l, M' l = M l) ∧ ∀ q < 1024, T' q = (rsA (tb h hρ r q) ((a r q).rs r q) 0 (a r q).p (a r q).rm 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) ((a r q).rs r q).nl).next []) hM hst (fun r hr => ?_) (fun r hr M' T' hF => ⟨7785, fun q hq => by rw [hF.2 q hq]; exact rs_arr⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · exact Cta.differ h hρ (a := a r) (B := B) (N := N) (hp0 r hr) hr hF (fun j hj => ⟨hlo r hr j hj, (hlt j hj).1⟩) (fun j hj => ⟨hhi r hr j hj, (hlt j hj).2⟩) hne (hM.o6 h hρ hr) (fun o _ => rd6_sr h hρ hr o) (hT r hr) fun M' T' hs hT' => ⟨fun l hl => by rw [hs l]; exact hM.o6 h hρ hr l hl, hs, hT'⟩
  · have key (l : Loc) (hl : (M l).plain) : M' l = M l := by
      by_cases hx : ∃ r < 8, O6 k d h hρ r l
      · obtain ⟨r, hr, hx⟩ := hx; rw [(h1 r hr l hx).2, (hFn r hr).1 l]
      · exact h2 l (fun r hr h => hx ⟨r, hr, h⟩) hl
    refine next M' Ts'' ⟨fun l hl => ?_, fun R hR l hl ho => ?_, fun R hR p hp j hj => ?_, fun l hl => ?_⟩ key fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2 q hq]
    · have hb := mem0_plain h hl
      rw [key l (by rw [hM.given l hl]; exact hb), hM.given l hl]
    · have := hM.plain R hR l hl ho; rw [key l this]; exact this
    · have e := hM.score R hR p hp j hj; rw [key _ (by rw [e]; trivial)]; exact e
    · have := hM.mine l hl; rw [key l this]; exact this
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.differ_row
#print axioms Lachesis.TopK.same_row
