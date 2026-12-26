import Kernels.MegaMoe.Store

/-! # The matrix unit's signals and the scheduler's first poll have their step -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def commitOk (p : Nat) : Bool := match line p with
  | (g, .commit a m) => g.isNone && Nat.ble 118 p && ((rd (bankAt p) a).any fun t => tryAt p t (fun _ r _ _ v => inSm 8 false r v) || (rngAt (allAt facts (ranges ++ owed) p) p [] t).any fun (i : Iv) => i.le ⟨2, 1024, 1024 + smBytes - 8, 8, 0⟩) && (match m with
    | some m => (rd (bankAt p) m).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any fun (i : Iv) => i.le ⟨0, 1, 3, 1, 0⟩
    | none => false)
  | _ => true
theorem commits_ok : ((List.range len).all commitOk) = true := by decide +kernel

theorem mask_bits : ∀ m < 4, ∀ r ∈ (List.range (m.log2 + 1)).filter m.testBit, r < 2 := by decide
theorem mask_some : ∀ m < 4, 0 < m → (List.range (m.log2 + 1)).filter m.testBit ≠ [] := by decide

namespace World
theorem _root_.Lachesis.MegaMoe.bind_some_ex {α β : Type} {x : Option α} {f : α → Option β} (h : x.isSome) (g : ∀ a, ∃ q, f a = some q) : ∃ q, (x >>= f) = some q := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h
  exact g a
/-- A block's address, asked of rank `r`. -/
theorem mapa_adr (W : World k d C) (t : Thread k) {o r : Nat} (ho : o < smBytes) (hr : r < 2) : (env k d t).mapa (adr t.1 o) r = some (adr (ld t.1 + r) o) := by
  have hsm : smBytes = 205940 := rfl
  have h := W.set.mapa t (c := t.1.val) (x := 1024 + o) (r := r) (by omega) hr
  have e1 : adr t.1 o = t.1.val % 2 * 2 ^ 24 + (1024 + o) := by rw [adr_def, Nat.add_assoc]
  have e2 : adr (ld t.1 + r) o = r * 2 ^ 24 + (1024 + o) := by
    have : (ld t.1.val + r) % 2 = r := by unfold ld; omega
    rw [adr_def, this, Nat.add_assoc]
  rw [e1, e2]; exact h
/-- One CTA's signal is there. -/
theorem signal_some (W : World k d C) (t : Thread k) {o r : Nat} (ho : o + 8 ≤ smBytes) (ho8 : o % 8 = 0) (hr : r < 2) :
    ∃ l, (do guard ((env k d t).locate .cluster 1 (adr t.1 o)).isSome; (env k d t).mapa (adr t.1 o) r : Option Nat) = some (adr (ld t.1 + r) o) ∧ (env k d t).mbar .cluster (adr (ld t.1 + r) o) = some l := by
  have e1 : (env k d t).locate .cluster 1 (adr t.1 o) = some (sm t.1 o) := W.set.both t rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)
  refine ⟨_, ?_, W.set.bytesBoth t (by unfold ld; omega) ho (by decide) ho8 (by decide)⟩
  rw [e1, mapa_adr W t (by omega) hr]; rfl

/-- **Every signal that the matrix unit is to send has its step.** -/
theorem commit_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hgv : Owed W t i) {g : Guard Nat} {a : Src Nat} {m : Option (Src Nat)} (hl : line (W.pc t i) = (g, .commit a m)) :
    Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 commits_ok _ (List.mem_range.2 N.lt)
  change commitOk (W.pc t i) = true at h
  unfold commitOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨rfl, h118⟩, h1⟩, h2⟩ := h
  split at h2
  swap
  · cases h2
  rename_i m
  have hK := known_at hi hp hgv h118
  have hs := starts_ok W t
  have hsm : smBytes = 205940 := rfl
  obtain ⟨ta, a1, a2⟩ := (Option.any_eq_true _ _).1 h1
  obtain ⟨tm, b1, b2⟩ := (Option.any_eq_true _ _).1 h2
  obtain ⟨r, b3, b4⟩ := (Option.any_eq_true _ _).1 b2
  have hm : tm.eval (W.ρ t i) < 4 ∧ 0 < tm.eval (W.ρ t i) := have h := inIv_zero hs (le_ok (hK.at_ hs (by simp) b3) b4) rfl; ⟨Nat.lt_succ_of_le h.2.1, h.1⟩
  obtain ⟨o, ho, ho8, hro⟩ : ∃ o, ta.eval (W.ρ t i) = adr t.1 o ∧ o % 8 = 0 ∧ o + 8 ≤ smBytes := by
    rw [Bool.or_eq_true] at a2
    rcases a2 with a2 | a2
    · obtain ⟨_, a3, -⟩ := tried hi hp (by omega) a2
      obtain ⟨c, o, c1, -, c2, c3, c4, -⟩ := inSm_ok a3
      obtain rfl := c1 rfl
      exact ⟨o, c2, c4, c3⟩
    · obtain ⟨r', a3, a4⟩ := (Option.any_eq_true _ _).1 a2
      obtain ⟨y, e1, e2, e3, e4⟩ := le_ok (hK.at_ hs (by simp) a3) a4
      rw [starts_two] at e1
      have e2 : 1024 ≤ y := e2
      have e3 : y ≤ 1024 + smBytes - 8 := e3
      have e4 : y % 8 = 0 % 8 := e4
      exact ⟨y - 1024, by rw [e1, adr_def]; omega, by omega, by omega⟩
  have va := rd_ok N.win N.lt32 N.on.2 a1
  have vm := rd_ok N.win N.lt32 N.on.2 b1
  rw [ho] at va
  generalize tm.eval (W.ρ t i) = M at vm hm
  obtain ⟨q, hq⟩ : ∃ q, (Instr.commit a (some m)).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
    simp only [Instr.step]
    have vm' : (some m).mapM ((W.st t i).val (env k d t)) = some (some M) := by simp only [Option.mapM_some, vm]; rfl
    have hne : (env k d t).dests .cluster (some M) ≠ [] := fun h0 => mask_some M hm.1 hm.2 (List.map_eq_nil_iff.1 h0)
    refine bind_ex va (bind_ex vm' (bind_ex (ite_eq_left hne) (bind_some_ex (Front.mapM_isSome fun x hx => ?_) fun _ => ⟨_, rfl⟩)))
    obtain ⟨⟨dw, ad⟩, u⟩ := x
    have h3 := List.fst_mem_of_mem_zipIdx hx
    simp only [Env.dests, List.mem_map, Prod.mk.injEq] at h3
    obtain ⟨r, hr, rfl, rfl⟩ := h3
    obtain ⟨l, e1, e2⟩ := signal_some W t hro ho8 (mask_bits M hm.1 r hr)
    simp only [Option.bind_eq_bind, Option.pure_def] at e1 ⊢
    rw [e1, Option.bind_some, e2]; rfl
  exact N.takes (N.valid_of hl hq)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.commit_valid
