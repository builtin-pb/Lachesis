import Kernels.MegaMoeEightGpus.OthersG
import Kernels.MegaMoeEightGpus.Told10

/-! # Every rank announces

Where a kernel has stopped, every block has told its count of every expert; the last to do so has gone on, stored the rank's count at the expert's rank and added it to the sum there. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j n : Nat} {a : Access Loc Empty .thread}

/-- The ways that a thread of the first 128 does not go between barrier 0's meetings. -/
def low3 : List (Nat × Nat) := [(322, 437), (364, 437), (401, 437)]
/-- How often such a thread has been at the add of a round, by line; and, where the test sends it on, at the store and at the announcement. -/
def turnTab (K : Nat) : List (Nat × Nat × Int) × List (Nat × Nat × Int) × List (Nat × Nat × Int) := match K with
  | 0 => ([(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 333, 0), (333, 441, 1)], [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 356, 0), (356, 441, 1)], [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 363, 0), (363, 441, 1)])
  | 1 => ([(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 369, 0), (369, 441, 1)], [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 393, 0), (393, 441, 1)], [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 400, 0), (400, 441, 1)])
  | _ => ([(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 406, 0), (406, 441, 1)], [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 430, 0), (430, 441, 1)], [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 437, 0), (437, 441, 1)])
theorem turn_tabs : ∀ x ∈ turns3, tabX 255 low3 (turnTab x.K).1 [(x.ad, 1)] = true ∧ tabX 255 ((x.br, x.tg) :: low3) (turnTab x.K).2.1 [(x.pu, 1)] = true ∧ tabX 255 ((x.br, x.tg) :: low3) (turnTab x.K).2.2 [(x.re, 1)] = true ∧
    tab (turnTab x.K).1 440 = some 1 ∧ tab (turnTab x.K).2.1 440 = some 1 ∧ tab (turnTab x.K).2.2 440 = some 1 := by decide +kernel
theorem low3_tests : ∀ y ∈ [(322, 213, 383), (364, 249, 255), (401, 280, 127)], line y.1 = (some (y.2.1, true), .bra 437) ∧ look (bankAt y.1) y.2.1 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit y.2.2)) := by decide +kernel
theorem turn_tg : ∀ x ∈ turns3, x.tg ≠ x.br + 1 ∧ x.ad < x.br ∧ headOf x.br ≤ x.ad ∧ x.br < 437 := by decide +kernel

namespace World
theorem shun_low (hw : t.2.val < 128) : W.Shuns t low3 := fun y hy => by
  have key : ∀ z ∈ [(322, 213, 383), (364, 249, 255), (401, 280, 127)], ∀ i < (W.runs t).length, W.Past t i → W.pc t i = z.1 → W.pc t (i + 1) = 437 → False := fun z hz => by
    refine shun_br (low3_tests z hz).1 (low3_tests z hz).2 (fun i h1 h2 h3 => ?_) (by revert hz; revert z; decide)
    have h4 : W.ρ t i 1 = t.2.val := (tid_num h1.le).1
    have h5 : 127 ≤ z.2.2 ∧ z.2.2 < 2 ^ 32 := (by decide : ∀ z ∈ [(322, 213, 383), (364, 249, 255), (401, 280, 127)], 127 ≤ z.2.2 ∧ z.2.2 < 2 ^ 32) z hz
    simp only [Term.eval, op_mov, op_gt, h4]; rw [ite_eq_right (by omega)]
  simp only [low3, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  exacts [key _ (.head _), key _ (.tail _ (.head _)), key _ (.tail _ (.tail _ (.head _)))]

variable (S : W.Stopped) (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include S U B Kn

/-- **Each block has told each expert's count.** -/
theorem all_tell {c e : Nat} (hc : c < 148) (he : e < 384) : ∃ a, Tells W e a ∧ (W.H.ctaOf a).2 = c := by
  obtain ⟨x, hx, hK⟩ := turn_for he
  obtain ⟨u, h1, h2, h3⟩ := W.thread c (e % 128 / 32) (e % 32) hc (by omega) (by omega)
  have hu : u.2.val = e % 128 := by rw [← tid_def]; omega
  have hof : x.of u = e := by unfold Turn3.of; omega
  obtain ⟨i, g1, g2, g3, -, -⟩ := come_310 S (t := u) (by omega)
  have h4 := cnt_at (a := 1) (turn_tabs x hx).1 (mask_low (by omega)) (shun_low (by omega)) g1 g2 (by rw [g3]; exact (turn_tabs x hx).2.2.2.1)
  obtain ⟨j, k1, k2, -⟩ := (W.way u).nth (show 0 < cnt (W.st u) x.ad i by omega)
  have hj : j < (W.runs u).length := by omega
  obtain ⟨_, _, k3, -⟩ := at_tell Kn hx hj (g2.mono k1.le) k2
  obtain ⟨a, ha⟩ := there hj (g2 _ k1) k3
  exact ⟨a, hof ▸ tells_at Kn hx ha k2, congrArg Prod.snd (cta_own ha) |>.trans h1⟩

/-- **Each expert's count is stored at its rank and announced there.** -/
theorem announced_there {d : Fin 8} {e : Fin 48} : (∃ a, W.X.ranks.announce k.j W.me d e a) ∧ ∃ a, (W.X.letters (Run.counts C)).put (d, e, W.me) k.j a := by
  classical
  obtain ⟨E, hE⟩ : ∃ E, E = 48 * d.val + e.val := ⟨_, rfl⟩
  have he : E < 384 := by have := d.isLt; have := e.isLt; omega
  choose f hf hfc using fun c : Fin 148 => all_tell S U B Kn c.isLt he
  have hcard : 148 ≤ (tellers W E).card := by
    have h1 : Finset.univ.image f ⊆ tellers W E := fun a ha => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha; exact mem_tellers.2 (hf c)
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ fun c c' h => Fin.ext (by rw [← hfc c, ← hfc c', h]), Finset.card_univ, Fintype.card_fin] at h2
  -- the last to tell
  obtain ⟨a, ha, hmax⟩ := (tellers W E).exists_max_image (fun a => ((tellers W E).filter (W.H.co · a)).card) (Finset.card_pos.1 (by omega))
  have hA := mem_tellers.1 ha
  have hall : ∀ b ∈ tellers W E, b ≠ a → W.H.co b a := fun b hb hne => by
    have hB := mem_tellers.1 hb
    obtain ⟨l, hl⟩ : ∃ l, l ∈ exw k E := List.exists_mem_of_ne_nil _ (word_ne (by decide))
    refine (W.ha.wf.co_total b a hB.facts.2.2.1 hA.facts.2.2.1 ⟨l, by unfold Exec.In; rwa [hB.facts.2.2.2.1], by unfold Exec.In; rwa [hA.facts.2.2.2.1]⟩ hne).resolve_right fun hc => ?_
    have h1 : insert a ((tellers W E).filter (W.H.co · a)) ⊆ (tellers W E).filter (W.H.co · b) := fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_filter.2 ⟨ha, hc⟩
      · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨x1, W.ha.wf.co_trans _ _ _ x2 hc ⟨l, by unfold Exec.In; rwa [(mem_tellers.1 x1).facts.2.2.2.1], by unfold Exec.In; rwa [hB.facts.2.2.2.1]⟩⟩
    have h2 := Finset.card_le_card h1
    have h3 : a ∉ (tellers W E).filter (W.H.co · a) := fun h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
    rw [Finset.card_insert_of_notMem h3] at h2
    have := hmax b hb
    omega
  obtain ⟨x, hx, t, i, g1, g2, g3, g4, g5, -, hi, hp, -⟩ := hA.lane
  -- its lane has read 147 in the upper half
  have key : ∀ {j : Nat}, j < (W.runs t).length → W.Past t j → W.pc t j = x.br → W.ρ t j (ans x.ad 0) / 2 ^ 32 = 147 ∧ W.ρ t j (ans x.ad 0) < 2 ^ 64 := fun {j} h1 h2 h3 => by
    obtain ⟨q1, q2, q3, -⟩ := turn_tg x hx
    obtain ⟨b, n, b1, b2, b3, b4, b5, -⟩ := read_held U B Kn hx h1 h2 h3 (turn_heads x hx).1 q2
    obtain rfl : b = a := tells_inj Kn (g2 ▸ b1) hA (b2.trans g3.symm)
    obtain ⟨F, f1, -, f2, -⟩ := told_base U B Kn hA b3
    have hF : F = (tellers W E).erase b := by
      ext y
      rw [f1, Finset.mem_erase, mem_tellers]
      exact ⟨fun ⟨y1, y2⟩ => ⟨fun h => by subst h; exact W.ha.wf.co_irrefl _ y2, y1⟩, fun ⟨y1, y2⟩ => ⟨y2, hall y (mem_tellers.2 y2) y1⟩⟩
    have hle : (tellers W E).card ≤ 148 := by
      have h1 : (tellers W E).image (fun b => (W.H.ctaOf b).2) ⊆ Finset.range 148 := fun c hc => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
        exact Finset.mem_range.2 (mem_tellers.1 hy).facts.2.2.2.2.1
      have h2 := Finset.card_le_card h1
      rwa [Finset.card_image_of_injOn fun y hy z hz h => tells_inj Kn (mem_tellers.1 (Finset.mem_coe.1 hy)) (mem_tellers.1 (Finset.mem_coe.1 hz)) h, Finset.card_range] at h2
    rw [hF, Finset.card_erase_of_mem ha] at f2
    rw [b5]
    exact ⟨by omega, b4⟩
  have shun : W.Shuns t ((x.br, x.tg) :: low3) := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · refine shun_br (turn_lines2 x hx).1 (turn_terms x hx).2.2.2.1 (fun j h1 h2 h3 => ?_) (turn_tg x hx).1
      obtain ⟨k1, k2⟩ := key h1 h2 h3
      simp only [Term.eval, op_ne, op_and]
      rw [ite_eq_right (not_not.2 (high_of k2 k1))]
    · exact shun_low g5 y hy
  obtain ⟨i', k1, k2, k3, -, -⟩ := come_310 S (t := t) g4
  have go : ∀ {p : Nat}, cnt (W.st t) p i' = 1 → ∃ j < (W.runs t).length, W.Past t (j + 1) ∧ W.pc t j = p := fun {p} h => by
    obtain ⟨j, m1, m2, -⟩ := (W.way t).nth (show 0 < cnt (W.st t) p i' by omega)
    exact ⟨j, by omega, k2.mono m1, m2⟩
  have hd : rankOfE (x.of t) = d ∧ expertOfE (x.of t) = e := by rw [g2, hE]; exact ofE_eq
  constructor
  · obtain ⟨j, m1, m2, m3⟩ := go (cnt_at (a := 1) (turn_tabs x hx).2.2.1 (mask_low g4) shun k1 k2 (by rw [k3]; exact (turn_tabs x hx).2.2.2.2.2))
    have hp := m2.mono (Nat.le_succ j)
    obtain ⟨u, h1⟩ := at_re hx m1 hp m3 (total_held U B Kn hx m1 hp (.inr m3)).1
    obtain ⟨b, hb⟩ := there m1 (m2 _ (Nat.lt_succ_self j)) h1
    exact ⟨b, hd.1 ▸ hd.2 ▸ announce_at U B Kn hx hb m3⟩
  · obtain ⟨j, m1, m2, m3⟩ := go (cnt_at (a := 1) (turn_tabs x hx).2.1 (mask_low g4) shun k1 k2 (by rw [k3]; exact (turn_tabs x hx).2.2.2.2.1))
    have hp := m2.mono (Nat.le_succ j)
    obtain ⟨b, hb⟩ := there m1 (m2 _ (Nat.lt_succ_self j)) (at_pu hx m1 hp m3 (total_held U B Kn hx m1 hp (.inl m3)).1)
    exact ⟨b, hd.1 ▸ hd.2 ▸ count_put_at U B Kn hx hb m3⟩
end World
end Lachesis.MegaMoeEightGpus
