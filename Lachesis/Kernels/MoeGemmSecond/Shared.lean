import Kernels.MoeGemmSecond.Locate
import Kernels.SparseScores.ByLoc

/-! # The shared bytes are used in order -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g β κ κ' : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- Two events of one stage of one record that has only one are the same. -/
theorem copy_ev (hX : (k.prog d).Executes runs H) (D : Doo t x i 0 (.issue .bulkMb) i0) : ∃ e fp q n o c' o' f0, x.act = .load n o c' o' f0 ∧ H.ev e = .unit i0 ⟨fp, .copy q⟩ ∧ ∀ l, l ∈ fp ↔ l ∈ by_ t.1 o n := by
  obtain ⟨⟨r, hs⟩, h1⟩ := D
  obtain ⟨r1, j, hr, hj, -⟩ := W.own h1
  rw [W.in_runs hs.rec_] at hr; cases hr
  have hd := hs.is
  unfold Is at hd
  have hown := hj
  generalize hx : x.act = a at hd
  cases hd <;> (try simp at hj)
  case cp => exact absurd (List.mem_of_getElem? hj) (by simp)
  case load n o c' o' a x0 y0 v u s g hs' hg hf' =>
    obtain ⟨e, i1, b, he, hi1, name, hb⟩ := hX.unit_event (t := t) (n := i) (u := 0) (j := 1) (W.in_runs hs.rec_) rfl (x := .issue .bulkMb) (by simp [ownAt, W.in_runs hs.rec_])
    have := W.only hs rfl h1 hi1; subst this
    obtain ⟨fp, op⟩ := b
    simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, hb⟩ := hb
    cases op <;> simp [Op.mapR] at hb
    exact ⟨e, _, _, n, o, c', o', _, rfl, he, hg⟩
  all_goals (rcases j with _ | _ | j <;> (try simp at hj) <;> (try cases hj))

theorem tile_copy (hX : (k.prog d).Executes runs H) (D : Doo t x i 0 (.issue .bulkMb) i0) (hn : x.ph = 1 ∧ x.n = 64 * g + 3 + β) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) : ∃ e, Stg k d runs P ts H t.1 g β 0 e := by
  obtain ⟨e, fp, q, n, o, c', o', f0, hx, he, hf⟩ := W.copy_ev hX D
  obtain ⟨⟨r, hs⟩, -⟩ := id D
  obtain ⟨hw, hl, -, g', hg, β', hβ', hn', h4, rfl, rfl⟩ := at_load (stands _ _ _ _ hs.mem) hx
  obtain ⟨rfl, rfl⟩ : g' = g ∧ β' = β := by omega
  exact ⟨e, .copy D rfl hw hl hn h4 he hf⟩

/-- **A stage's bytes are filled before they are read.** -/
theorem Stg.source (h : Stg k d runs P ts H c g β κ e) (hX : (k.prog d).Executes runs H) (hκ : κ = 1 ∨ κ = 3) (hc : c < 148) (hg : g < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) : ∃ a, Stg k d runs P ts H c g β 0 a := by
  obtain ⟨v, rfl, hv2, hv3⟩ := W.copier c hc
  have sf {m : Nat} {q : E} (hb : β ≤ 3) (h4 : g % 4 = 0) (hq : (bars k d runs P ts H).wait (.sf v.1 (g % 8)) m q) (hj : g / 8 < m) : ∃ a, Stg k d runs P ts H v.1 g β 0 a := by
    obtain ⟨xa, i', i1, a, w, n, h1, h2, D', -⟩ := W.heard_scale hq hj rfl hv2 hv3 (by omega) (b := β - 2) (by omega)
    exact W.tile_copy hX D' ⟨h1, by omega⟩ hβ
  have hz := h.mem
  have le := (Stg.lc W h).1
  cases h with
  | copy => omega
  | turn => omega
  | load D h1 hw hb hn h4 =>
    obtain ⟨hph, j, hj, hn⟩ := hn
    obtain ⟨q, hq, -⟩ := W.turned D h1 hw hg ⟨hph, by omega⟩ rfl
    exact sf (by omega) h4 hq (by omega)
  | use D ha h1 hw hl hn h4 he hne hf =>
    obtain ⟨q, -, hq, -⟩ := W.used D ha.1 h1 hw hg ⟨hn.1, by omega⟩ hz le
    by_cases hb : β ≤ 3
    · obtain ⟨u, h1', h2⟩ := W.turner v.1 hc
      obtain ⟨xa, i', a, y, hph, hn', Da, -⟩ := W.heard_turn (u := u) (j := g / 8) hq (by omega) h1' h2
      obtain ⟨q', hq', -⟩ := W.turned Da h1' h2 (g := g) hg ⟨hph, by omega⟩ rfl
      exact sf hb (h4 hb) hq' (by omega)
    · obtain ⟨xa, i', i1, a, w, n, h1', h2, D', -⟩ := W.heard_tile (u := v) (j := g / 8) hq (by omega) rfl hv2 hv3 (b := β - 5) (by omega)
      exact W.tile_copy hX D' ⟨h1', by omega⟩ hβ

theorem Buf.source (h : Buf k d runs P ts H c r p 1 e) (hr : r < 8 * its k c) : ∃ a, Buf k d runs P ts H c r p 0 a := by
  cases h with
  | send D hc hw hl hn he hf hp =>
    subst hc
    rename_i t x i i0 fp v h
    obtain ⟨w, hw1, hw2, l, hl1, b, hb, j, hj, h1, h2⟩ := cellAt_onto (p := p - 4096 * (r % 2)) (by omega)
    obtain ⟨u, hu1, hu2⟩ := W.thread t.1 (32 * w + l) (W.set.cta t) (by omega)
    have e1 : wp u = w := by change u.2.val / 32 = w; omega
    have e2 : ln u = l := by change u.2.val % 32 = l; omega
    subst e1 e2
    obtain ⟨x2, i2, y2, a', h3, h4, D2, h5, -⟩ := W.eight_heard (t := u) (N := 2 * r + 1) D (Fin.ext hu1) hw1 (by omega) (past_at hn.1 (by unfold eightAt; omega)) (by omega) rfl
    unfold eightAt at h4
    obtain ⟨m, l', hm⟩ : ∃ m l', (⟨1, 64 * r + 9 + 6 * b, m, .stmat l' (fun q => 4096 * (r % 2) + 1024 * b + rowAt (wp u) q)⟩ : Entry) ∈ plan u := by
      have hr8 : r % 8 % 2 = r % 2 := by omega
      obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · exact ⟨_, _, in3 k u.1 (wp u) _ hw1 (r := r) (by rw [hu1]; exact hr) (y := ⟨1, 64 * r + 9, 5 + (if wp u = 4 then 12 else 11) * r + 4, .stmat (pick [1357, 1403, 1451, 1498, 1546, 1593, 1641, 1689] (r % 8)) (fun q => 4096 * (r % 2) + 1024 * 0 + rowAt (wp u) q)⟩) (by unfold step3; simp [hr8])⟩
      · exact ⟨_, _, in3 k u.1 (wp u) _ hw1 (r := r) (by rw [hu1]; exact hr) (y := ⟨1, 64 * r + 15, 5 + (if wp u = 4 then 12 else 11) * r + 8, .stmat (pick [1367, 1413, 1461, 1508, 1556, 1603, 1651, 1703] (r % 8)) (fun q => 4096 * (r % 2) + 1024 * 1 + rowAt (wp u) q)⟩) (by unfold step3; simp [hr8])⟩
    obtain ⟨⟨r2, hs2⟩, hev2⟩ := D2
    obtain ⟨i3, r3, hlt, hs3⟩ := W.past_ hs2 hm (lt_at rfl h3 (by simp only; omega))
    have hd := hs3.is
    unfold Is at hd
    obtain ⟨n, hn3⟩ : ∃ n, (r3.own[2]?).bind (·[j]?) = some (.acc ⟨by_ u.1 (4096 * (r % 2) + cellAt (wp u) (ln u) b j) 2, .write .weak n⟩) := by
      cases hd with
      | @stmat _ _ _ vs hv =>
        have e0 : 4096 * (r % 2) + 1024 * b + rowAt (wp u) (8 * (j / 2) + 2 * (ln u % 4) + j % 2) + 2 * (ln u / 4) = 4096 * (r % 2) + cellAt (wp u) (ln u) b j := by unfold cellAt; omega
        refine ⟨vs[j]'(by omega), ?_⟩
        simp only [met, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff]
        refine ⟨(_, vs[j]'(by omega)), List.getElem?_zip_eq_some.2 ⟨stFps_get hj, List.getElem?_eq_getElem (by omega)⟩, ?_⟩
        simp only [e0]
    obtain ⟨a, ha⟩ := W.there hs3 hev2 (.inl hlt) hn3
    refine ⟨a, ?_⟩
    rw [← hu1]
    exact .mat ⟨⟨_, hs3⟩, ha⟩ hs3 hn3 rfl hw1 ⟨rfl, rfl⟩ ⟨hb, hj⟩ ⟨by omega, by omega⟩
end Play
end Lachesis.MoeGemmSecond
