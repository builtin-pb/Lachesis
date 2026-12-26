import Kernels.MegaMoe.LoadV
import Kernels.MegaMoe.PoolK

/-! # What the weights' loader names: the tile of its task's matrix, and the map -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Its copies, by their place among the turn's four steps. -/
def wL : List (Nat × Nat) := [(1777, 0), (1817, 1), (1857, 2), (1897, 3)]
def wscL : List (Nat × Nat) := [(1782, 0), (1822, 1), (1862, 2), (1902, 3)]
/-- Its numbers: rank, expert, slice, how many rows and columns the matrix has, and the turn's first step. -/
def lbσ (r e s n q : Nat) : Valuation := fun u => bif Nat.beq u 0 then r else bif Nat.beq u (ans 1688 1) then e else bif Nat.beq u (ans 1688 3) then s else bif Nat.beq u (ans 1689 0) then n else bif Nat.beq u (ans 1689 1) then 2048 else q
/-- An operand of rank, slice and rows, tried on all of them; and one of expert and step. -/
def rowOp (p : Nat) (c : Src Nat) (f : Nat → Nat → Nat → Nat) : Bool := (rd (bankAt p) c).any fun t => usesOnly [0, ans 1688 3, ans 1689 0] t && (List.range 2).all fun r => [(4096, 16), (2048, 8)].all fun (n, S) => (List.range S).all fun s => Nat.beq (t.eval (lbσ r 0 s n 0)) (f r s n)
def colOp (p : Nat) (c : Src Nat) (f : Nat → Nat → Nat) : Bool := (rd (bankAt p) c).any fun t => usesOnly [ans 1688 1, ans 1689 1, 128417] t && [0, 4, 8, 12].all fun q => (List.range 16).all fun e => Nat.beq (t.eval (lbσ 0 e 0 0 q)) (f e q)
def wOk (x : Nat × Nat) : Bool := match line x.1 with
  | (none, .cpBulk .cluster (.sp .global) _ _ (.tile [[c0, c1, c2, c3]]) _ none false) => colOp x.1 c0 (fun _ q => 128 * (q + x.2)) && rowOp x.1 c1 (fun r s n => (256 * s + 128 * r) % (n / 2)) && rowOp x.1 c2 (fun r s n => (256 * s + 128 * r) / (n / 2)) && colOp x.1 c3 (fun e _ => e)
  | _ => false
def wscOk (x : Nat × Nat) : Bool := match line x.1 with
  | (none, .cpBulk .cluster (.sp .global) _ _ (.tile [[c0, c1]]) _ none false) => rowOp x.1 c0 (fun r s _ => 256 * s + 128 * r) && colOp x.1 c1 (fun e q => q + x.2 + 16 * e)
  | _ => false
theorem w_ok : wL.all wOk = true := by decide +kernel
theorem wsc_ok : wscL.all wscOk = true := by decide +kernel
/-- The registers that hold the maps. -/
theorem src_maps : (wL.all fun x => match line x.1 with | (_, .cpBulk _ _ _ src ..) => mapv x.1 src == some 127392 | _ => false) = true ∧ (wscL.all fun x => match line x.1 with | (_, .cpBulk _ _ _ src ..) => mapv x.1 src == some 128160 | _ => false) = true ∧
    ([(1518, 122272), (1522, 123040)].all fun x => match line x.1 with | (_, .cpBulk _ _ _ src ..) => mapv x.1 src == some x.2 | _ => false) = true := by decide +kernel

/-- The way to the loader's maps: as for the tokens' (`choiceOk`), by the kind that it loaded. -/
def choice5 (A rA rB rD v v1 v2 : Nat) : Bool :=
  let x := Term.var (ans 1688 0)
  let eq (n : Nat) := Term.binary (.setp .eq 32 false) x (.lit n)
  decide (predT (A + 10) = [A, A + 6, A + 8, A + 9]) && decide (predT (A + 9) = [A + 2]) && decide (predT (A + 7) = [A + 5]) && (cutOf (A + 10)).isSome && (cutOf (A + 9)).isSome && (cutOf (A + 7)).isSome && Nat.beq (headOf (A + 8)) (A + 7) &&
    sets A (A + 10) v (.lit v1) && sets (A + 9) (A + 10) v (.lit v2) && passOk (A + 6) (A + 5) rD (A + 7) (.binary (.setp .ne 32 false) x (.lit 3)) && passOk (A + 5) (A + 2) rB (A + 9) (eq 2) && passOk (A + 5) A rA (A + 10) (eq 1) &&
    backOk A rA (A + 10) (eq 1) && backOk (A + 2) rB (A + 9) (eq 2) && Nat.blt 1688 A && Nat.blt A 5000
theorem choices5 : choice5 1699 1306 1308 1309 127392 1835008 3145728 = true ∧ choice5 1711 1310 1312 1313 128160 2097152 3407872 = true := by decide +kernel
def workD : List (Nat × Nat) := [(1555, 1681), (1689, 1917)]
theorem lb_doms : domOk 1688 workD = true ∧ domOk 1689 [(1555, 1681), (1690, 1917)] = true ∧ domOk 1709 [(1555, 1681), (1710, 1917)] = true ∧ domOk 1721 [(1555, 1681), (1722, 1917)] = true ∧
    ((List.range len).all fun p => !ownBy p 127392 || Nat.beq p 1709) = true ∧ ((List.range len).all fun p => !ownBy p 128160 || Nat.beq p 1721) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

theorem choice_5 {A rA rB rD v v1 v2 : Nat} (ok : choice5 A rA rB rD v v1 v2 = true) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hq : W.pc t (j + 1) = A + 10) (hx : W.ρ t j (ans 1688 0) = 1 ∨ W.ρ t j (ans 1688 0) = 2) :
    W.ρ t (j + 1) v = if W.ρ t j (ans 1688 0) = 1 then v1 else v2 := by
  have T := W.way t
  unfold choice5 at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, ble_dec, blt_dec] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := ok
  have hl : ∀ {n}, n ≤ 10 → A + n < len := fun h => by unfold len; omega
  have keep : ∀ {m}, m < (W.runs t).length → 1688 < W.pc t m → W.ρ t (m + 1) (ans 1688 0) = W.ρ t m (ans 1688 0) := fun hm h => keep_ans W hm (by decide) (.inl (by unfold ans; omega))
  have back : ∀ {m}, m ≤ j → ∀ {q}, q ≠ 0 → W.pc t m = q → ∃ m', m = m' + 1 := fun {m} _ {q} h0 h => by
    cases m with
    | zero => exact absurd (T.pc0.symm.trans h).symm h0
    | succ m => exact ⟨m, rfl⟩
  have hpr := came_from W hj hq (hl (by decide)) h4
  rw [h1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h | h
  · have := back_ok h13 hj h hq
    simp only [Term.eval, op_eq] at this
    have := not_eq1 this
    have e : W.ρ t j (ans 1688 0) = 1 := by omega
    rw [ite_eq_left e, T.set (i := j) hj h hq h8 rfl]; rfl
  · exfalso
    have := pass_ok h10 hj.le h
    simp only [Term.eval, op_ne] at this
    rcases hx with e | e <;> rw [e] at this <;> exact absurd this (by decide)
  · exfalso
    obtain ⟨g1, g2⟩ := at_head W hj.le h (hl (by decide)) h7 (by omega)
    obtain ⟨m, hm⟩ := back (Nat.sub_le ..) (by omega) g1
    have g3 := g2 (ans 1688 0) (.inr (by unfold ans; omega))
    rw [hm] at g1 g3
    have hml : m < (W.runs t).length := by omega
    have hpr := came_from W hml g1 (hl (by decide)) h6
    rw [h3, List.mem_singleton] at hpr
    rw [keep hml (by omega)] at g3
    have c1 := pass_ok h12 hml.le hpr
    have c2 := pass_ok h11 hml.le hpr
    simp only [Term.eval, op_eq, ← g3] at c1 c2
    rcases hx with e | e <;> rw [e] at c1 c2
    · exact absurd c1 (by decide)
    · exact absurd c2 (by decide)
  · obtain ⟨m, rfl⟩ := back le_rfl (by omega) h
    have hml : m < (W.runs t).length := by omega
    have hpr := came_from W hml h (hl (by decide)) h5
    rw [h2, List.mem_singleton] at hpr
    have := back_ok h14 hml hpr h
    simp only [Term.eval, op_eq] at this
    have := not_eq1 this
    have e : W.ρ t (m + 1) (ans 1688 0) = 2 := by rw [keep hml (by omega)] at hx ⊢; omega
    rw [e, T.set (i := m + 1) hj h hq h9 rfl]; rfl

/-- The numbers that the loader read with its task are its round's. -/
theorem lb_word {t : Thread k} {i p x m a j : Nat} (hx : (p, x, m, a) ∈ [(1688, 0, 4, 126624), (1689, 6, 2, 126624)]) (hj : j < m) (hw : wp t = 5) (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within [(1555, 1681), (1690, 1917)] (W.pc t i) = true) :
    ∃ n u iu, rnd W t i = n + 1 ∧ Told8 W t.1 n (x + j) (W.ρ t i (ans p j)) u iu := by
  have T := W.way t
  have hlp : lp t = lbL := by unfold lp; rw [hw]; rfl
  obtain ⟨D, hD, hin, h1, h8, hj8, hds⟩ : ∃ D, domOk p D = true ∧ (within D (W.pc t i) = true ∧ ∀ q, within D q = true → q ≠ 1686 ∧ q ≠ p ∧ (p < q ∨ q < p)) ∧ (p, x, m, a) ∈ infos ∧ x + j < 8 ∧ j < 8 ∧ (p = 1688 ∨ p = 1689) ∧ ∃ dj, (Instr.dsts (line p).2)[j]? = some dj := by
    have rg : ∀ {l : List (Nat × Nat)} {q}, within l q = true ↔ ∃ y ∈ l, y.1 ≤ q ∧ q < y.2 := fun {l q} => by simp [within, ble_dec, blt_dec]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨_, lb_doms.1, ⟨?_, fun q hq => ?_⟩, by decide, by omega, by omega, .inl rfl, ?_⟩
      · rw [rg] at hr ⊢
        obtain ⟨y, h1, h2⟩ := hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact ⟨_, .head _, h2⟩
        · exact ⟨(1689, 1917), .tail _ (.head _), by simp only at h2 ⊢; omega⟩
      · obtain ⟨y, h1, h2⟩ := rg.1 hq
        simp only [workD, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp only at h2 <;> omega
      · interval_cases j <;> exact ⟨_, rfl⟩
    · refine ⟨_, lb_doms.2.1, ⟨hr, fun q hq => ?_⟩, by decide, by omega, by omega, .inr rfl, ?_⟩
      · obtain ⟨y, h1, h2⟩ := rg.1 hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp only at h2 <;> omega
      · interval_cases j <;> exact ⟨_, rfl⟩
  obtain ⟨h89, dj, hdj⟩ := hds
  obtain ⟨m', g1, g2, g3⟩ := T.since_dom hD hi.le hin.1 (T.pc_lt hi)
  have g2 : W.pc t m' = p := g2
  have hml : m' < (W.runs t).length := by omega
  obtain ⟨n, y, u, iu, e1, e2, e3⟩ := read_task h1 hml (hp m' g1) (hp.mono g1.le) g2 hj hdj h8
  refine ⟨n, u, iu, ?_, ?_⟩
  · rw [← e1]
    unfold rnd
    rw [hlp]
    refine cnt_same g1.le fun q h2 h3 => ?_
    rcases Nat.lt_or_eq_of_le h2 with h2 | h2
    · exact (hin.2 _ (g3 q h2 h3.le)).1
    · subst h2; change W.pc t m' ≠ 1686; omega
  · have : W.ρ t i (ans p j) = y := by
      rw [T.hold_ans (K := p) (k := j) hj8 (by unfold len; omega) g1 hi.le fun q h2 h3 h4 => (hin.2 _ (g3 q h2 h3.le)).2.1 h4]
      have := T.gave hml (k := j) (r := dj) (by rw [show (W.st t m').pc = p from g2]; exact hdj) hj8
      rw [show (W.st t m').pc = p from g2, e2] at this
      exact this
    rw [this]; exact e3
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.lb_word
