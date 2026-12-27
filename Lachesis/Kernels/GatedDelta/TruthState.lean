import Kernels.GatedDelta.TruthLocal
import Kernels.GatedDelta.HostSlots

/-! # Where the state warps store

Their task counter stays below the number of tasks, so head, row and slot are in range at every store. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

theorem a_les {w x y : Nat} : AluOp.apply (.setp .le w true) [x, y] = ind (toInt w x ≤ toInt w y) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

/-- What a branch does with a number in its guard. -/
theorem branch (hr : (H.runs t)[i]? = some r) {p q c v : Nat} {b : Bool} (hp : (H.st t i).pc = p) (hl : line p = (some (c, b), .bra q)) (hv : (H.st t i).regs c = some v) :
    (H.st t (i + 1)).pc = (if (v != 0) == b then q else p + 1) ∧ (H.st t (i + 1)).regs = (H.st t i).regs := by
  have T := H.st_tape t
  have cd := T.fetch H.setup hr
  rw [hp, hl] at cd
  have := bra_step (by rw [hp]; exact cd) hv (T.next hr)
  rwa [hp] at this

theorem tasks_total (s : Setup k d) : (k.arg 23).field 0 4 = B k * 32 ∧ B k * 32 + 148 < 2 ^ 31 := by
  have h1 := s.batch_le
  have h2 := s.total_le
  have : B k * 32 + 148 < 2 ^ 31 := by omega
  refine ⟨?_, this⟩
  rw [s.host.tiles, Nat.field, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]

theorem known_grid (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Known t n [(2378, k.nctas), (2309, B k * 32), (1, t.1.val)] := by
  have h := (((((((((Known.nil (H := H) (t := t) (n := n)).own hn 1 t.1.val rfl rfl (by decide +kernel)).own hn 2 k.nctas rfl rfl (by decide +kernel)).own hn 3 1 rfl rfl (by decide +kernel)).own hn 4 1 rfl rfl (by decide +kernel)).alu hn 75 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 76 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2215 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2216 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2217 rfl (by decide +kernel) rfl (by decide +kernel) |>.par hn past 2146 0 rfl (by decide +kernel) rfl (by decide +kernel)
  have e : AluOp.apply (.mulLo 32) [AluOp.apply (.mulLo 32) [k.nctas, 1], 1] = k.nctas := by
    have := H.setup.nctas
    simp only [a_mul]; omega
  exact h.pick 2378 rfl e (h.pick 2309 rfl (tasks_total H.setup).1 (h.pick 1 rfl rfl .nil))

theorem state_task (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ i ≤ n, (H.st t i).pc < Site.length →
    (inS [(75, 3891)] (H.st t i).pc = true → ∃ v, (H.st t i).regs 103 = some v ∧ v < B k * 32 + 148) ∧
      (inS [(2157, 3855)] (H.st t i).pc = true → ∃ v, (H.st t i).regs 103 = some v ∧ v < B k * 32) := by
  obtain ⟨-, big⟩ := tasks_total H.setup
  have G := H.known_grid hn past
  have T := H.st_tape t
  have nc := H.setup.nctas
  suffices key : ∀ m ≤ n, ((H.st t m).pc < Site.length → inS [(75, 3891)] (H.st t m).pc = true → ∃ v, (H.st t m).regs 103 = some v ∧ v < B k * 32 + 148) ∧
      ((H.st t m).pc < Site.length → inS [(2157, 3855)] (H.st t m).pc = true → ∃ v, (H.st t m).regs 103 = some v ∧ v < B k * 32) from
    fun i hi hp => ⟨(key i hi).1 hp, (key i hi).2 hp⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have one : ∀ {i}, i ≤ m → (H.st t i).pc < Site.length → inS [(75, 3891)] (H.st t i).pc = true → ∃ v, (H.st t i).regs 103 = some v ∧ v < B k * 32 + 148 :=
      T.hold H.setup (I := [(75, 3891)]) (X := [(74, 75)]) (by decide +kernel) [103] [3855] (by decide +kernel) (hm.trans hn) (fun f => ∃ v, f 103 = some v ∧ v < B k * 32 + 148)
        (fun h ⟨v, h1, h2⟩ => ⟨v, (h 103 (by simp)).trans h1, h2⟩) (fun h => by simp [inS] at h)
        (fun {i r} hi hr hx => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hx
          have hc := T.fetch H.setup hr
          rw [hx.1] at hc
          have hs := G.get (i := i) (by omega) hx.1 1 rfl (by decide +kernel)
          refine ⟨t.1.val, alu_step (o := .mov) (xs := [.reg 1]) (ns := [t.1.val]) (by rw [hx.1]; exact hc) rfl rfl (by simp [TState.val, hs]) (T.next hr), ?_⟩
          have := t.1.isLt; omega)
        (fun {i r} hi hr hx _ _ _ => by
          simp only [List.mem_singleton] at hx
          obtain ⟨v, h1, h2⟩ := (ih i hi (by omega)).2 (T.lt H.setup hr) (by rw [hx]; rfl)
          have hc := T.fetch H.setup hr
          rw [hx] at hc
          have hs := G.get (i := i) (by omega) hx 2378 rfl (by decide +kernel)
          refine ⟨_, alu_step (o := .add 32) (xs := [.reg 103, .reg 2378]) (ns := [v, k.nctas]) (by rw [hx]; exact hc) rfl rfl (by simp [TState.val, hs, h1]) (T.next hr), ?_⟩
          rw [a_add, Nat.mod_eq_of_lt (by omega)]; omega)
    refine ⟨one le_rfl, ?_⟩
    refine T.hold H.setup (I := [(2157, 3855)]) (X := [(2156, 2157), (3871, 2225)]) (by decide +kernel) [103] [3855] (by decide +kernel) (hm.trans hn) (fun f => ∃ v, f 103 = some v ∧ v < B k * 32)
        (fun h ⟨v, h1, h2⟩ => ⟨v, (h 103 (by simp)).trans h1, h2⟩) (fun h => by simp [inS] at h)
        (fun {i r} hi hr hx => ?_) (fun {i r} hi hr hx _ _ hq => by
          simp only [List.mem_singleton] at hx
          rw [T.on H.setup hr (by rw [hx]; rfl) (.inl (by rw [hx]; rfl)), hx] at hq; cases hq) le_rfl
    have hlt := T.lt H.setup hr
    have hin : (H.st t i).pc = 2156 ∨ (H.st t i).pc = 3871 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      exact hx.imp And.left And.left
    obtain ⟨v, h1, h2⟩ := one hi.le hlt (by rcases hin with h | h <;> rw [h] <;> rfl)
    have hv : H.num t i 103 = v := by simp only [num, h1, Option.getD_some]
    have regs := (T.went H.setup hr).keep 103
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have L := ((Local.nil (H := H) (t := t) (n := n) (I := [(2153, 2156)]) (C := fun _ => True)).self hn 103 rfl).alu hn G (X := [(2152, 2153)]) (by decide +kernel) [103] (by decide +kernel) 2153
        (ns := fun v => [B k * 32, v 103]) rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by rw [h 103 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
      have hg := (L i (by omega) hlt (by rw [hp]; rfl) trivial).get 2315 hp rfl (by decide +kernel)
      obtain ⟨b1, b2⟩ := branch hr hp rfl hg
      rw [hq, a_les, hv, signed_nat (by omega), signed_nat (by omega)] at b1
      refine ⟨v, by rw [b2]; exact h1, ?_⟩
      by_contra hc
      rw [ind_one (by omega)] at b1; cases b1
    · have L := ((Local.nil (H := H) (t := t) (n := n) (I := [(3856, 3871)]) (C := fun _ => True)).self hn 103 rfl).alu hn G (X := [(3855, 3856)]) (by decide +kernel) [103] (by decide +kernel) 3870
        (ns := fun v => [B k * 32, v 103]) rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by rw [h 103 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
      have hg := (L i (by omega) hlt (by rw [hp]; rfl) trivial).get 4899 hp rfl (by decide +kernel)
      obtain ⟨b1, b2⟩ := branch hr hp rfl hg
      rw [hq, a_gts, hv, signed_nat (by omega), signed_nat (by omega)] at b1
      refine ⟨v, by rw [b2]; exact h1, ?_⟩
      by_contra hc
      rw [ind_zero (by omega)] at b1; cases b1

end History
end Lachesis.GatedDelta
