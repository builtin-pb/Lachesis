import Kernels.Llama4RoutingNext.Walk0

/-! # The sums within a warp -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)] {K : Nat}

theorem up_flag {k : KLaunch} (hf : par k 1 1 ≠ 0) (x : Nat) : up k x = ofInt 32 (toInt 32 (((x + tile k) % 2 ^ 32 + 4294967295) % 2 ^ 32) / tile k) := by unfold up; exact ite_eq_right hf
theorem up_div {k : KLaunch} (hf : par k 1 1 = 0) (x : Nat) : up k x = AluOp.apply (.div 32 true) [((x + tile k) % 2 ^ 32 + 4294967295) % 2 ^ 32, tile k] := by unfold up; exact ite_eq_left hf

theorem div_one (y : Nat) : AluOp.apply (.div 32 true) [y, 1] = ofInt 32 (toInt 32 y) := by
  change ofInt 32 ((toInt 32 y).tdiv (toInt 32 1)) = _
  rw [toInt_lt (x := 1) (by norm_num), Nat.cast_one, Int.tdiv_one]

/-- One step of the sums. -/
theorem Go.step {n pc m : Nat} {b : Regs} (h : Setup k d) {σ δ x p s : Nat} {a y z' mk : Src Reg} (hp : Nat.blt pc 2746 = true) (hp' : Nat.blt (pc + 1) 2746 = true)
    (hd : δ < 32) (hc : line pc = (none, .shfl .up x p a y z' mk)) (hk : opd b mk = some 4294967295) (ha : opd b a = some s) (hb : opd b y = some δ) (hz : opd b z' = some 0)
    (hc' : line (pc + 1) = (some (p, true), .alu (.add 32) x [.reg x, a])) (hap : ∀ v w, opd ((p, w) :: (x, v) :: b) a = some s) (hxp : ∀ v w, ((p, w) :: (x, v) :: b).lookup x = some v) {K : List Nat → Tree}
    (cont : ∀ v w, Go k d t cw n (pc + 1 + 1) (m + 1) ((x, plus (t.2.val % 32) δ s v) :: (p, w) :: (x, v) :: b) (K [v])) :
    Go k d t cw (n + 1 + 1) pc m b (.act σ (.shfl pc (s % 2 ^ 32) (lower (t.2.val % 32) δ)) K) := by
  have hq : t.2.val % 32 < 32 := Nat.mod_lt _ (by decide)
  refine Go.shfl h hp hc hk ha hb hz (src_up hq hd) rfl rfl fun v => ?_
  refine Go.aluIf h hp' hc' (by rw [List.lookup_cons_self]) (ns := [v, s]) ?_ rfl rfl (fun hw u hu => ?_) (fun hw => ?_)
  · simp only [vals]; rw [hap]; simp only [opd, hxp]
  · have : δ ≤ t.2.val % 32 := by by_contra hn; simp [hn] at hw
    have e := cont v (if decide (δ ≤ t.2.val % 32) = true then 1 else 0)
    rw [plus, ite_eq_left this] at e
    exact hu ▸ e
  · have : ¬δ ≤ t.2.val % 32 := by intro hn; simp [hn] at hw
    have e := cont v (if decide (δ ≤ t.2.val % 32) = true then 1 else 0)
    rw [plus, ite_eq_right this] at e
    intro s hs
    refine e s ⟨hs.pc, hs.mt, fun y u hy => hs.kn ?_⟩
    rw [List.lookup_cons] at hy
    split at hy
    · rename_i he
      rw [beq_iff_eq.1 he, hxp]; exact hy
    · exact hy

def keep1 (k : KLaunch) (ac : Nat) (t : Thread k) (w x s5 : Nat) : Regs := (39, x) :: (49, up k x) :: (52, t.2.val % 32) :: (74, s5) :: keep0 k ac t w

theorem walkB (h : Setup k d) {w x : Nat} (next : ∀ s5, Go k d t cw K 84 6 (keep1 k ac t w x s5) (middle k ac t.1.val t.2.val w x (up k x) s5)) :
    Go k d t cw (K + 60) 44 1 ((39, x) :: (1, t.2.val % 32) :: keep0 k ac t w) (sums k ac t.1.val t.2.val w x) := by
  have ht := h.tid t
  have mid : Go k d t cw (K + 45) 55 1 ((49, up k x) :: (39, x) :: (1, t.2.val % 32) :: keep0 k ac t w) (sums k ac t.1.val t.2.val w x) := by
    go 4
    refine Go.step h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.step h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.step h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.step h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.step h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go
    go
    simp only [List.headD_cons]
    generalize plus (t.2.val % 32) 16 _ x1 = s5
    refine Go.bra (q := 84) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega)] at hq
      rw [ite_eq_right (show ¬t.2.val % 32 = 31 by omega)]
      exact (next s5).close (by omega) (by stay)
    · rw [ind_eq, Nat.mod_eq_of_lt (by omega)] at hq
      rw [ite_eq_left (show t.2.val % 32 = 31 by omega)]
      go to 4 * (t.2.val / 32) by
        exact a_shl2 (by omega)
      go
      go to 2560 + 4 * (t.2.val / 32) by
        rw [a_add]; omega
      refine Go.st h rfl rfl rfl rfl (h.shAt t (v := tempVar) (by simp) (i := t.2.val / 32) (by change _ < 32; omega) (disp32 (b := 2560 + 4 * (t.2.val / 32)) (by omega) (by omega))) rfl ?_
      exact (next s5).close (by omega) (by stay)
  go
  refine Go.bra (q := 52) h rfl rfl rfl (fun hp => ?_) (fun hp => ?_)
  · have hf : par k 1 1 = 0 := h.host.flag_iff.1 (ind_ne.1 hp)
    have hT := h.host.tile_lt
    have hT0 := h.host.tile_pos
    go to (x + tile k) % 2 ^ 32 by
      rw [a_add]
    go
    refine Go.aluTo (w := up k x) h rfl rfl rfl rfl (div_ok ?_) ?_ ?_
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · exact (up_div hf x).symm
    exact mid.close (by omega) (by stay)
  · have hf : par k 1 1 ≠ 0 := fun e => ind_eq.1 hp (h.host.flag_iff.2 e)
    go
    go to tile k by
      have := h.host.tile_lt
      rw [h.host.shl hf]; omega
    go 2
    go to up k x by
      rw [h.host.sar hf, up_flag hf]
    refine Go.jump h rfl rfl ?_
    exact mid.close (by omega) (by stay)

end Lachesis.Llama4RoutingNext
