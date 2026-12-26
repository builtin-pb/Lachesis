import Kernels.Llama4Routing.Walk0

/-! # The sums within a warp -/

namespace Lachesis.Llama4Routing
open Front Flow

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {K : Nat}

theorem up_flag {k : KLaunch} (hf : par k 1 1 ≠ 0) (x : Nat) : up k x = ofInt 32 (toInt 32 (((x + tile k) % 2 ^ 32 + 4294967295) % 2 ^ 32) / tile k) := by unfold up; exact ite_eq_right hf
theorem up_div {k : KLaunch} (hf : par k 1 1 = 0) (x : Nat) : up k x = AluOp.apply (.div 32 true) [((x + tile k) % 2 ^ 32 + 4294967295) % 2 ^ 32, tile k] := by unfold up; exact ite_eq_left hf

theorem div_one (y : Nat) : AluOp.apply (.div 32 true) [y, 1] = ofInt 32 (toInt 32 y) := by
  change ofInt 32 ((toInt 32 y).tdiv (toInt 32 1)) = _
  rw [toInt_lt (x := 1) (by norm_num), Nat.cast_one, Int.tdiv_one]

/-- One step of the sums. -/
theorem Go.sum {n pc m : Nat} {b : Regs} (h : Setup k d) {σ δ x p s : Nat} {a y z' mk : Src Reg} (hp : Nat.blt pc PC.size = true) (hp' : Nat.blt (pc + 1) PC.size = true)
    (hd : δ < 32) (hc : line pc = (none, .shfl .up x p a y z' mk)) (hk : opd 0 b mk = some 4294967295) (ha : opd 0 b a = some s) (hb : opd 0 b y = some δ) (hz : opd 0 b z' = some 0)
    (hc' : line (pc + 1) = (some (p, true), .alu (.add 32) x [.reg x, a])) (hap : ∀ v w, opd 0 ((p, w) :: (x, v) :: b) a = some s) (hxp : ∀ v w, ((p, w) :: (x, v) :: b).lookup x = some v) {K : List Nat → Tree}
    (cont : ∀ v w, Go k d t n (pc + 1 + 1) (m + 1) ((x, plus (t.2.val % 32) δ s v) :: (p, w) :: (x, v) :: b) (K [v])) :
    Go k d t (n + 1 + 1) pc m b (.act σ (.shfl pc (s % 2 ^ 32) (lower (t.2.val % 32) δ)) K) := by
  have hq : t.2.val % 32 < 32 := Nat.mod_lt _ (by decide)
  refine Go.shfl h hp hc hk ha hb hz (src_up hq hd) rfl rfl fun v => ?_
  refine Go.aluIf (h.text t) hp' hc' (by rw [List.lookup_cons_self]) (ns := [v, s]) ?_ rfl rfl rfl (fun hw => ?_) (fun hw => ?_)
  · simp only [vals]; rw [hap]; simp only [opd, hxp]
  · have : δ ≤ t.2.val % 32 := by by_contra hn; simp [hn] at hw
    have e := cont v (if decide (δ ≤ t.2.val % 32) = true then 1 else 0)
    rw [plus, ite_eq_left this] at e
    exact e
  · have : ¬δ ≤ t.2.val % 32 := by intro hn; simp [hn] at hw
    have e := cont v (if decide (δ ≤ t.2.val % 32) = true then 1 else 0)
    rw [plus, ite_eq_right this] at e
    intro s hs
    refine e s ⟨hs.pc, hs.mt, fun y u hy => hs.kn ?_, hs.rest⟩
    rw [List.lookup_cons] at hy
    split at hy
    · rename_i he
      rw [beq_iff_eq.1 he, hxp]; exact hy
    · exact hy

def keep1 (k : KLaunch) (t : Thread k) (w x s5 : Nat) : Regs := (32, x) :: (44, up k x) :: (37, par k 1 1) :: (48, t.2.val % 32) :: (70, s5) :: keep0 k t w

theorem walkB (h : Setup k d) {w x : Nat} (next : ∀ s5, Go k d t K 75 6 (keep1 k t w x s5) (middle k t.1.val t.2.val w x (up k x) s5)) :
    Go k d t (K + 60) 32 1 ((32, x) :: (1, t.2.val % 32) :: keep0 k t w) (sums k t.1.val t.2.val w x) := by
  have ht := h.tid t
  have mid : Go k d t (K + 45) 46 1 ((37, par k 1 1) :: (44, up k x) :: (32, x) :: (1, t.2.val % 32) :: keep0 k t w) (sums k t.1.val t.2.val w x) := by
    go 4
    refine Go.sum h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.sum h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.sum h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.sum h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go 2
    refine Go.sum h rfl rfl (by decide) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun x1 _ => ?_
    go
    go
    simp only [List.headD_cons]
    generalize plus (t.2.val % 32) 16 _ x1 = s5
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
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
      refine Go.st h rfl rfl rfl rfl (h.shAt t (v := tempVar) (by simp) (i := t.2.val / 32) (by change _ < 32; omega) (ofInt_add (b := 2560 + 4 * (t.2.val / 32)) (by omega) (by omega))) rfl ?_
      exact (next s5).close (by omega) (by stay)
  refine Go.arg h 1 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hp => ?_) (fun hp => ?_)
  · have hf : par k 1 1 = 0 := h.host.flag_iff.1 (ind_ne.1 hp)
    have hT := h.host.tile_lt
    have hT0 := h.host.tile_pos
    refine Go.arg h 108 rfl rfl rfl rfl (by decide) ?_
    rw [show par k 108 4 = tile k by unfold tile; rfl]
    go to (x + tile k) % 2 ^ 32 by
      rw [a_add]
    go
    refine Go.alu (w := up k x) (h.text t) rfl rfl rfl rfl (div_ok ?_) ?_ ?_
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · exact (up_div hf x).symm
    exact mid.close (by omega) (by stay)
  · have hf : par k 1 1 ≠ 0 := fun e => ind_eq.1 hp (h.host.flag_iff.2 e)
    refine Go.arg h 104 rfl rfl rfl rfl (by decide) ?_
    rw [show par k 104 4 = log k by unfold log; rfl]
    go
    go to tile k by
      have := h.host.tile_lt
      rw [h.host.shl hf]; omega
    go 2
    go to up k x by
      rw [h.host.sar hf, up_flag hf]
    refine Go.jump (h.text t) rfl rfl ?_
    exact mid.close (by omega) (by stay)

end Lachesis.Llama4Routing
