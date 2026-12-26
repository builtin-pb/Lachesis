import Kernels.TopkMask.Lane
import Kernels.TopkMask.RangeShared
import Kernels.TopkMask.Instructions

/-! # The warp's optional increment

The five identical pairs update only temporary registers. K784 accesses
the same aligned word for every possible result, including after a
speculative, failed exchange. Its return register is dead as well. -/

namespace Lachesis.TopkMask.Lane
open Front Flow
variable {S : Launches} {Q T : Type} {P : Plan (Option Nat × Loc) Q T}
  {n m v : Nat} {b b' : Regs} {q : Q}

def sharedWord (t : S.Thread) (o : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (some t.1.val, .byte smem (some (t.2.1.val, none)) (o+b))

def atom (t : S.Thread) (v : Nat) (y : Val) : StepOut (Option Nat × Loc) :=
  Action.add (sharedWord t 1024) v y true

theorem count_word (H : History S) (t : S.Thread) :
    (S.prog.env t).bytes (.sp .shared) 4 4 2064 = some (sharedWord t 1024) := by
  obtain ⟨κ, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  exact h.shared_word (S := S) (κ := κ) (H.program κ) u (o := 1024)
    (by rw [h.shared]; omega) rfl

/-- K769–770, K781–783. The low five thread bits select lane zero.
Signed equality still distinguishes every nonzero low word from zero. -/
theorem enabled (i : Nat) (hv : v < 2^32) :
    AluOp.apply (.or 1) [
      AluOp.apply (.setp .ne 32 true) [AluOp.apply (.and 32) [i, 31], 0],
      AluOp.apply (.setp .eq 32 true) [v, 0]] = 0 ↔ i % 32 = 0 ∧ v ≠ 0 := by
  have zero (x : Nat) : toInt 32 x = toInt 32 0 ↔ x % 2^32 = 0 := by
    unfold toInt
    split_ifs <;> omega
  have bits : AluOp.apply (.and 32) [i, 31] = i % 32 := by
    change (i &&& (2^5-1)) % 2^32 = i % 32
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [bits]
  simp only [AluOp.apply, Cmp.on, Cmp.test, ↓reduceIte, bne_iff_ne, ne_eq,
    beq_iff_eq, zero, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega : i % 32 < 2^32)]
  split_ifs <;> norm_num <;> omega

theorem keep {x u bound : Nat} (hx : bound ≤ x)
    (hl : b'.all (fun r => Nat.blt r.1 bound)) (hk : Keeps b b') :
    Keeps ((x,u) :: b) b' := by
  induction b' with
  | nil => trivial
  | cons r b' ih =>
    rw [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    refine ⟨?_, ih hl.2 hk.2⟩
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (ne_of_lt (lt_of_lt_of_le hl.1 hx))]
    exact hk.1

private theorem low {x y u : Nat} (h : b.lookup x = some v) (hlt : x < y) :
    ((y,u) :: b).lookup x = some v := by
  rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (ne_of_lt hlt)]
  exact h

private def other (tid : Nat) :=
  AluOp.apply (.setp .ne 32 true) [AluOp.apply (.and 32) [tid, 31], 0]

private theorem two {x y u : Nat} (hx : b.lookup x = some u) (hy : b.lookup y = some v) :
    vals 0 b [.reg x, .reg y] = some [u,v] := by simp [vals, opd, hx, hy]

private theorem branch (H : History S) (t : S.Thread)
    (hv : b.lookup 464 = some v) (hw : v < 2^32) (hp : b.lookup 449 = some (other t.2.2.val))
    (hl : b'.all (fun r => Nat.blt r.1 448)) (hk : Keeps b b')
    (skip : ¬((S.prog.env t).lane.val = 0 ∧ v ≠ 0) → Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 645 m b' q)
    (yes : (S.prog.env t).lane.val = 0 → v ≠ 0 → ∀ y,
      ∃ tg q', P.does m q (atom (S := S) t v y) tg m q' ∧
        Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 645 m b' q') :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n+4) 641 m b q := by
  let z := AluOp.apply (.setp .eq 32 true) [v,0]
  let c := AluOp.apply (.or 1) [other t.2.2.val, z]
  refine Go.alu (pc := 641) (ns := [v,0]) (w := z) (H.ofText t) rfl rfl
    (by simp [vals, opd, hv]) rfl rfl rfl ?_
  refine Go.alu (pc := 642) (ns := [other t.2.2.val,z]) (w := c) (H.ofText t)
    rfl rfl (two (low hp (by decide)) rfl) rfl rfl rfl ?_
  refine Go.bra (pc := 643) (w := c) (H.ofText t) rfl rfl rfl ?_ ?_
  · intro hc
    have off : ¬((S.prog.env t).lane.val = 0 ∧ v ≠ 0) := by
      rw [History.lane]
      exact fun h => hc ((enabled t.2.2.val hw).mpr h)
    exact .sel (keep (by decide) hl (keep (by decide) hl hk)) ((skip off).mono (by omega))
  · intro hc
    obtain ⟨h0,hv'⟩ := (enabled t.2.2.val hw).mp hc
    have hr : ((466,c)::(465,z)::b).lookup 464 = some v :=
      low (low hv (by decide)) (by decide)
    refine Action.atom (pc := 644) (v := v) (H.ofText t) rfl rfl rfl
      (by simp [vals, opd, hr]) (count_word H t) ?_
    intro old pick
    obtain ⟨tg,q',does,tail⟩ := yes ((History.lane t).trans h0) hv' old
    exact ⟨tg,q',does,.sel (keep (by decide) hl
      (keep (by decide) hl (keep (by decide) hl hk))) tail⟩

/-- K769–784. The plan can retain arbitrary information from the replies.
The atom is optional and only lane zero with a nonzero low word can do it.
Only registers 448–467 are overwritten. -/
theorem scan (H : History S) (t : S.Thread) (track : Nat → Q → Nat → Prop)
    (start : track 0 q v) (hv : b.lookup 422 = some v) (ht : b.lookup 16 = some t.2.2.val)
    (hk : Keeps b b') (hl : b'.all (fun r => Nat.blt r.1 448))
    (exchange : ∀ i < 5, ∀ q v r u w, track i q v →
      Reply (S.prog.env t) (m+i) (Site.shuffle i) v (16 >>> i) r u w →
      ∃ tg q', P.does (m+i) q r tg (m+i+1) q' ∧ track (i+1) q' ((u+v)%2^32))
    (add : ∀ q v y, track 5 q v → (S.prog.env t).lane.val = 0 → v < 2^32 → v ≠ 0 →
      ∃ tg q', P.does (m+5) q (atom (S := S) t v y) tg (m+5) q' ∧ track 6 q' v)
    (cont : ∀ i q v, (i = 5 ∧ ¬((S.prog.env t).lane.val = 0 ∧ v ≠ 0) ∨ i = 6) →
      track i q v →
      Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 645 (m+5) b' q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n+16) 629 m b q := by
  have chain : ∀ left i : Nat, i + left = 5 → ∀ (b : Regs) q v, track i q v →
      b.lookup (acc i) = some v → (0 < i → v < 2^32) →
      b.lookup 449 = some (other t.2.2.val) → Keeps b b' →
      Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 4 + 2*left)
        (Site.shuffle i) (m+i) b q := by
    intro left
    induction left with
    | zero =>
      intro i hi a q v hq hx hw hp ha
      obtain rfl : i = 5 := by omega
      refine branch H t hx (hw (by decide)) hp hl ha (fun off => cont 5 q v (.inl ⟨rfl,off⟩) hq) ?_
      intro h0 hn y
      obtain ⟨tg,q',hd,h'⟩ := add q v y hq h0 (hw (by decide)) hn
      exact ⟨tg,q',hd,cont 6 q' v (.inr rfl) h'⟩
    | succ left ih =>
      intro i hi a q v hq hx _ hp ha
      have lt : i < 5 := by omega
      have hi' : acc i < 450+3*i := by unfold acc; split <;> omega
      have hi'' : 449 < acc (i+1) := by simp [acc]
      rw [show n+4+2*(left+1) = n+4+2*left+1+1 by omega]
      refine go (H.ofText t) (Nat.blt_eq.mpr (by unfold Site.shuffle Site.length; omega)) (lines i lt).1 hx ?_
      intro r u w hr
      obtain ⟨tg,q',hd,h'⟩ := exchange i lt q v r u w hq hr
      refine ⟨tg,q',hd,?_⟩
      refine Go.alu (ns := [u,v]) (w := (u+v)%2^32) (H.ofText t)
        (Nat.blt_eq.mpr (by unfold Site.shuffle Site.length; omega)) (lines i lt).2
        (two (low (by simp) (by omega)) (low (low hx hi') (by omega)))
        rfl rfl rfl ?_
      rw [show Site.shuffle i+1+1 = Site.shuffle (i+1) by unfold Site.shuffle; omega]
      exact ih (i+1) (by omega) _ q' ((u+v)%2^32) h' (by simp)
        (fun _ => Nat.mod_lt _ (by decide))
        (low (low (low hp (by omega)) (by omega)) hi'')
        (keep (by omega) hl (keep (by omega) hl (keep (by omega) hl ha)))
  let y := AluOp.apply (.and 32) [t.2.2.val,31]
  refine Go.alu (pc := 629) (ns := [t.2.2.val,31]) (w := y) (H.ofText t) rfl rfl
    (by simp [vals, opd, ht]) rfl rfl rfl ?_
  refine Go.alu (pc := 630) (ns := [y,0]) (w := other t.2.2.val) (H.ofText t)
    rfl rfl rfl rfl rfl rfl ?_
  exact chain 5 0 rfl _ q v start (low (low hv (by decide)) (by decide)) (by simp) rfl
    (keep (by decide) hl (keep (by decide) hl hk))

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.scan
