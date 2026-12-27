import Kernels.SparseAttention.OutputAddress
import Kernels.SparseAttention.OutputStore

/-! # From 64 entries in registers to eight vectors in shared memory -/

namespace Lachesis.SparseAttention.Walk
open Front Lachesis.Flow Output

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {q : Tree}
  {r i n m a : Nat} {xs : Nat → Nat} {live : Bool}

set_option maxRecDepth 16384
set_option maxHeartbeats 4400000
set_option pp.maxSteps 200

local macro "oAddress " ht:ident hs:ident hl:ident j:num v:num : tactic => do
  if j.getNat != 0 then
    return ← `(tactic| refine Go.alu $ht rfl rfl rfl rfl rfl
      (next_dest (j := $j) (v := $v) $hs $hl (by decide) (by decide)) ?_)
  let half ← if v.getNat == 0 then
      `(tactic| (
        refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu $ht rfl rfl rfl rfl rfl (half_off $hl) ?_))
    else `(tactic| skip)
  `(tactic| (
    refine Go.alu $ht rfl rfl rfl rfl rfl (local_sub (small (v := $v) $hs (by decide))) ?_
    refine Go.alu $ht rfl rfl rfl rfl rfl (local_cmp (small (v := $v) $hs (by decide))) ?_
    refine Go.alu $ht rfl rfl rfl rfl rfl (local_add (small (v := $v) $hs (by decide))) ?_
    refine Go.alu $ht rfl rfl rfl rfl rfl (local_div (small (v := $v) $hs (by decide))) ?_
    refine Go.alu $ht rfl rfl rfl rfl rfl (local_cvt (small (v := $v) $hs (by decide))) ?_
    $half:tactic
    refine Go.alu $ht rfl rfl rfl rfl rfl (first_dest (v := $v) $hs $hl (by decide)) ?_))

local macro "oVector " h:ident ht:ident hs:ident hl:ident ha:ident live:ident xs:ident
    j:num v:num : tactic =>
  `(tactic| (
    refine oPair $h $live $ha rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl masked_off ?_
    intro p₀ w₀ h₀
    refine oPair $h $live $ha rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl masked_off ?_
    intro p₁ w₁ h₁
    refine oPair $h $live $ha rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl masked_off ?_
    intro p₂ w₂ h₂
    refine oPair $h $live $ha rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl masked_off ?_
    intro p₃ w₃ h₃
    iterate 2 refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
    oAddress $ht $hs $hl $j $v
    refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
    refine oWrite8 (j := $j) (v := $v) $h $hs $hl (by decide) (by decide) rfl rfl rfl rfl
      (words (xs := fun z => masked $live ($xs (8*$v+z))) h₀ h₁ h₂ h₃) ?_))

local macro "oEight " h:ident ht:ident hs:ident hl:ident ha:ident live:ident xs:ident
    j:num : tactic =>
  `(tactic| (
    oVector $h $ht $hs $hl $ha $live $xs $j 0
    oVector $h $ht $hs $hl $ha $live $xs $j 1
    oVector $h $ht $hs $hl $ha $live $xs $j 2
    oVector $h $ht $hs $hl $ha $live $xs $j 3
    oVector $h $ht $hs $hl $ha $live $xs $j 4
    oVector $h $ht $hs $hl $ha $live $xs $j 5
    oVector $h $ht $hs $hl $ha $live $xs $j 6
    oVector $h $ht $hs $hl $ha $live $xs $j 7))

local macro "oXor " ht:ident hs:ident v:num : tactic =>
  `(tactic| (
    iterate 2 refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $ht rfl rfl rfl rfl rfl (gen_xor (v := $v) $hs (by decide)) ?_))

local macro "oShift " ht:ident hs:ident v:num : tactic =>
  `(tactic| refine Go.alu $ht rfl rfl rfl rfl rfl (gen_add (v := $v) $hs (by decide)) ?_)

theorem oFirst (h : Setup k d) (hw : wp t < 4) (ha : a < 2^32)
    (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : Walk (env k d t) n 1533 m ((done t (i%3) 0 live a ++ base t r i) ++ b) q) :
    Walk (env k d t) (n+242) 1291 m
      ((vals64 0 (fun z => masked live (xs z)) ++ regs t (i%3) 0 live a ++ base t r i) ++ b)
      (Tree.oWrite t (i%3) 0 (factor live a) (fun z => masked live (xs z)) q) := by
  have ht := h.ofText t
  have hs : i%3 < 3 := Nat.mod_lt _ (by decide)
  have hl := flag hw
  have hf := factor_lt (live := live) ha
  oShift ht hs 1
  oShift ht hs 2
  oShift ht hs 3
  oShift ht hs 4
  oShift ht hs 5
  oShift ht hs 6
  oShift ht hs 7
  oXor ht hs 7
  oXor ht hs 6
  oXor ht hs 5
  oXor ht hs 4
  oXor ht hs 3
  oXor ht hs 2
  oXor ht hs 1
  oXor ht hs 0
  refine Go.alu ht rfl rfl rfl rfl rfl (send_test hw) ?_
  oEight h ht hs hl hf live xs 0
  cases live <;> refine carry 341 cont low rfl rfl ?_
  all_goals repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem oLater {j : Nat} (h : Setup k d) (hw : wp t < 4) (ha : a < 2^32)
    (hj : j = 1 ∨ j = 2 ∨ j = 3)
    (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : Walk (env k d t) n (loadPC j+171) m ((done t (i%3) j live a ++ base t r i) ++ b) q) :
    Walk (env k d t) (n+169) (loadPC j+2) m
      ((vals64 j (fun z => masked live (xs z)) ++ regs t (i%3) j live a ++ base t r i) ++ b)
      (Tree.oWrite t (i%3) j (factor live a) (fun z => masked live (xs z)) q) := by
  have ht := h.ofText t
  have hs : i%3 < 3 := Nat.mod_lt _ (by decide)
  have hl := flag hw
  have hf := factor_lt (live := live) ha
  rcases hj with rfl | rfl | rfl <;>
    refine Go.alu ht rfl rfl rfl rfl rfl (send_test hw) ?_
  · oEight h ht hs hl hf live xs 1
    cases live <;> refine carry 276 cont low rfl rfl ?_
    all_goals repeat' first | refine And.intro rfl ?_ | exact True.intro
  · oEight h ht hs hl hf live xs 2
    cases live <;> refine carry 276 cont low rfl rfl ?_
    all_goals repeat' first | refine And.intro rfl ?_ | exact True.intro
  · oEight h ht hs hl hf live xs 3
    refine carry 276 cont low rfl rfl ?_
    repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.Walk
