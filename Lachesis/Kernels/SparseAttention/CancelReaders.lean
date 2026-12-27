import Kernels.SparseAttention.CancelRead

/-! # Response continuations of the five work roles

One script follows the common tail through its acknowledgment. The
softmax warps drain their stores on failure. The other roles exit.
The MMA issuer also restores its tile count after the extra PV pass.
-/

namespace Lachesis.SparseAttention.Walk
open Front Flow
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {n pc m p seat raw : Nat} {next : Option Nat} {b : Regs} {q : Tree}

theorem low {bound : Nat} (h : b.all (fun z => z.1 < bound) = true) :
    ∀ x v, b.lookup x = some v → x < bound := by
  intro x v hx
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hx
  exact of_decide_eq_true (List.all_eq_true.mp h (x,v) (by simp))

/-- As in GatedDelta.Select. Among the temporary registers only the ones
retained by the continuation can shadow the old frame. -/
theorem carry {base keep : Regs} {bound : Nat} (cut : Nat)
    (cont : Walk (env k d t) n pc m (keep ++ base) q)
    (live : ∀ x v, base.lookup x = some v → x < bound)
    (fresh : (b.take cut).all (fun z => decide (bound ≤ z.1) || (keep.lookup z.1).isSome) = true)
    (tail : b.drop cut = base) (saved : Keeps b keep) :
    Walk (env k d t) n pc m b q := by
  intro s hs
  refine cont s ⟨hs.pc, hs.mt, ?_, trivial⟩
  intro x v hx
  apply hs.kn
  rw [List.lookup_append] at hx
  cases h : keep.lookup x with
  | some y =>
    rw [h, Option.some_or] at hx
    cases hx
    exact saved.lookup h
  | none =>
    rw [h, Option.none_or] at hx
    have hi := live x v hx
    have key : (b.take cut).lookup x = none := by
      cases hv : (b.take cut).lookup x with
      | none => rfl
      | some y =>
        obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp hv
        have hf := List.all_eq_true.mp fresh (x,y) (by rw [he]; simp)
        simp [h, Nat.not_le_of_lt hi] at hf
    rw [← List.take_append_drop cut b, List.lookup_append, key, Option.none_or, tail]
    exact hx

local macro "read_response" h:term:max ht:term:max p:term:max a:term:max next:ident : tactic =>
  `(tactic| (
    iterate 3 refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
    refine wait $h rfl rfl rfl rfl rfl (by decide) (response_phase $p) ?_
    refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
    refine interpret $h $a (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
    cases $next:ident <;> (
      refine Go.alu $ht rfl rfl rfl rfl rfl (flip_phase $p) ?_
      refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
      refine arrive $h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
      refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_)))

local macro "carry_regs" n:term:max cut:term:max cont:term:max live:term:max : tactic =>
  `(tactic| (
    refine Go.mono (n := $n) ?_ (by omega)
    refine carry $cut $cont $live rfl rfl ?_
    repeat' first | exact True.intro | refine And.intro rfl ?_))

theorem responseMask (h : Setup k d) (ans : clcAnswer k.clusters raw = some next)
    (live : ∀ x v, b.lookup x = some v → x < 3125)
    (cont : Walk (env k d t) n (if next.isSome then 2838 else 3210) m
      (((3013,(p+1)%2)::(next.toList.map fun j => (3006,j))) ++ b) q) :
    Walk (env k d t) (n+18) 2947 m ((3013,p%2)::b) (Tree.response t.1 p seat raw q) := by
  have T := h.ofText t
  read_response h T p ans next
  · refine Go.taken T rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    carry_regs n 13 cont live
  · refine Go.past T rfl rfl rfl rfl ?_
    refine Go.jump T rfl rfl ?_
    carry_regs n 16 cont live

theorem responseGather (h : Setup k d) (ans : clcAnswer k.clusters raw = some next)
    (live : ∀ x v, b.lookup x = some v → x < 2681)
    (cont : Walk (env k d t) n (if next.isSome then 2165 else 3210) m
      (((2504,(p+1)%2)::(next.toList.map fun j => (2497,j))) ++ b) q) :
    Walk (env k d t) (n+18) 2406 m ((2504,p%2)::b) (Tree.response t.1 p seat raw q) := by
  have T := h.ofText t
  read_response h T p ans next
  · refine Go.taken T rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    carry_regs n 13 cont live
  · refine Go.past T rfl rfl rfl rfl ?_
    refine Go.jump T rfl rfl ?_
    carry_regs n 16 cont live

theorem responseSoftmax (h : Setup k d) (ans : clcAnswer k.clusters raw = some next)
    (live : ∀ x v, b.lookup x = some v → x < 2478)
    (cont : Walk (env k d t) n (if next.isSome then 151 else 2145) m
      (((102,(p+1)%2)::(next.toList.map fun j => (85,j))) ++ b) q) :
    Walk (env k d t) (n+18) 2129 m ((102,p%2)::b) (Tree.response t.1 p seat raw q) := by
  have T := h.ofText t
  read_response h T p ans next
  · refine Go.past T rfl rfl rfl rfl ?_
    carry_regs n 13 cont live
  · refine Go.taken T rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    carry_regs n 16 cont live

theorem responseRotary (h : Setup k d) (ans : clcAnswer k.clusters raw = some next)
    (live : ∀ x v, b.lookup x = some v → x < 3341)
    (cont : Walk (env k d t) n (if next.isSome then 3064 else 3210) m
      (((3227,(p+1)%2)::(next.toList.map fun j => (3204,j))) ++ b) q) :
    Walk (env k d t) (n+18) 3194 m ((3227,p%2)::b) (Tree.response t.1 p seat raw q) := by
  have T := h.ofText t
  read_response h T p ans next
  · refine Go.past T rfl rfl rfl rfl ?_
    carry_regs n 13 cont live
  · refine Go.taken T rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    carry_regs n 16 cont live

theorem responseMma (h : Setup k d) {i : Nat} (ans : clcAnswer k.clusters raw = some next)
    (live : ∀ x v, b.lookup x = some v → x < 2992)
    (cont : Walk (env k d t) n (if next.isSome then 2468 else 3210) m
      (((2736,(p+1)%2)::(2735,i)::(2821,i)::(next.toList.map fun j => (2702,j))) ++ b) q) :
    Walk (env k d t) (n+18) 2809 m ((2736,p%2)::(2821,i)::b) (Tree.response t.1 p seat raw q) := by
  have T := h.ofText t
  read_response h T p ans next
  · refine Go.alu T rfl rfl rfl rfl rfl (w := i) rfl ?_
    refine Go.taken T rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    carry_regs n 15 cont live
  · refine Go.alu T rfl rfl rfl rfl rfl (w := i) rfl ?_
    refine Go.past T rfl rfl rfl rfl ?_
    refine Go.jump T rfl rfl ?_
    carry_regs n 18 cont live

end Lachesis.SparseAttention.Walk
