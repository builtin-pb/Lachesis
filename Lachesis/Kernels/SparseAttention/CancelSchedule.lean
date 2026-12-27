import Kernels.SparseAttention.CancelRead
import Kernels.SparseAttention.Input
import Kernels.SparseAttention.Arithmetic

/-! # Warp 9 lane 8

PC 2966 starts the scheduler. It loads each length, waits for the
preceding acknowledgments, fences, issues one request and expects its
16 bytes. The first failed response goes directly to exit. -/

namespace Lachesis.SparseAttention
open Front Flow
set_option maxRecDepth 4096

namespace Tree

def schedule (c p raw : Nat) (q : Tree) : Tree :=
  wait c 229632 p <|
    fence (.proxy (.sp .shared)) <|
      request c p <|
        arrive c 229624 p 0 16 <|
          response c p 265 raw q

def scheduler (k : KLaunch) (c : Nat) : Nat → Nat → List Nat → Tree
  | _, _, [] => exit
  | r, p, raw::xs =>
    length k r <| schedule c p raw <|
      scheduler k c ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) xs

end Tree

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m r p raw : Nat} {q : Tree}

private def schedulerRegs (k : KLaunch) (r p : Nat) : Regs :=
  [(3141,p%2), (3140,Arr.len.addr k), (3139,r)]

private theorem earlier (p : Nat) :
    Phase.odd .parity (AluOp.apply .selp [1,0,AluOp.apply (.setp .eq 32 false) [p%2,0]]) =
      (p%2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one p with h|h <;> rw [h] <;> rfl

private theorem schedule (h : Setup k d) {next : Option Nat}
    (ans : clcAnswer k.clusters raw = some next)
    (cont : match next with
      | none => q = Tree.exit
      | some j => Walk (env k d t) n 2969 m (schedulerRegs k j (p+1)) q) :
    Walk (env k d t) (n+30) 2974 m (schedulerRegs k r p) (Tree.schedule t.1 p raw q) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 1024) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr 229632) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (earlier p) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr 230688) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr 229624) rfl ?_
  refine fence h rfl rfl ?_
  refine request h rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 16) rfl ?_
  refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase p) ?_
  refine interpret h ans (by decide) rfl rfl rfl rfl rfl rfl (by decide) rfl ?_
  cases next with
  | none =>
    change q = Tree.exit at cont
    subst q
    refine Go.alu T rfl rfl rfl rfl rfl (flip_phase p) ?_
    refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
    refine Go.taken T rfl rfl rfl (by decide) ?_
    exact exit h rfl rfl
  | some j =>
    refine Go.alu T rfl rfl rfl rfl rfl (flip_phase p) ?_
    refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Go.past T rfl rfl rfl rfl ?_
    refine Go.jump T rfl rfl ?_
    exact Go.sel (b' := schedulerRegs k j (p+1)) ⟨rfl,rfl,rfl,trivial⟩
      (Go.mono (n := n) cont (by omega))

/-- PCs 2969–2973. Even though the length is dead, the read must
still be in bounds for every row granted by the scheduler. -/
private theorem schedulerLoad (h : Setup k d) (hr : r < rows k)
    (cont : Walk (env k d t) n 2974 m (schedulerRegs k r p) q) :
    Walk (env k d t) (n+5) 2969 m (schedulerRegs k r p) (Tree.length k r q) := by
  have T := h.ofText t
  have ha := h.area .len
  simp only [Arr.size] at ha
  have hl : Arr.len.addr k + 4*r < 2^64 := by omega
  have nz : AluOp.apply (.setp .eq 64 false) [Arr.len.addr k,0] = 0 := by
    rw [a_eq, Nat.mod_eq_of_lt (by omega : Arr.len.addr k < 2^64)]
    exact ind_zero h.host.lengths
  refine Go.alu T rfl rfl rfl rfl rfl nz ?_
  refine Go.past T rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_offset hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt hl)) ?_
  refine length h hr rfl rfl ?_ (Go.sel (b' := schedulerRegs k r p) ⟨rfl,rfl,rfl,trivial⟩ cont)
  change some (ofInt 64 (((Arr.len.addr k + 4*r : Nat) : ℤ) + 0)) = _
  rw [add_zero, ofInt_nat hl]

theorem schedulerRows (h : Setup k d) {xs : List Nat} (jobs : Jobs k r xs)
    (hr : r < rows k) (p : Nat) :
    Walk (env k d t) (40*xs.length) 2969 m (schedulerRegs k r p)
      (Tree.scheduler k t.1 r p xs) := by
  induction jobs generalizing p with
  | stop _ ans =>
    rw [Tree.scheduler, ans]
    refine Go.mono (n := 0+30+5) (schedulerLoad h hr (schedule h ans ?_)) (by simp)
    rfl
  | @next r raw j rest _ ans valid _ ih =>
    rw [Tree.scheduler, ans]
    refine Go.mono (n := 40*rest.length+30+5) (schedulerLoad h hr (schedule h ans ?_)) ?_
    · exact ih valid (p+1)
    · rw [List.length_cons]; omega

theorem scheduler (h : Setup k d) {xs : List Nat} (jobs : Jobs k t.1 xs) :
    Walk (env k d t) (40*xs.length + 5) 2966 m [(1,t.1),(3,2^18)]
      (Tree.param k 72 8 (Tree.scheduler k t.1 t.1 0 xs)) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl (w := t.1) rfl ?_
  refine param h (o := 72) rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  exact Go.sel (b' := schedulerRegs k t.1 0) ⟨rfl,rfl,rfl,trivial⟩
    (Go.mono (schedulerRows h jobs (h.cta t) 0) (by omega))

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.scheduler
