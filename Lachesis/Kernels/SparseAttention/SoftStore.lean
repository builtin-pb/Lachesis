import Kernels.SparseAttention.Remember
import Kernels.SparseAttention.CancelReaders
import Proofs.Kit.Flow.Arith

/-! # Passing the other half of a score to its owner

Warps 0 and 2 exchange the first 32 heads. Warps 1 and 3 exchange
the rest. Each writes to its peer's area, then the pair meets. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Soft

def exchange (w l j : Nat) := 204800+4096*w+16*l+512*j
def peer (w : Nat) := w ^^^ 2
def sync (w : Nat) := if w%2 = 0 then Bar.even else Bar.odd

def quad (f : Nat → Nat) (j : Nat) :=
  cat 64 (cat 32 (f (4*j+3)) (f (4*j+2))) (cat 32 (f (4*j+1)) (f (4*j)))

theorem peer_lt {w : Nat} (hw : w < 4) : peer w < 4 :=
  (by decide : ∀ w < 4, peer w < 4) w hw

private theorem join (x y : Nat) :
    AluOp.apply (.or 64)
      [AluOp.apply (.shl 64) [AluOp.apply (.cvt 64 32 false) [x],32],
       AluOp.apply (.cvt 64 32 false) [y]] = cat 32 x y := by
  rw [a_shl (P := 2^32) rfl,a_cvt,a_cvt]
  rw [Nat.mod_eq_of_lt (by omega : x%2^32 < 2^64),Nat.mod_eq_of_lt (by omega : y%2^32 < 2^64),
    Nat.mul_comm,Nat.mod_eq_of_lt (by omega : 2^32*(x%2^32) < 2^64)]
  change (2^32*(x%2^32) ||| y%2^32) % 2^64 = _
  rw [← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt y (Nat.two_pow_pos 32))]
  unfold cat
  omega

private theorem join' (x y : Nat) :
    AluOp.apply (.or 64)
      [AluOp.apply (.cvt 64 32 false) [x],
       AluOp.apply (.shl 64) [AluOp.apply (.cvt 64 32 false) [y],32]] = cat 32 y x := by
  simpa only [AluOp.apply,Nat.or_comm] using join y x

end Soft
open Soft

def Tree.softStore (t : Thread k) (f : Nat → Nat) (q : Tree) : Tree :=
  (List.range 8).foldr (fun j =>
    store 16 [smBytesAt t.1 (exchange (peer (wp t)) (ln t) j) 16] [quad f j])
    (bar t 415 (sync (wp t)) q)

namespace Walk
variable {b : Regs} {n pc m : Nat} {q : Tree}

theorem keptMap {xs : List Nat} {f : Nat → Nat × Nat}
    (h : ∀ j ∈ xs, b.lookup (f j).1 = some (f j).2) : Keeps b (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (.head _),ih fun j hj => h j (.tail _ hj)⟩

theorem keptAppend {xs ys : Regs} (hx : Keeps b xs) (hy : Keeps b ys) : Keeps b (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons y ys ih => exact ⟨hx.1,ih hx.2⟩

private theorem storeQuad (h : Setup k d) {a : Src Nat} {v x j : Nat}
    (hw : wp t < 4) (hj : j < 8)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .st .weak (.sp .shared) 16 (.disp x 32 0) [a]))
    (ha : b.lookup x = some (adr (exchange (peer (wp t)) (ln t) j)))
    (hv : opd 0 b a = some v)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b
      (Tree.store 16 [smBytesAt t.1 (exchange (peer (wp t)) (ln t) j) 16] [v] q) := by
  have hp' := peer_lt hw
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  let o := exchange (peer (wp t)) (ln t) j
  have hb : o+16 ≤ smBytes := by unfold o exchange smBytes; omega
  have al : o%16 = 0 := by unfold o exchange; omega
  refine store h (a := adr o) hp hc ?_ ?_ ?_ cont
  · have ho : adr o < 2^32 := by unfold adr; unfold smBytes at hb; omega
    rw [opd,ha]
    change some (ofInt 32 (((adr o) : Int) + 0)) = _
    rw [add_zero,ofInt_nat ho]
  · rw [vals,hv,vals]
  · rw [List.length_singleton,Env.elems_one,h.bytesOwn t (.inl rfl) hb (by decide) al (by decide)]
    rfl

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem softStore (h : Setup k d) {f : Nat → Nat} (hw : wp t < 4)
    (live : ∀ x v, b.lookup x = some v → x < 333)
    (warp : b.lookup 7 = some (wp t))
    (src : ∀ j < 32, b.lookup (172+j) = some (f j))
    (addr : ∀ j < 8, b.lookup (221-j) = some (adr (exchange (peer (wp t)) (ln t) j)))
    (cont : Walk (env k d t) n 416 (m+1) b q) :
    Walk (env k d t) (n+84) 332 m b (Tree.softStore t f q) := by
  have T := h.ofText t
  let args := (7,wp t)::((List.range 32).map fun j => (172+j,f j)) ++
    ((List.range 8).map fun j => (221-j,adr (exchange (peer (wp t)) (ln t) j)))
  have known : Keeps b args := by
    have hsrc := keptMap (b := b) (xs := List.range 32) (f := fun j => (172+j,f j))
      (fun j hj => src j (List.mem_range.mp hj))
    have hadd := keptMap (b := b) (xs := List.range 8)
      (f := fun j => (221-j,adr (exchange (peer (wp t)) (ln t) j)))
      (fun j hj => addr j (List.mem_range.mp hj))
    exact ⟨warp,keptAppend hsrc hadd⟩
  refine expose args live known fun live' back => ?_
  iterate 8
    iterate 6 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (Soft.join _ _) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (Soft.join' _ _) ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine storeQuad h hw (by decide) rfl rfl rfl rfl ?_
  have id : AluOp.apply (.add 32) [AluOp.apply (.and 32) [wp t,1],9] =
      (sync (wp t)).id.val := by
    exact (by decide : ∀ w < 4, AluOp.apply (.add 32) [AluOp.apply (.and 32) [w,1],9] =
      (sync w).id.val) _ hw
  have cnt : (sync (wp t)).count = 64 := by unfold sync; split <;> rfl
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl id ?_
  refine Go.alu T rfl rfl rfl rfl rfl cnt.symm ?_
  refine bar h rfl rfl rfl rfl ?_
  exact carry 75 (keep := []) (back (keep := []) cont) live' rfl rfl trivial

end Walk
end Lachesis.SparseAttention
