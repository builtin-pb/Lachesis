import Kernels.FA4SplitContext.PrepareTotal

/-! # Adjacent prefix words at P74–101

The guard is inclusive. The last active request needs the endpoint
offered by lane batch, which exists because the batch is at most four.
Never ask an out-of-range lane for a prefix word. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m : Nat}
  {c : FA4SplitContext.Call} {p f a : Launched} {b r : Nat}
  {M : Buffer → List L} {W : List L}

def supplied (c : FA4SplitContext.Call) (lengths : Nat → Nat) (j : Nat) :=
  if j ≤ c.batch then lengths j else 0

def fetch (c : FA4SplitContext.Call) (b pc : Nat) (words : List L) (lengths : Nat → Nat) :=
  if b ≤ c.batch then [read pc words (lengths b)] else []

def neighbor (b : Nat) := if b + 1 < 32 then b+1 else b

theorem down : ∀ b < 32,
    shflSrc .down b 1 31 = (neighbor b,decide (b+1 < 32)) ∧ neighbor b < 32 := by decide +kernel

theorem nearby (H : Host c p f a) (hb : b < c.batch) (g : Nat → Nat) :
    supplied c g b = g b ∧ supplied c g (neighbor b) = g (b + 1) := by
  have := H.batch_le
  simp [supplied,neighbor,hb.le,show b+1 < 32 by omega,show b+1 ≤ c.batch from hb]

theorem small (H : Host c p f a) (b : Nat) :
    supplied c c.q b < 2^32 ∧ supplied c c.k b < 2^32 := by
  unfold supplied
  split
  next h =>
    have upper := H.prefix_mono h le_rfl
    exact ⟨upper.1.trans_lt (H.queries_le.trans_lt (by decide)),
      upper.2.trans_lt (H.selection.2.2.2.2.trans_lt (by decide))⟩
  next => decide

theorem gt (H : Host c p f a) (hb : b < 32) :
    AluOp.apply (.setp .gt 32 true) [b,c.batch] = ind (c.batch < b) := by
  have := H.batch_le
  rw [a_gts, toInt_small (by omega), toInt_small (by omega)]
  simp only [Int.ofNat_lt]

def fromK (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  fetch c b 54 (M .cuK) c.k ++ exchange env 55 (supplied c c.k) :: results env c b M W

def fromQ (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  fetch c b 35 (M .cuQ) c.q ++ exchange env 37 (supplied c c.q) :: fromK env c b M W

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prefixK (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W)
    (hr : b < c.batch → r = c.m b) :
    Walk env 68 50 m ((6,c.base .cuK)::(36,ind (c.batch < b))::forK c p b r)
      (fromK env c b M W) := by
  have hb : b < 32 := G.lane ▸ env.lane.isLt
  have k : Walk env 63 55 m ((51,supplied c c.k b)::forK c p b r)
      (exchange env 55 (supplied c c.k) :: results env c b M W) := by
    refine shuffle (pc:=55) (j:=neighbor b) (inRange:=decide (b+1 < 32)) text
      (supplied c c.k) rfl rfl rfl (by rw [G.lane,Nat.mod_eq_of_lt (small H b).2])
      (by rw [G.lane]; exact (down b hb).1) (down b hb).2 ?_
    refine Go.sel (b':=(51,supplied c c.k b)::(54,supplied c c.k (neighbor b))::forK c p b r)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
    refine keys H text _ _ _ _ fun num z hn hz => ?_
    rw [hz hr (fun live => nearby H live c.k)]
    exact finishSum H ha text G hr (fun live => hn live (nearby H live c.k).1 (nearby H live c.k).2)
  refine Go.alu (pc:=50) (ns:=[0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold fromK fetch
  by_cases live : b ≤ c.batch
  · rw [if_pos live,List.singleton_append]
    have fit := (small H b).2
    rw [supplied,if_pos live] at fit
    have top := fits H ha (b:=b) .cuK (by change 4*b < 4*(c.batch+1); omega)
    refine Go.past (pc:=51) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (pc:=52) (ns:=[b,4]) (w:=4*b) text rfl rfl rfl rfl rfl
      ((mulWide32 true (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (pc:=53) (ns:=[c.base .cuK,4*b]) (w:=c.base .cuK+4*b) text rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt top)) ?_
    refine get (pc:=54) text rfl rfl (disp rfl top) (G.prefixWords live .cuK (by simp)) fit ?_
    rw [show supplied c c.k b = c.k b from if_pos live] at k
    exact Go.sel (b':=(51,c.k b)::forK c p b r)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ k
  · rw [if_neg live,List.nil_append]
    refine Go.taken (pc:=51) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    rw [show supplied c c.k b = 0 from if_neg live] at k
    exact Go.sel (b':=(51,0)::forK c p b r)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (Go.mono k (by decide))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prefixQ (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W) :
    Walk env 88 30 m ((5,c.base .cuQ)::queryInput c p b) (fromQ env c b M W) := by
  have hb : b < 32 := G.lane ▸ env.lane.isLt
  have k : Walk env 82 36 m ((33,supplied c c.q b)::queryInput c p b)
      (exchange env 37 (supplied c c.q) :: fromK env c b M W) := by
    refine Go.alu (pc:=36) (ns:=[b,c.batch]) (w:=ind (c.batch < b))
      text rfl rfl rfl rfl rfl (gt H hb) ?_
    refine shuffle (pc:=37) (j:=neighbor b) (inRange:=decide (b+1 < 32)) text
      (supplied c c.q) rfl rfl rfl (by rw [G.lane,Nat.mod_eq_of_lt (small H b).1])
      (by rw [G.lane]; exact (down b hb).1) (down b hb).2 ?_
    refine Go.sel (b':=(33,supplied c c.q b)::(37,supplied c c.q (neighbor b))::
        (36,ind (c.batch < b))::queryInput c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
    refine query H text hb _ _ fun r hr => ?_
    exact prefixK H ha text G (fun live => hr live (nearby H live c.q).1 (nearby H live c.q).2)
  refine Go.alu (pc:=30) (ns:=[b,c.batch]) (w:=ind (c.batch < b))
    text rfl rfl rfl rfl rfl (gt H hb) ?_
  refine Go.alu (pc:=31) (ns:=[0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold fromQ fetch
  by_cases live : b ≤ c.batch
  · rw [if_pos live,List.singleton_append]
    have fit := (small H b).1
    rw [supplied,if_pos live] at fit
    have top := fits H ha (b:=b) .cuQ (by change 4*b < 4*(c.batch+1); omega)
    refine Go.past (pc:=32) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (pc:=33) (ns:=[b,4]) (w:=4*b) text rfl rfl rfl rfl rfl
      ((mulWide32 true (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (pc:=34) (ns:=[c.base .cuQ,4*b]) (w:=c.base .cuQ+4*b) text rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt top)) ?_
    refine get (pc:=35) text rfl rfl (disp rfl top) (G.prefixWords live .cuQ (by simp)) fit ?_
    rw [show supplied c c.q b = c.q b from if_pos live] at k
    exact Go.sel (b':=(33,c.q b)::queryInput c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ k
  · rw [if_neg live,List.nil_append]
    refine Go.taken (pc:=32) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    rw [show supplied c c.q b = 0 from if_neg live] at k
    exact Go.sel (b':=(33,0)::queryInput c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (Go.mono k (by decide))

end Lachesis.FA4SplitContext.Prepare
