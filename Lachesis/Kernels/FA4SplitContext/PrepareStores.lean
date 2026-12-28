import Kernels.FA4SplitContext.PreparePlan

/-! # Decoded guard and publication of prepare's two per-request outputs

P157–165 write one word to each array in every active lane, regardless
of the values that earlier loads returned. Inactive lanes return. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m n : Nat} {c : FA4SplitContext.Call}
  {p f a : Launched} {b : Nat} {M : Buffer → List L}

def publication (c : FA4SplitContext.Call) (b r d : Nat) (M : Buffer → List L) : List (Entry L) :=
  if b < c.batch then [write 113 (M .blocks) r, write 115 (M .counts) d, last] else [last]

theorem disp {regs : Regs} {x v : Nat}
    (read : regs.lookup x = some v) (fit : v < 2^64) :
    opd 0 regs (.disp x 64 0) = some v := by
  rw [opd,read]
  change some (ofInt 64 (v + (0:Int))) = _
  rw [add_zero,ofInt_nat fit]

theorem fits (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (x : Buffer) (bound : 4*b < c.bytes x) : c.base x + 4*b < 2^64 := by
  obtain ⟨A,mem,_,hi⟩ := (H.arrays x).2
  have := ha.below A mem
  omega

set_option maxHeartbeats 1100000 in
theorem publish (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (lane : b < 32)
    (mem : b < c.batch → ∀ x ∈ [Buffer.blocks, .counts],
      env.bytes (.sp .global) 4 4 (c.base x + 4*b) = some (M x)) (r d : Nat) :
    Walk env (n+9) 109 m ((71,d)::stores c b r) (publication c b r d M) := by
  refine Go.alu (pc:=109) (ns:=[ind (b < c.batch)]) (w:=ind (¬ b < c.batch))
    text rfl rfl rfl rfl rfl ind_not ?_
  by_cases live : b < c.batch
  · rw [publication, if_pos live]
    have one := fits H ha (b:=b) .blocks (by change 4*b < 4*c.batch; omega)
    have two := fits H ha (b:=b) .counts (by change 4*b < 4*c.batch; omega)
    refine Go.past (pc:=110) (w:=ind (¬ b < c.batch)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (pc:=111) (ns:=[b,4]) (w:=4*b) text rfl rfl rfl rfl rfl
      ((mulWide32 true (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (pc:=112) (ns:=[c.base .blocks,4*b]) (w:=c.base .blocks+4*b)
      text rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt one)) ?_
    refine put (pc:=113) text rfl rfl (disp rfl one) rfl (mem live .blocks (by simp)) ?_
    refine Go.alu (pc:=114) (ns:=[c.base .counts,4*b]) (w:=c.base .counts+4*b)
      text rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt two)) ?_
    refine put (pc:=115) text rfl rfl (disp rfl two) rfl (mem live .counts (by simp)) ?_
    exact finish text
  · rw [publication, if_neg live]
    refine Go.taken (pc:=110) (w:=ind (¬ b < c.batch)) text rfl rfl rfl (ind_ne.mpr live) ?_
    exact Go.mono (finish (n:=n) text) (by omega)

/-- A lane reaching the actual shared load's continuation with the
correct work and key-block count emits the schedule used by forward. -/
theorem output (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (lane : b < 32)
    (mem : b < c.batch → ∀ x ∈ [Buffer.blocks, .counts],
      env.bytes (.sp .global) 4 4 (c.base x + 4*b) = some (M x))
    {r num : Nat} (hr : b < c.batch → r = c.m b) (hn : b < c.batch → num = c.n b) :
    Walk env 28 90 m ((8,148)::(91,c.work)::(66,num)::(9,c.splits)::stores c b r)
      (publication c b (c.m b) (c.count b) M) := by
  refine count (n:=9) H text b r num c.work fun d hd => ?_
  have eq : publication c b (c.m b) (c.count b) M = publication c b r d M := by
    unfold publication
    split
    next h => rw [hr h,hd h rfl (hn h)]
    next => rfl
  rw [eq]
  exact publish (n:=0) H ha text lane mem r d

end Lachesis.FA4SplitContext.Prepare
