import Kernels.FA4SplitContext.PrepareSums
import Kernels.FA4SplitContext.PrepareBarrier
import Kernels.FA4SplitContext.PrepareStores
import Kernels.FA4SplitContext.PrepareRead

/-! # From masked products to the per-request stores

P131–136 form the one warp's scalar publication. Lane zero alone
executes the atomic, all lanes join the second barrier, then each
reads the same shared word. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m : Nat}
  {c : FA4SplitContext.Call} {p f a : Launched} {b r num : Nat}
  {M : Buffer → List L} {W : List L}

structure Layout (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L)
    (W : List L) : Prop where
  lane : env.lane.val = b
  size : env.ctaSize = 32
  peers : env.peers full = 32
  shared : env.bytes (.sp .shared) 4 4 1024 = some W
  counter : env.bytes (.sp .global) 4 4 (c.base .counter) = some (M .counter)
  prefixWords : b ≤ c.batch → ∀ x ∈ [Buffer.cuQ, .cuK],
    env.bytes (.sp .global) 4 4 (c.base x + 4*b) = some (M x)
  outputs : b < c.batch → ∀ x ∈ [Buffer.blocks, .counts],
    env.bytes (.sp .global) 4 4 (c.base x + 4*b) = some (M x)

def ending (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  barrier env 88 :: read 89 W c.work :: publication c b (c.m b) (c.count b) M

def increments (c : FA4SplitContext.Call) (b : Nat) (W : List L) :=
  if b = 0 then [total W c.work] else []

def results (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  rounds env c ++ (increments c b W ++ ending env c b M W)

theorem finishSum (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W)
    (hr : b < c.batch → r = c.m b) (hn : b < c.batch → num = c.n b) :
    Walk env 43 75 m (beforeSums c b r num (c.subtotal 0 b)) (results env c b M W) := by
  have fit : c.work < 2^32 := H.work_bounds.2.trans_lt (by decide)
  have lane : b < 32 := G.lane ▸ env.lane.isLt
  have last : Walk env 30 88 (m+5) (reduced c b r num c.work) (ending env c b M W) := by
    refine sync (pc:=88) text G.peers rfl rfl ?_
    refine get (pc:=89) text rfl rfl rfl G.shared fit ?_
    refine Go.sel (b':=(8,148)::(91,c.work)::(66,num)::(9,c.splits)::stores c b r)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
    exact output H ha text lane G.outputs hr hn
  refine sums H text G.lane ?_
  refine Go.alu (pc:=85) (ns:=[b,0]) (w:=ind (b ≠ 0)) text rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ne,Nat.mod_eq_of_lt (show b < 2^32 by omega)]; rfl
  by_cases leader : b = 0
  · rw [increments,if_pos leader,List.singleton_append]
    refine Go.past (pc:=86) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine atomic text rfl rfl G.shared fit fun _ =>
      Go.sel (b':=reduced c b r num c.work) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ last
  · rw [increments,if_neg leader,List.nil_append]
    refine Go.taken (pc:=86) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_ne.mpr leader) ?_
    exact Go.sel (b':=reduced c b r num c.work)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (Go.mono last (by decide))

end Lachesis.FA4SplitContext.Prepare
