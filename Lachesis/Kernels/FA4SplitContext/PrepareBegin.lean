import Kernels.FA4SplitContext.PrepareEntry
import Kernels.FA4SplitContext.PreparePrefix

/-! # Warp setup, the shared word, and the global queue's initial value

The scheduled grid is exactly one CTA of 32. Its shared base comes
from the compiled instruction and register 31 becomes the lane number. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m n : Nat} {regs : Regs} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched} {b : Nat}
  {M : Buffer → List L} {W : List L}

def loaded (c : FA4SplitContext.Call) (p : Launched) (b : Nat) : Regs :=
  [(4,0), (5,c.base .cuQ), (6,c.base .cuK), (7,c.batch), (8,148), (9,c.splits),
   (10,(p.ℓ.arg 8).field 8 1), (11,(p.ℓ.arg 8).field 9 1), (12,(p.ℓ.arg 8).field 4 4),
   (13,(p.ℓ.arg 10).field 8 1), (14,(p.ℓ.arg 10).field 9 1), (15,(p.ℓ.arg 10).field 4 4),
   (16,c.base .counter), (17,c.base .blocks), (18,c.base .counts)] ++ initial b

def handed : Entry L where
  pc := 15
  shape _ r := ∃ b, r = ⟨[[.launchDependents b]], []⟩

theorem launch (text : OfText env scheduler.line 117 0)
    (next : Walk env n 16 m regs tail) :
    Walk env (n+1) 15 m regs (handed :: tail) := by
  refine act text rfl (i:=.launchDependents) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨u,d,h⟩
  cases h
  exact ⟨⟨_,rfl⟩,fun _ => ⟨_,_,hs.next,next⟩⟩

def zeros (b pc : Nat) (bytes : List L) :=
  if b = 0 then [write pc bytes 0] else []

def throughIndex (env : Env Reg L) (b : Nat) (M : Buffer → List L) (W : List L) (tail : List (Entry L)) :=
  exchange env 14 (fun _ => 1024) :: handed :: exchange env 18 (fun _ => 0) ::
    (zeros b 22 W ++ barrier env 24 :: (zeros b 26 (M .counter) ++ tail))

def afterParams (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  throughIndex env b M W (fromQ env c b M W)

def indexed (c : FA4SplitContext.Call) (p : Launched) (b : Nat) : Regs :=
  (26,b)::(24,0)::(22,b)::(20,1024)::loaded c p b

private theorem index (text : OfText env scheduler.line 117 0) (G : Layout env c b M W)
    (next : Walk env 88 30 m ((5,c.base .cuQ)::queryInput c p b) tail) :
    Walk env 91 27 m (indexed c p b) tail := by
  have hb : b < 32 := G.lane ▸ env.lane.isLt
  refine Go.alu (pc:=27) (ns:=[0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=28) (ns:=[0,0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=29) (ns:=[0,31,b]) (w:=b) text rfl rfl rfl rfl rfl
    (by rw [a_mad,zero_mul,zero_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.sel (b':=(5,c.base .cuQ)::queryInput c p b)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  exact next

private theorem clear (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W)
    (next : Walk env 88 30 (m+1) ((5,c.base .cuQ)::queryInput c p b) tail) :
    Walk env 95 23 m (indexed c p b)
      (barrier env 24 :: (zeros b 26 (M .counter) ++ tail)) := by
  have hb : b < 32 := G.lane ▸ env.lane.isLt
  have last := index text G next
  refine Go.alu (pc:=23) (ns:=[b,0]) (w:=ind (b ≠ 0)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show b < 2^32 by omega)]; rfl) ?_
  refine sync (pc:=24) text G.peers rfl rfl ?_
  by_cases lead : b = 0
  · rw [zeros,if_pos lead,List.singleton_append]
    have bound := fits H ha (b:=0) .counter (by change 0 < 4; decide)
    rw [Nat.add_zero] at bound
    refine Go.past (pc:=25) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine put (pc:=26) text rfl rfl (disp rfl bound) rfl G.counter ?_
    exact Go.sel (b':=indexed c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ last
  · rw [zeros,if_neg lead,List.nil_append]
    refine Go.taken (pc:=25) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_ne.mpr lead) ?_
    exact Go.sel (b':=indexed c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      (Go.mono last (by decide))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem startWarp (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W)
    (next : Walk env 88 30 3 ((5,c.base .cuQ)::queryInput c p b) tail) :
    Walk env 105 13 0 (loaded c p b) (throughIndex env b M W tail) := by
  have hb : b < 32 := G.lane ▸ env.lane.isLt
  have last := clear (m:=2) H ha text G next
  have root : shflSrc .idx env.lane 0 31 = (0,true) := by simp [shflSrc]
  refine Go.alu (pc:=13) (ns:=[1024]) (w:=1024) text rfl rfl rfl rfl rfl rfl ?_
  refine shuffle (pc:=14) (j:=0) (inRange:=true) text (fun _ => 1024)
    rfl rfl rfl rfl root (by decide) ?_
  refine launch text ?_
  refine Go.alu (pc:=16) (ns:=[b]) (w:=b) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=17) (ns:=[0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine shuffle (pc:=18) (j:=0) (inRange:=true) text (fun _ => 0)
    rfl rfl rfl rfl root (by decide) ?_
  refine Go.alu (pc:=19) (ns:=[b]) (w:=b) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=20) (ns:=[b,0]) (w:=ind (b ≠ 0)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show b < 2^32 by omega)]; rfl) ?_
  by_cases lead : b = 0
  · rw [zeros,if_pos lead,List.singleton_append]
    refine Go.past (pc:=21) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine put (pc:=22) text rfl rfl rfl rfl G.shared ?_
    exact Go.sel (b':=indexed c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ last
  · rw [zeros,if_neg lead,List.nil_append]
    refine Go.taken (pc:=21) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_ne.mpr lead) ?_
    exact Go.sel (b':=indexed c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      (Go.mono last (by decide))

theorem beginWarp (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W) :
    Walk env 105 13 0 (loaded c p b) (afterParams env c b M W) :=
  startWarp H ha text G (prefixQ H ha text G)

end Lachesis.FA4SplitContext.Prepare
