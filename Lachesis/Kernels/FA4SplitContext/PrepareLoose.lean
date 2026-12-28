import Kernels.FA4SplitContext.PrepareFree

/-! # The same publication addresses whatever was loaded -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m n : Nat}
  {c : FA4SplitContext.Call} {p f a : Launched} {b r num z : Nat}
  {M : Buffer → List L} {W : List L}

def anyStore (pc : Nat) (bytes : List L) : Entry L where
  pc := pc
  shape m r := ∃ v, (write pc bytes v).shape m r

def anyTotal (bytes : List L) : Entry L where
  pc := 87
  shape m r := ∃ w, (total bytes w).shape m r

def effects (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  barrier env 88 :: unknown 89 W ::
    if b < c.batch then [anyStore 113 (M .blocks),anyStore 115 (M .counts),last] else [last]

def modified (b : Nat) (W : List L) := if b = 0 then [anyTotal W] else []

def loose (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  sending env 75 :: sending env 77 :: sending env 79 :: sending env 81 :: sending env 83 ::
    (modified b W ++ effects env c b M W)

private theorem stores_any (pc v : Nat) (bytes : List L) {es ys : List (Entry L)}
    (h : Wider es ys) : Wider (write pc bytes v :: es) (anyStore pc bytes :: ys) :=
  .cons rfl (fun _ _ h => ⟨⟨v,h⟩,Iff.rfl⟩) h

private theorem any_end (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W) (w : Nat) :
    Walk env 30 88 m (reduced c b r num w) (effects env c b M W) := by
  have lane : b < 32 := G.lane ▸ env.lane.isLt
  refine sync (pc:=88) text G.peers rfl rfl ?_
  refine anyRead (pc:=89) text rfl rfl rfl G.shared fun u => ?_
  refine Go.sel (b':=(8,148)::(91,u)::(66,num)::(9,c.splits)::stores c b r)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  refine count H text b r num u fun d _ => ?_
  refine Wider.walk ?_ (publish (n:=0) H ha text lane G.outputs r d)
  unfold publication
  split
  · exact stores_any _ _ _ (stores_any _ _ _ (.refl _))
  · exact .refl _

private theorem any_total (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W)
    (w : Nat) (fit : w < 2^32) :
    Walk env 33 85 m (reduced c b r num w) (modified b W ++ effects env c b M W) := by
  have lane : b < 32 := G.lane ▸ env.lane.isLt
  have last := any_end (r:=r) (num:=num) (m:=m) H ha text G w
  refine Go.alu (pc:=85) (ns:=[b,0]) (w:=ind (b ≠ 0)) text rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ne,Nat.mod_eq_of_lt (show b < 2^32 by omega)]; rfl
  by_cases leader : b = 0
  · rw [modified,if_pos leader,List.singleton_append]
    refine Go.past (pc:=86) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine Wider.walk (es:=total W w :: effects env c b M W)
      (.cons rfl (fun _ _ h => ⟨⟨w,h⟩,Iff.rfl⟩) (.refl _)) ?_
    refine atomic text rfl rfl G.shared fit fun _ =>
      Go.sel (b':=reduced c b r num w) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ last
  · rw [modified,if_neg leader,List.nil_append]
    refine Go.taken (pc:=86) (w:=ind (b ≠ 0)) text rfl rfl rfl (ind_ne.mpr leader) ?_
    exact Go.sel (b':=reduced c b r num w)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (Go.mono last (by decide))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem any_sum (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W) :
    Walk env 43 75 m (beforeSums c b r num z) (loose env c b M W) := by
  have plus (x y : Nat) : ∃ v, AluOp.gives (.add 32) [x,y] v :=
    ⟨_, (gives_apply rfl).mpr rfl⟩
  refine anySend (pc:=75) (val:=z) text rfl rfl rfl fun y0 _ => ?_
  refine Go.any (pc:=76) (ns:=[y0,z]) text rfl rfl rfl rfl (plus _ _) fun z1 _ => ?_
  refine anySend (pc:=77) (val:=z1) text rfl rfl rfl fun y1 _ => ?_
  refine Go.any (pc:=78) (ns:=[z1,y1]) text rfl rfl rfl rfl (plus _ _) fun z2 _ => ?_
  refine anySend (pc:=79) (val:=z2) text rfl rfl rfl fun y2 _ => ?_
  refine Go.any (pc:=80) (ns:=[z2,y2]) text rfl rfl rfl rfl (plus _ _) fun z3 _ => ?_
  refine anySend (pc:=81) (val:=z3) text rfl rfl rfl fun y3 _ => ?_
  refine Go.any (pc:=82) (ns:=[z3,y3]) text rfl rfl rfl rfl (plus _ _) fun z4 _ => ?_
  refine anySend (pc:=83) (val:=z4) text rfl rfl rfl fun y4 _ => ?_
  refine Go.alu (pc:=84) (ns:=[z4,y4]) (w:=(z4+y4)%2^32) text rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.sel (b':=reduced c b r num ((z4+y4)%2^32))
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  exact any_total H ha text G _ (Nat.mod_lt _ (by decide))

end Lachesis.FA4SplitContext.Prepare
