import Kernels.FA4SplitContext.PrepareLoose

/-! # Unrestricted memory replies

Until both prefix reads are justified independently of this simulation,
take every reply. A load leaves the lane's number, and thus the
publication addresses and active predicate, unchanged. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m : Nat}
  {c : FA4SplitContext.Call} {p f a : Launched} {b r : Nat}
  {M : Buffer → List L} {W : List L}

def request (c : FA4SplitContext.Call) (b pc : Nat) (bytes : List L) :=
  if b ≤ c.batch then [unknown pc bytes] else []

def freeK (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  request c b 54 (M .cuK) ++ sending env 55 :: loose env c b M W

def freeQ (env : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) (M : Buffer → List L) (W : List L) :=
  request c b 35 (M .cuQ) ++ sending env 37 :: freeK env c b M W

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem anyK (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W) :
    Walk env 68 50 m ((6,c.base .cuK)::(36,ind (c.batch < b))::forK c p b r)
      (freeK env c b M W) := by
  have hb : b < 32 := G.lane ▸ env.lane.isLt
  have k (v : Nat) : Walk env 63 55 m ((51,v)::forK c p b r)
      (sending env 55 :: loose env c b M W) := by
    refine anySend (pc:=55) (val:=v) text rfl rfl rfl fun y _ => ?_
    refine Go.sel (b':=(51,v)::(54,y)::forK c p b r)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
    refine keys H text _ _ _ _ fun num z _ _ => ?_
    exact any_sum H ha text G
  refine Go.alu (pc:=50) (ns:=[0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold freeK request
  by_cases live : b ≤ c.batch
  · rw [if_pos live,List.singleton_append]
    have top := fits H ha (b:=b) .cuK (by change 4*b < 4*(c.batch+1); omega)
    refine Go.past (pc:=51) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (pc:=52) (ns:=[b,4]) (w:=4*b) text rfl rfl rfl rfl rfl
      ((mulWide32 true (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (pc:=53) (ns:=[c.base .cuK,4*b]) (w:=c.base .cuK+4*b) text rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt top)) ?_
    refine anyRead (pc:=54) text rfl rfl (disp rfl top) (G.prefixWords live .cuK (by simp)) fun v => ?_
    exact Go.sel (b':=(51,v)::forK c p b r)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (k v)
  · rw [if_neg live,List.nil_append]
    refine Go.taken (pc:=51) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    exact Go.sel (b':=(51,0)::forK c p b r)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (Go.mono (k 0) (by decide))


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem anyQ (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (text : OfText env scheduler.line 117 0) (G : Layout env c b M W) :
    Walk env 88 30 m ((5,c.base .cuQ)::queryInput c p b) (freeQ env c b M W) := by
  have hb : b < 32 := G.lane ▸ env.lane.isLt
  have k (v : Nat) : Walk env 82 36 m ((33,v)::queryInput c p b)
      (sending env 37 :: freeK env c b M W) := by
    refine Go.alu (pc:=36) (ns:=[b,c.batch]) (w:=ind (c.batch < b))
      text rfl rfl rfl rfl rfl (gt H hb) ?_
    refine anySend (pc:=37) (val:=v) text rfl rfl rfl fun y _ => ?_
    refine Go.sel (b':=(33,v)::(37,y)::(36,ind (c.batch < b))::queryInput c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
    refine query H text hb _ _ fun r _ => ?_
    exact anyK H ha text G
  refine Go.alu (pc:=30) (ns:=[b,c.batch]) (w:=ind (c.batch < b))
    text rfl rfl rfl rfl rfl (gt H hb) ?_
  refine Go.alu (pc:=31) (ns:=[0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold freeQ request
  by_cases live : b ≤ c.batch
  · rw [if_pos live,List.singleton_append]
    have top := fits H ha (b:=b) .cuQ (by change 4*b < 4*(c.batch+1); omega)
    refine Go.past (pc:=32) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (pc:=33) (ns:=[b,4]) (w:=4*b) text rfl rfl rfl rfl rfl
      ((mulWide32 true (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (pc:=34) (ns:=[c.base .cuQ,4*b]) (w:=c.base .cuQ+4*b) text rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt top)) ?_
    refine anyRead (pc:=35) text rfl rfl (disp rfl top) (G.prefixWords live .cuQ (by simp)) fun v => ?_
    exact Go.sel (b':=(33,v)::queryInput c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (k v)
  · rw [if_neg live,List.nil_append]
    refine Go.taken (pc:=32) (w:=ind (c.batch < b)) text rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    exact Go.sel (b':=(33,0)::queryInput c p b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (Go.mono (k 0) (by decide))


variable {S : Launches} {t : S.Thread}

noncomputable def openTrace (t : S.Thread) (c : FA4SplitContext.Call) (p : Launched) :=
  let env := S.prog.env t
  let M := cells c p (tid t)
  params t p ++ throughIndex env (tid t) M scratch (freeQ env c (tid t) M scratch)

theorem simulate_any (H : History c S p f a) (ht : t.1.val = 0) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 118
      (S.prog.env t).start (openTrace t c p) :=
  enter H ht (startWarp H.contract H.first_admits (text H ht) (layout H ht)
    (anyQ H.contract H.first_admits (text H ht) (layout H ht))) _ (beginAt H ht)

end Lachesis.FA4SplitContext.Prepare
