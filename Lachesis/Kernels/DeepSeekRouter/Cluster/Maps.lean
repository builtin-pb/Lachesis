import Kernels.DeepSeekRouter.Cluster.ArbitraryStore
import Kernels.DeepSeekRouter.Cluster.Identify
import Kernels.DeepSeekRouter.Cluster.Quotient

/-! # Global maps

The host supplied a slot-to-place array and a place-to-token array.
The optional place-to-slot pointer is null. The latter store can follow
a failed read, so that the loose walk keeps the store record verbatim. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j m : Nat} {d : Contribution} {u : Word} {b : Regs} {rs : Events}

def tokenAddress (k : KLaunch) (idx : Nat) :=
  (Arr.tokenAt.addr k + AluOp.apply (.mulWide 32 true) [idx,4])%2^64

theorem token_store (H : History g S A B) (t : S.Thread) {idx : Nat} {r : Record}
    (hg : GlobalOrFail (S.prog.env t) r)
    (hr : ∀ ls, (S.prog.env t).bytes (.sp .global) 4 4 (tokenAddress A.ℓ idx) = some ls →
      r = writeVec [ls] .weak 4 [slot t/8]) : TokenStore t A.ℓ idx r := by
  refine ⟨hg,fun hi => hr _ ?_⟩
  have lt : idx < 2^31 := by
    have h := Nat.mul_le_mul (room H.contract) (tactic_bounds H.contract).2
    change idx < capacity A.ℓ * tile A.ℓ + 1 at hi
    omega
  have hd : 4 ∣ Arr.tokenAt.addr A.ℓ := (H.contract.arrays .tokenAt).2.1
  obtain ⟨mem,bound⟩ := H.array_bytes .tokenAt t (off := 4*idx) (n := 4) (.inr rfl)
    (by decide) (by omega) (by change 4*idx+4 ≤ 4*Arr.tokenAt.length A.ℓ; omega)
  rw [tokenAddress,timesFour lt,Nat.mod_eq_of_lt bound]
  exact mem

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem tokenAt (H : History g S A B) (ht : t.1.val = 1) {idx : Nat}
    (p : Segment T i j 1944 m 4 b rs)
    (hr : b.lookup 1423 = some (highWord (slot t)))
    (hx : b.lookup 1424 = some (slot t))
    (hp : b.lookup 1425 = some idx)
    (hs : b.lookup 36 = some 2)
    (hb : b.lookup 1164 = some (Arr.tokenAt.addr A.ℓ))
    (keep : b.lookup 13 = some 1 ∧ b.lookup 1163 = some (slot t) ∧ b.lookup 43 = some (8*rows A.ℓ)) :
    ∃ r, TokenStore t A.ℓ idx r ∧ Segment T i (j+9) 1953 m 4
      [(13,1),(1163,slot t),(43,8*rows A.ℓ)] (rs ++ [(j+8,r)]) := by
  have h := text H ht
  have hu := (slot_bound H ht).1
  have p := p.alu (ns := [highWord (slot t),slot t]) (w := slot t/2) h rfl rfl
    (by simp [vals,opd,hr,hx]) rfl rfl (recoverHalf hu)
  have p := p.alu (ns := [slot t/2,2]) (w := slot t/8) h rfl rfl
    (by simp [vals,opd,List.lookup_cons,hs]) rfl rfl (divide8 hu)
  let z := AluOp.apply (.mulWide 32 true) [idx,4]
  have p := p.alu (ns := [idx,4]) (w := z) h rfl rfl (by simp [vals,opd,List.lookup_cons,hp]) rfl rfl rfl
  have p := p.alu (ns := [Arr.tokenAt.addr A.ℓ,z]) (w := tokenAddress A.ℓ idx) h rfl rfl
    (by simp [vals,opd,List.lookup_cons,hb]) rfl rfl rfl
  have p := p.alu (ns := [slot t/2,31]) (w := 0) h rfl rfl rfl rfl rfl (signZero hu)
  have p := p.alu (ns := [0,slot t/8]) (w := slot t/8) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have p := p.alu (ns := [2,0]) (w := 0) h rfl rfl (by simp [vals,opd,List.lookup_cons,hs]) rfl rfl rfl
  have p := p.alu (ns := [slot t/2,slot t/8,0]) (w := slot t/8) h rfl rfl rfl rfl rfl rfl
  obtain ⟨r,good,eq,p⟩ := p.anyStore (y := tokenAddress A.ℓ idx) (w := slot t/8)
    H ht rfl rfl rfl rfl (Nat.mod_lt _ (by decide))
  exact ⟨r,token_store H t good eq,p.keep _ ⟨keep.1,keep.2.1,keep.2.2,trivial⟩⟩

end Lachesis.Router.Cluster
