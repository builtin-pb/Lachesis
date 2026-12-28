import Kernels.DeepSeekRouter.Cluster.Prelude
import Kernels.DeepSeekRouter.Cluster.Shared

/-! # One expert per thread, one slot per active thread

The first address uses the thread number. Every lane writes a separate
zero, then names the first CTA barrier. The bound on rows takes the short
path and leaves at most one packed record for this lane. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

noncomputable def zero (t : S.Thread) : Record :=
  writeVec [Region.hist.word (rank t) (tid t)] .weak 4 [0]

def scanRegs (t : S.Thread) (k : KLaunch) : Regs :=
  [(0,tid t),(1,rank t),(2,8),(3,tid t%32),(6,tid t),(8,warp t),(13,1),(14,1),
   (15,Arr.padded.addr k),(16,Arr.placeOf.addr k),(17,0),(18,Arr.tokenAt.addr k),
   (21,Arr.tiles.addr k),(24,rows k),(25,256),(26,field k 104 4),(27,tile k),
   (28,0),(29,0),(32,0),(35,0x80000001),(36,2),(37,1),
   (38,Arr.placeOf.addr k),(39,Arr.batch.addr k),(40,Arr.limit.addr k),(42,slot t),(43,8*rows k),
   (44,0),(49,256),(53,0)]

/-- The weight address has been formed but is not yet dereferenced.
For a past-the-end slot only the wrapped 64-bit sum is known. -/
def slotRegs (t : S.Thread) (k : KLaunch) : Regs :=
  [(23,0),(33,Arr.packed.addr k),(55,1),(58,(Arr.weight.addr k + 2*slot t)%2^64)] ++ scanRegs t k

theorem nonzero64 {x : Nat} (hne : x ≠ 0) (hx : x < 2^64) :
    AluOp.apply (.setp .ne 64 true) [x,0] = 1 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,toInt,↓reduceIte,Nat.mod_eq_of_lt hx,bne_iff_ne]
  split_ifs <;> first | rfl | omega

theorem address_lt (k : KLaunch) (off : Nat) : field k off 8 < 2^64 := by
  rw [field,Nat.field]
  exact Nat.mod_lt _ (by decide)

theorem slot_bound (H : History g S A B) (ht : t.1.val = 1) :
    slot t < 2048 ∧ slot t / 256 = rank t ∧ slot t % 256 = tid t := by
  obtain ⟨h₁,h₂⟩ := limits H ht
  unfold slot
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem clear (H : History g S A B) (ht : t.1.val = 1)
    (p : Segment T 30 30 28 1 0 (parameters t A.ℓ) []) :
    Segment T 30 43 41 1 0
      ([(38,Arr.placeOf.addr A.ℓ),(41,256*rank t),(42,slot t),(43,8*rows A.ℓ),(44,0),
        (39,Arr.batch.addr A.ℓ),(40,Arr.limit.addr A.ℓ)] ++ parameters t A.ℓ)
      [(42,zero t)] := by
  have h := text H ht
  obtain ⟨hr,hu⟩ := limits H ht
  have hn := H.contract.tokens
  have p := p.alu (ns := [Arr.placeOf.addr A.ℓ]) (w := Arr.placeOf.addr A.ℓ) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [Arr.batch.addr A.ℓ]) (w := Arr.batch.addr A.ℓ) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [Arr.limit.addr A.ℓ]) (w := Arr.limit.addr A.ℓ) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,8]) (w := 256*rank t) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 256) rfl]; omega)
  have p := p.alu (ns := [256*rank t,tid t]) (w := slot t) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [rows A.ℓ,8]) (w := 8*rows A.ℓ) h rfl rfl rfl rfl rfl
    (by rw [a_mul]; omega)
  have p := p.alu (ns := [tid t,256]) (w := 0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)])
  have p := p.next h rfl rfl rfl
  have p := p.alu (ns := [tid t,2]) (w := 4*tid t) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 4) rfl]; omega)
  have p := p.alu (ns := [window t + 1152]) (w := window t + 1152) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [window t + 1152,4*tid t]) (w := window t + 1152 + 4*tid t)
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by unfold window; omega))
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have mem := own_word H ht .hist (i := tid t) (by change 4*tid t+4 ≤ 1024; omega)
  have p := p.put (ns := [0]) (ls := [Region.hist.word (rank t) (tid t)]) h rfl rfl
    (show some (ofInt 32 (↑(window t + 1152 + 4*tid t) + 0)) = some (window t + 1152 + 4*tid t)
      from congrArg some (ofInt_add (by omega) (by unfold window; omega)))
    rfl (by rw [List.length_singleton,Env.elems_one]; exact congrArg (Option.map (fun l => [l])) mem)
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

noncomputable def cleared (t : S.Thread) (u : Told) : Events :=
  [(42,zero t),(43,Dispatch.barrier (S := S) t 1 41 u)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem single (H : History g S A B) (ht : t.1.val = 1) (ad : Entry (S := S) t allow)
    (p : Segment T 30 30 28 1 0 (parameters t A.ℓ) []) :
    ∃ u, Segment T 30 57 194 2 0 (slotRegs t A.ℓ) (cleared t u) := by
  have h := text H ht
  have hs := (slot_bound H ht).1
  have hn := H.contract.tokens
  have p := clear H ht p
  obtain ⟨u,p⟩ := p.barSync h rfl rfl ad.barrier
  have p := p.alu (ns := [256,0]) (w := 256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0xffffffff]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0xffffffff,0]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0xffffffff]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [Arr.weight.addr A.ℓ,0]) (w := 1) h rfl rfl rfl rfl rfl
    (nonzero64 (H.contract.arrays .weight).1 (address_lt _ _))
  have p := p.alu (ns := [1,1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [8*rows A.ℓ,8192]) (w := 1) h rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)])
  have p := p.alu (ns := [slot t,2]) (w := 2*slot t) h rfl rfl rfl rfl rfl
    (by rw [mulWide32 _ (by omega) (by decide),Nat.mul_comm])
  have p := p.alu (ns := [Arr.weight.addr A.ℓ,2*slot t]) (w := (Arr.weight.addr A.ℓ + 2*slot t)%2^64)
    h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [slot t,4]) (w := 4*slot t) h rfl rfl rfl rfl rfl
    (by rw [mulWide32 _ (by omega) (by decide),Nat.mul_comm])
  have p := p.alu (ns := [0,4*slot t]) (w := 4*slot t) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have p := p.branch h rfl rfl rfl
  exact ⟨u,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.Router.Cluster
