import Kernels.DeepSeekRouter.Cluster.Params
import Kernels.DeepSeekRouter.Cluster.Meet

/-! # Arrival from the previous grid

The start wait and the visibility wait are distinct stages. Between them
every lane obtains its warp number from lane zero and reads the host flag. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

abbrev warp (t : S.Thread) := tid t / 32

/-- The entry shuffle is a broadcast by lane zero. -/
structure Entry (t : S.Thread) (allow : Record → Prop) : Prop extends AcceptArgs (S := S) t allow where
  ready : allow (Dispatch.ballot (S := S) t 0 4 (warp t) (offers 4 (warp t)))
  received : ∀ u, allow (exchange (S := S) t 0 4 (warp t) 0 u) → u.ins 0 = some ⟨4,warp t⟩
  barrier : allow (Dispatch.barrier (S := S) t 1 41 (offers 41 0))

def gridWait : Record := ⟨[[.asyncWait .grid]],[]⟩

noncomputable def early (t : S.Thread) (u : Told) : Events :=
  [(0,startWait),(6,Dispatch.ballot (S := S) t 0 4 (warp t) u),(7,scalar t 0 1),(10,gridWait)]

def headRegs (t : S.Thread) : Regs :=
  [(5,262144),(6,tid t),(8,warp t)] ++ initial t

private theorem broadcast (n : Nat) : source .idx n 0 31 = 0 := by
  apply Fin.ext
  simp [source,shflSrc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem prelude (H : History g S A B) (ht : t.1.val = 1) (ad : Entry (S := S) t allow)
    (start : T.state 0 = (S.prog.env t).start) :
    ∃ (u : Told), u.ins 0 = some ⟨4,warp t⟩ ∧ Segment T 0 11 9 1 0 (headRegs t) (early t u) := by
  have h := text H ht
  have hu := (limits H ht).2
  have p := beginAt H ht start
  have p := p.alu (ns := [262144]) (w := 262144) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [262144]) (w := 262144) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [tid t]) (w := tid t) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [tid t,5]) (w := warp t) h rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P := 32) rfl,Nat.mod_eq_of_lt (show tid t < 2^32 by omega)])
  have bound : warp t < 2^32 := by unfold warp; omega
  obtain ⟨u,x,y,ok,sent,p⟩ := p.shuffle (x := warp t) (k := 0) (n := 31) (y := warp t)
    h rfl rfl rfl rfl rfl rfl (by rw [Nat.mod_eq_of_lt bound]; exact ad.ready)
  rw [broadcast,Nat.mod_eq_of_lt bound] at ok p
  rw [broadcast] at sent
  have hv := ad.received u ok
  obtain ⟨ex,_⟩ := sent _ hv
  change x = warp t at ex
  subst x
  have er : exchange (S := S) t 0 4 (warp t) 0 u = Dispatch.ballot (S := S) t 0 4 (warp t) u := by
    rw [exchange,hv]; rfl
  rw [er] at p
  have p := p.fieldAt (o := 0) (x := 10) (n := 1) (v := 1) H ht ad.toAcceptArgs
    rfl rfl rfl (by decide) rfl rfl (by decide) H.contract.clusterArgs.flags.1
  have p := p.alu (ns := [1,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.next h rfl rfl rfl
  have p := p.one (out := gridWait) h rfl rfl (fun _ _ => rfl)
  exact ⟨u,hv,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

def parameters (t : S.Thread) (k : KLaunch) : Regs :=
  [(0,tid t),(1,rank t),(2,8),(3,tid t%32),(6,tid t),(8,warp t),(12,rank t),
   (13,1),(14,1),(15,Arr.padded.addr k),(16,Arr.placeOf.addr k),(17,0),(18,Arr.tokenAt.addr k),
   (19,Arr.batch.addr k),(20,Arr.limit.addr k),(21,Arr.tiles.addr k),(22,Arr.weight.addr k),
   (23,0),(24,rows k),(25,256),(26,field k 104 4),(27,tile k),(28,0),(29,0),(30,256),
   (31,0),(32,0),(33,Arr.packed.addr k),(34,8),(35,0x80000001),(36,2),(37,1)]

noncomputable def args (t : S.Thread) : Events :=
  [(12,vector t 0 1),(13,scalar t 16 8),(14,scalar t 24 8),(15,scalar t 32 8),
   (16,scalar t 40 8),(17,scalar t 48 8),(18,scalar t 56 8),(19,scalar t 64 8),
   (20,scalar t 72 8),(21,scalar t 80 8),(22,vector t 96 4),(23,vector t 104 4),
   (24,vector t 112 4),(25,vector t 120 4),(26,scalar t 160 8),(27,scalar t 168 8),
   (28,vector t 200 4),(29,vector t 208 4)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem readArgs (H : History g S A B) (ht : t.1.val = 1) (ad : AcceptArgs (S := S) t allow)
    (p : Segment T 11 11 9 1 0 (headRegs t) []) :
    Segment T 11 30 28 1 0 (parameters t A.ℓ) (args t) := by
  have h := text H ht
  have q := H.contract.clusterArgs
  have p := p.alu (ns := [rank t]) (w := rank t) h rfl rfl rfl rfl rfl rfl
  have p := p.pairAt (o := 0) (n := 1) (x := 13) (y := 14) (v := 1) (w := 1) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) q.flags.1 q.flags.2
  have p := p.fieldAt (o := 16) (n := 8) (x := 15) (v := Arr.padded.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .padded)
  have p := p.fieldAt (o := 24) (n := 8) (x := 16) (v := Arr.placeOf.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .placeOf)
  have p := p.fieldAt (o := 32) (n := 8) (x := 17) (v := 0) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.absent 32 (by decide))
  have p := p.fieldAt (o := 40) (n := 8) (x := 18) (v := Arr.tokenAt.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .tokenAt)
  have p := p.fieldAt (o := 48) (n := 8) (x := 19) (v := Arr.batch.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .batch)
  have p := p.fieldAt (o := 56) (n := 8) (x := 20) (v := Arr.limit.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .limit)
  have p := p.fieldAt (o := 64) (n := 8) (x := 21) (v := Arr.tiles.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .tiles)
  have p := p.fieldAt (o := 72) (n := 8) (x := 22) (v := Arr.weight.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .weight)
  have p := p.fieldAt (o := 80) (n := 8) (x := 23) (v := 0) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.absent 80 (by decide))
  have p := p.pairAt (o := 96) (n := 4) (x := 24) (y := 25) (v := rows A.ℓ) (w := 256) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) q.shape.1 q.shape.2
  have p := p.pairAt (o := 104) (n := 4) (x := 26) (y := 27) (v := field A.ℓ 104 4) (w := tile A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) q.padding.1 q.padding.2
  have p := p.pairAt (o := 112) (n := 4) (x := 28) (y := 29) (v := 0) (w := 0) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) q.localExperts.1 q.localExperts.2.1
  have p := p.pairAt (o := 120) (n := 4) (x := 30) (y := 31) (v := 256) (w := 0) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) q.localExperts.2.2 q.sharedExperts.1
  have p := p.fieldAt (o := 160) (n := 8) (x := 32) (v := 0) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.absent 160 (by decide))
  have p := p.fieldAt (o := 168) (n := 8) (x := 33) (v := Arr.packed.addr A.ℓ) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) (q.pointers .packed)
  have p := p.pairAt (o := 200) (n := 4) (x := 34) (y := 35) (v := 8) (w := 0x80000001) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) q.divide.1 q.divide.2.1
  have p := p.pairAt (o := 208) (n := 4) (x := 36) (y := 37) (v := 2) (w := 1) H ht ad
    rfl rfl rfl (by decide) rfl rfl (by decide) q.divide.2.2.1 q.divide.2.2.2
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Router.Cluster
