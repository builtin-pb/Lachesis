import Kernels.FA4Backward.Main.TileBox
import Kernels.FA4Backward.Main.Warps
import Proofs.Kit.Rename

/-! # One TMA issue at a decoded tensor instruction

The shared writes and `complete_tx` are in the issuing block.
The read and the copy share exactly the live indices. The
zero-fill occupies separate bytes. The completion counts both lists.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow
open FA4Causal (spot sm hostAt split_from split_some split_none)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t : S.Thread} {a : Tile}
  {p x : Nat} {s : State} {dst src mb : Src Reg} {cs : List (Src Reg)}

namespace Tile

def host (D : Setup S) (a : Tile) (j : Index) : Place :=
  (some 1,hostAt D.A.ℓ (a.address D.c j))

def localAt (t : S.Thread) (p : Nat) (j : Index) : Place :=
  (some 1,sm (block t) (p + offset j))

def sources (D : Setup S) (a : Tile) : List Place :=
  (a.indices.filter (a.live D.c)).map (host D a)

def copied (c : Call) (t : S.Thread) (a : Tile) (p : Nat) : List Place :=
  (a.indices.filter (a.live c)).map (localAt t p)

def filled (c : Call) (t : S.Thread) (a : Tile) (p : Nat) : List Place :=
  (a.indices.filter fun j => !(a.live c j)).map (localAt t p)

def record (D : Setup S) (t : S.Thread) (a : Tile) (p x : Nat) (u : Told) : Record :=
  tileRec (sources D a) (copied D.c t a p) (sharedBytes (block t) x 8)
    (filled D.c t a p) a.credit (u.unit 0 1) (u.unit 0 2)

/-- As in Kit.Copy.step_cpTile_some, with operands from mapM.
The source map is placed. There is no map read in the unit. -/
private theorem single {env : Env Reg Place} {m : Tmap} {d b k r : Nat}
    {xs : List Nat} {ps : List (Option Nat × Nat)} {ls ld lf lm : List Place}
    (hd : s.val env dst = some d) (hs : s.val env src = some k)
    (hm : s.val env mb = some b) (hc : cs.mapM (s.val env) = some xs)
    (map : env.tmap k = some m) (hb : (env.locate (.sp .global) m.align m.base).isSome)
    (hi : m.im2col = none) (hdst : (env.locate .cluster 128 d).isSome)
    (box : m.bytes (xs.map (toInt 32)) d = some ps)
    (read : (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ls)
    (write : (ps.filter (·.1.isSome)).mapM (fun w => env.locate .cluster 1 w.2) = some ld)
    (fill : (ps.filter (·.1.isNone)).mapM (fun w => env.locate .cluster 1 w.2) = some lf)
    (rank : env.rank d = some r) (here : env.rank b = some r) (bar : env.mbar .cluster b = some lm)
    (u : Told) (v : Pick) :
    Instr.step env s u v (.cpBulk .cluster (.sp .global) dst src
      (.tile [cs]) (some mb) none false) =
      some (tileRec ls ld lm lf ps.length (u.unit 0 1) (u.unit 0 2),s.adv) := by
  have conv : cs.mapM (fun c => (s.val env c).map (toInt 32)) =
      some (xs.map (toInt 32)) := by
    rw [Rename.mapM_map,hc]; rfl
  simp [Instr.step,Env.copies,Env.dests,Option.or_none,List.partition_eq_filter_filter,
    filterMap_filter_isSome,not_comp_isSome,hd,hs,hm,hc,map,hb,hi,hdst,conv,box,
    read,write,fill,rank,here,Lachesis.route,bar,tileRec]

theorem Valid.global (v : a.Valid D.c) (h : Active D t)
    {j : Index} (hj : j ∈ a.indices) (hl : a.live D.c j) :
    (S.prog.env t).locate (.sp .global) 1 (a.address D.c j) = some (host D a j) := by
  rw [D.inv.locate D.ls D.adm t (.inl rfl) (Nat.mod_one _) (v.location (D:=D) hj hl),
    h.launch]
  rfl

theorem local_addr (h : Active D t) (hp : p+a.credit ≤ 231424)
    {j : Index} (hj : j ∈ a.indices) :
    (S.prog.env t).locate .cluster 1 (base t+p+offset j) = some (localAt t p j) := by
  have := offset_lt hj
  rw [Nat.add_assoc]
  exact h.cluster_here (by omega) (Nat.mod_one _) rfl

private theorem mounted (h : Active D t) (z : Plane) :
    ((S.prog.env t).locate (.sp .global) 16 (D.c.base z.buf)).isSome := by
  have hm : (mapAt z.slot, D.c.view z.buf z.height) ∈ (job t).ℓ.maps := by
    rw [D.main t h.launch,D.inv.main.maps]
    exact List.mem_of_getElem? (z.pair D.c)
  have loc : ((job t).ℓ.allocLoc 16 (D.c.base z.buf)).isSome :=
    ((D.admitted t).maps _ hm).2.2
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp loc
  have aligned := Nat.mod_eq_zero_of_dvd (D.inv.memory.allocated z.buf).2.1
  have first : D.A.ℓ.allocLoc 1 (D.c.base z.buf) = some l := by
    simpa only [KLaunch.allocLoc,(D.common t).2.2.2.2.2,aligned,Nat.mod_one,↓reduceIte] using hl
  rw [D.inv.locate D.ls D.adm t (.inl rfl) aligned first]
  rfl

/-- A single issuing lane. Neither the starting row nor the last row
needs to be inside the input. A wholly padded tile still reports its
whole transaction count. -/
theorem step (h : Active D t) (ok : a.Valid D.c)
    (hd : s.val (S.prog.env t) dst = some (base t+p))
    (hs : s.val (S.prog.env t) src = some (mapAt a.plane.slot))
    (hm : s.val (S.prog.env t) mb = some (base t+x))
    (hc : cs.mapM (s.val (S.prog.env t)) = some a.coords)
    (hp : p+a.credit ≤ 231424) (ha : p%1024 = 0)
    (hx : x+8 ≤ 231424) (hb : x%8 = 0)
    (u : Told) (v : Pick) :
    Instr.step (S.prog.env t) s u v (.cpBulk .cluster (.sp .global) dst src
      (.tile [cs]) (some mb) none false) = some (record D t a p x u,s.adv) := by
  have sh : (base t+p)%1024 = 0 := by unfold base PTX.ctaSharedWindow; omega
  have small : p < 231424 := by have := a.credit_pos; omega
  have bx : x < 231424 := by omega
  obtain ⟨lookup,view⟩ := a.plane.ready h
  have box := ok.bytes view (D.inv.memory.allocated _).2.1 sh
  rw [← ok.signed D.inv.sizes] at box
  have len : (a.pairs D.c (base t+p)).length = a.credit := by
    rw [pairs,List.length_map,indices_length]
  unfold record
  rw [← len]
  refine single hd hs hm hc lookup (mounted h _) rfl ?_ box ?_ ?_ ?_
    (h.rank_shared small) (h.rank_shared bx) (h.mbar_here hx hb) u v
  · rw [h.cluster_here small (show p%128 = 0 by omega) rfl]; rfl
  · rw [pairs,split_from,List.mapM_map]
    exact mapM_some fun j hj =>
      ok.global h (List.mem_filter.mp hj).1 (List.mem_filter.mp hj).2
  · rw [pairs,split_some,List.mapM_map]
    exact mapM_some fun j hj => local_addr h hp (List.mem_filter.mp hj).1
  · rw [pairs,split_none,List.mapM_map]
    exact mapM_some fun j hj => local_addr h hp (List.mem_filter.mp hj).1

end Tile

def Act.tile (D : Setup S) (t : S.Thread) (a : Tile) (p x : Nat) : Act :=
  .localStep fun r => ∃ u, r = Tile.record D t a p x u

variable {pc m n : Nat} {K : State → Prop} {b : Regs}
  {log : List Record} {f : List Act} {done : List Record → Prop}

theorem Active.tile (h : Active D t) (ok : a.Valid D.c)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.cpBulk .cluster (.sp .global)
      dst src (.tile [cs]) (some mb) none false))
    (hd : opd (block t%2*PTX.ctaSharedWindow) b dst = some (base t+p))
    (hs : opd (block t%2*PTX.ctaSharedWindow) b src = some (mapAt a.plane.slot))
    (hm : opd (block t%2*PTX.ctaSharedWindow) b mb = some (base t+x))
    (hv : vals (block t%2*PTX.ctaSharedWindow) b cs = some a.coords)
    (room : p+a.credit ≤ 231424) (ha : p%1024 = 0)
    (hx : x+8 ≤ 231424) (hb : x%8 = 0)
    (cont : ∀ u, (script t done).Walk t K n (pc+1) m b f (Tile.record D t a p x u :: log)) :
    (script t done).Walk t K (n+1) pc m b (.tile D t a p x :: f) log := by
  have key (s : State) (hs' : At K s pc m b) := Tile.step h ok (hs'.kn.opd h.text hd)
    (hs'.kn.opd h.text hs) (hs'.kn.opd h.text hm) (hs'.kn.opds h.text hv) room ha hx hb
  refine Script.record h.text hp hc (fun s hs => ⟨.all,.all,_,_,key s hs _ _⟩) ?_
  rintro s r z hs' ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs' u v).symm.trans eq))
  refine ⟨⟨⟨u,rfl⟩,?_⟩,fun _ => ⟨rfl,_,_,hs'.next,cont u⟩⟩
  intro l o ins meet
  obtain ⟨st,hst,mem⟩ := meet.mem
  obtain rfl := List.mem_singleton.mp hst
  simp at mem

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Active.tile
