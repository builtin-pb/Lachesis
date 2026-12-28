import Kernels.FA4Backward.Main.TileBytes

/-! # A byte delivered by the tensor map

Extract the host byte using the same 32-bit packed read as `input`.
A live byte goes through the asynchronous unit's source read. Other
bytes are supplied by the zero fill, including for an empty slab.
-/

namespace Lachesis.Backward.Main.Tile
open Front Setup Exec
open FA4Causal (hostAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {t : S.Thread} {a : Tile}
  {p x i : Nat} {j : Index}

/-- The low byte or the high byte of a BF16. -/
def value (D : Setup S) (a : Tile) (j : Index) : Nat :=
  if a.live D.c j then
    (input D.c D.A.ℓ a.plane.buf a.batch (a.channel j.1)
      (a.token j.1) (a.col+j.2.1)).field j.2.2 1
  else 0

private theorem whole (z : Plane) (c : Call) : 4 ∣ c.bytes z.buf := by
  cases z <;> simp only [Plane.buf,Call.bytes] <;>
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 256) _) _) _

private theorem extract (n e y : Nat) (hy : y < 2) :
    (n.field (e%2*2) 2).field y 1 = n / 256^(e%2*2+y) % 256 := by
  rcases Nat.mod_two_eq_zero_or_one e with h|h <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl <;>
    norm_num [Nat.field,h] <;> omega

theorem Valid.initial (v : a.Valid D.c) (hj : j ∈ a.indices) (hl : a.live D.c j) :
    S.prog.init (none,hostAt D.A.ℓ (a.address D.c j)) = .num (value D a j) := by
  let e := a.col + j.2.1
  let w := D.c.matrix a.plane.buf a.batch (a.channel j.1) (a.token j.1) (e/2*2)
  let y := e%2*2+j.2.2
  have hy := (mem_indices.mp hj).2.2
  have lim : y < 4 := by unfold y; omega
  have eq : w+y = a.address D.c j := by
    dsimp only [address,w,y]
    rw [Plane.matrix,Plane.matrix]
    unfold e
    omega
  have aligned : w%4 = 0 := by
    have := (D.inv.memory.allocated a.plane.buf).2.1
    dsimp only [w]
    rw [Plane.matrix]
    omega
  have b := (D.inv.memory.allocated a.plane.buf).2.1
  have n := whole a.plane D.c
  have acc := v.access (D:=D) hj hl
  have lo := acc.lo
  have hi := acc.hi
  have word : D.Access a.plane.buf w 4 := ⟨by omega,by omega,aligned,by decide⟩
  have byte := word.initial a.plane.input lim (l:=hostAt D.A.ℓ (a.address D.c j))
    (by rw [eq]; exact v.location (D:=D) hj hl)

  have yes : ¬((a.plane.buf = .k ∨ a.plane.buf = .v) ∧ D.c.keys ≤ a.token j.1) := by
    have lt : a.token j.1 < a.plane.length D.c := of_decide_eq_true hl
    generalize a.plane = z at lt ⊢
    cases z <;> simp [Plane.buf,Plane.length,Plane.packed] at lt ⊢ <;> omega
  rw [byte,value,ite_eq_left hl,input,ite_eq_right yes,extract _ _ _ hy]

theorem value_lt (D : Setup S) (a : Tile) (j : Index) : value D a j < 256 := by
  unfold value
  split
  · exact Nat.mod_lt _ (by decide : 0 < 256^1)
  decide

variable {H : History S} {r w u : H.E} {v : Val}

/-- Relate a live index to the unit read, even if a partially
overlapping input has a different base in the same allocation. -/
theorem Valid.read (ok : a.Valid D.c) (cf : Confined D.c D.A.ℓ H.X)
    (rd : H.X.ev r = .unit u ⟨sources D a,.read .weak (.feed .src) v⟩)
    (hj : j ∈ a.indices) (hl : a.live D.c j)
    (hit : (sources D a)[i]? = some (host D a j)) :
    (H.X.rv r).part 8 i = some (value D a j) := by
  have reads : H.X.Reads r := by simp [Reads,acc?,rd,Op.reads]
  have init {e : H.E} {l : Place} (rf : H.X.rf e l r) :
      H.X.ev e = .init l (S.prog.init l) ∧ (S.prog.init l).obj = false := by
    have mem := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    rw [In,fp_unit rd] at mem
    obtain ⟨k,hk,live,acc,loc,base,_⟩ := ok.initialized (D:=D) mem
    have locEq : l = (none,hostAt D.A.ℓ (a.address D.c k)) :=
      Prod.ext base (Option.some.inj (loc.symm.trans (ok.location (D:=D) hk live)))
    have src : H.X.IsInit e := H.input_source (D:=D) cf a.plane.input acc.lo
      (by have := acc.hi; omega) loc (by rw [← base]; exact rf)
    obtain ⟨l',v',he⟩ := src
    have eq := (H.ok.wf.rf_wf _ _ _ rf).2.2.1
    simp only [In,fp,he,List.mem_singleton] at eq
    subst l'
    refine ⟨?_,?_⟩
    · rw [he,H.graph.initial_value he]
    rw [locEq,ok.initial (D:=D) hk live]
    rfl
  rcases H.ok.wf.rv_wf _ reads with ⟨obj,w,l,rf,rv⟩ | ⟨_,bytes⟩
  · obtain ⟨he,no⟩ := init rf
    rw [rv,wv,he] at obj
    exact (Bool.false_ne_true (no.symm.trans obj)).elim
  let l : Place := (none,hostAt D.A.ℓ (a.address D.c j))
  have slot : (H.X.fp r)[i]? = some l := by
    rw [fp_unit rd,List.getElem?_map,hit,Option.map_some,ok.mapped (D:=D) hj hl]
  obtain ⟨e,rf⟩ := H.ok.wf.rf_total r l reads (List.mem_of_getElem? slot)
  have w := (init rf).1
  have bits : (H.X.space l).bits = 8 := by rw [H.graph.space]; rfl
  have take := (bytes e l rf).2 i 0 (value D a j) slot (by rw [fp,w]; rfl)
  rw [bits] at take
  apply take
  have first : S.prog.init l = .num (value D a j) := ok.initial (D:=D) hj hl
  simp [wv,acc?,w,first,part_eight,Nat.mod_eq_of_lt (value_lt D a j)]

/-- A byte of either write has the value corresponding to its
swizzled position. The source event here is the actual event
named by the copy, as returned by `Prog.Executes.tile_events`. -/
theorem Valid.delivered (ok : a.Valid D.c) (cf : Confined D.c D.A.ℓ H.X)
    (body : (∃ r v, H.X.ev w = .unit u ⟨copied D.c t a p,.copy r⟩ ∧
      H.X.ev r = .unit u ⟨sources D a,.read .weak (.feed .src) v⟩) ∨
      H.X.ev w = .unit u ⟨filled D.c t a p,.write .weak 0⟩)
    (hj : j ∈ a.indices) (hit : H.X.In w (localAt t p j)) :
    ∃ n : Nat, (H.X.fp w)[n]? = some (localAt t p j) ∧
      (H.X.wv w).part 8 n = some (value D a j) := by
  have unique : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (localAt t p j) :=
    Launches.lone (by simp [FA4Causal.sm_eq])
  by_cases hl : a.live D.c j
  · obtain ⟨i,src,dst⟩ := matched D t p hj hl
    rcases body with ⟨r,v,cp,rd⟩ | fill
    · refine ⟨i,?_,?_⟩
      · rw [fp_unit cp,List.getElem?_map,dst,Option.map_some,local_byte]
      have eq : H.X.wv w = H.X.rv r := by simp [wv,acc?,cp]
      rw [eq]
      exact ok.read cf rd hj hl src
    rw [In,fp_unit fill] at hit
    exact (apart (List.mem_of_getElem? dst) (unique.mem.mp hit)).elim
  have mem := padded t p hj hl
  rcases body with ⟨r,v,cp,rd⟩ | fill
  · rw [In,fp_unit cp] at hit
    exact (apart (unique.mem.mp hit) mem).elim
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i,?_,?_⟩
  · rw [fp_unit fill,List.getElem?_map,hi,Option.map_some,local_byte]
  simp [wv,acc?,fill,part_eight,value,hl]

end Lachesis.Backward.Main.Tile
#print axioms Lachesis.Backward.Main.Tile.Valid.delivered
