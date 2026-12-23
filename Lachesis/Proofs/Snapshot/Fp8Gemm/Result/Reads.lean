import Proofs.Snapshot.Fp8Gemm.Result.Fed
import Proofs.Snapshot.Fp8Gemm.Inputs.Placement

/-! # Which byte of a stage each byte of a multiply's operand is

Row `r` of an operand in shared memory, at `K`'s place `k` of a multiply's 32, is a byte of the box that holds the row's
half tile, at the place its swizzle gives. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Traffic Inputs Iterations Reader

set_option maxHeartbeats 4000000 in
private theorem desc (d : Matrix.Operand) (s : Fin 8) (j : Fin 4) : Desc.of (Matrix.word s j d) = some ⟨Matrix.first d s j,16,1024,0,128⟩ := by
  cases d <;> fin_cases s <;> fin_cases j <;> by_reduction

/-- An operand's element lies at the swizzle of its line and place. -/
theorem element_at (d : Matrix.Operand) (s : Fin 8) (j : Fin 4) (r k : Nat) :
    Desc.address ⟨Matrix.first d s j,16,1024,0,128⟩ false 1 r k = 1024+(d.piece 0).offset s+swizzled (128*r+(32*j.val+k)) := by
  have al : (1024+(d.piece 0).offset s)%1024 = 0 := by cases d <;> simp only [Matrix.Operand.piece,Traffic.Input.offset] <;> omega
  rw [← swizzled_shift al]
  simp only [Desc.address,Bool.false_eq_true,↓reduceIte,show ¬(128 : Nat) = 0 by decide,show (128 : Nat)/16 = 8 by decide,Matrix.first]
  have line : 1024+(d.piece 0).offset s+32*j.val+1024*(r/8)+128*(r%8)+1*k = 1024+(d.piece 0).offset s+(128*r+(32*j.val+k)) := by omega
  rw [line,show (1024+(d.piece 0).offset s+(128*r+(32*j.val+k)))/128+8-0 = (1024+(d.piece 0).offset s+(128*r+(32*j.val+k)))/128+8 by omega,Nat.add_mod_right]

/-- The box of row `r` of operand `d` in the CTA of rank `q`. -/
def boxOf (d : Matrix.Operand) (s : Fin 8) (q : Fin 4) (r : Nat) (hr : r < Matrix.rows d) : Box :=
  ⟨q,s,d.piece ⟨r/64,by cases d <;> simp only [Matrix.rows] at hr <;> omega⟩⟩

/-- The box holds the row's half of the tile, where its swizzle puts it. -/
theorem box_start (d : Matrix.Operand) (s : Fin 8) (q : Fin 4) {r : Nat} (hr : r < Matrix.rows d) (x : Nat) :
    (boxOf d s q r hr).start + swizzled (128*(r%64)+x) = (d.piece 0).offset s + swizzled (128*r+x) := by
  cases d with
  | A =>
    have split : swizzled (128*r+x) = 8192*(r/64)+swizzled (128*(r%64)+x) := by
      rw [← swizzled_shift (by omega)]
      unfold swizzled
      rw [show 8192*(r/64)+(128*(r%64)+x) = 128*r+x by omega]
    rw [split]
    simp only [boxOf,Box.start,Matrix.Operand.piece,Traffic.Input.offset]
    omega
  | B =>
    rw [Nat.mod_eq_of_lt (show r < 64 from hr)]
    rfl

variable {ℓ : KLaunch} {a b c : Nat} {u : Fin ℓ.nctas} {t : Thread ℓ} {side : Side Loc} {fp : List Loc} {q : Fin 4} {s : Fin 8} {j : Fin 4}
  {d : Matrix.Operand}

/-- An address of the paired side is a byte of its CTA. -/
theorem side_byte (h : Host ℓ program a b c) (here : InCluster ℓ u t)
    (maps : ∀ x, side.sh x = ((Prog.env (ℓ.prog program) t).mapa x q).map (.cluster,·)) {o : Nat} (room : o < 230400) :
    ((side.sh ((Prog.env (ℓ.prog program) t).window+(1024+o))).bind fun p => (Prog.env (ℓ.prog program) t).locate p.1 1 p.2) =
      some (octet (ℓ.clusters.cta u q) o) := by
  have path := h.mapa (u := t.1) (t := t.2) (h.rank_lt t.1) q.isLt room
  have loc := h.located (t := t.2) layout (.there (u := t.1) q q.isLt) room (k := 1) (by decide) (Nat.mod_one _)
  have goes := maps ((Prog.env (ℓ.prog program) t).window+(1024+o))
  rw [← Nat.add_assoc] at goes ⊢
  change _ = ((ℓ.env program t.1 t.2).mapa (base (ℓ.clusters.rank t.1) o) q).map _ at goes
  rw [path,Option.map_some] at goes
  rw [goes,Option.bind_some,← region_eq h here q.isLt]
  exact loc

/-- **The bytes of an operand, by row and place.** -/
theorem row_byte (h : Host ℓ program a b c) (here : InCluster ℓ u t)
    (maps : ∀ x, side.sh x = ((Prog.env (ℓ.prog program) t).mapa x q).map (.cluster,·))
    (rows : MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 side (Matrix.word s j d) false (Matrix.rows d) fp) :
    fp.length = 32*Matrix.rows d ∧ ∀ (r k : Nat) (hr : r < Matrix.rows d), k < 32 →
      fp[32*r+k]? = some ((boxOf d s q r hr).atByte ℓ u (swizzled (128*(r%64)+(32*j.val+k)))) := by
  obtain ⟨_,rows⟩ := rows
  simp only [rowsOf,MmaKind.filled (show MmaKind.f8f6f4.block = none from rfl)] at rows
  obtain ⟨_,eq,all⟩ := Option.bind_eq_some_iff.mp rows
  cases Option.some.inj (eq.symm.trans (desc d s j))
  obtain ⟨len,each⟩ := mapM_getElem? all
  refine ⟨by rw [len]; simp [List.length_flatMap,MmaKind.k,MmaKind.bits,MmaKind.bytes,Nat.mul_comm],fun r k hr hk => ?_⟩
  rw [← each,show 32*r+k = 32*r+(1*k+0) by omega,range_flatMap_at (n := 32) (by intro; simp [List.length_flatMap,MmaKind.k,MmaKind.bits,MmaKind.bytes]) hr (by omega),
    range_flatMap_at (n := 1) (by intro; simp [MmaKind.bits,MmaKind.bytes]) (by simpa [MmaKind.k,MmaKind.bits,MmaKind.bytes] using hk) (by omega)]
  have inside := swizzled_lt (show 128*(r%64)+(32*j.val+k) < 8192 by omega)
  have room : (boxOf d s q r hr).start+swizzled (128*(r%64)+(32*j.val+k)) < 230400 := by have := (boxOf d s q r hr).bounds; omega
  change (side.sh ((Prog.env (ℓ.prog program) t).window+Desc.address _ false 1 r k+0)).bind _ = _
  rw [element_at,Nat.add_zero,Nat.add_assoc 1024,← box_start d s q hr]
  exact side_byte h here maps room

end Lachesis.Gemm.Result
