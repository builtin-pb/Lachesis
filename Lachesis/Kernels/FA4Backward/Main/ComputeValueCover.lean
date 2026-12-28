import Kernels.FA4Backward.Main.ComputeValueNumber

/-! # Recovering an actual writer from a preceding product

Invert the two layouts separately. In the 128-row product the
register row's high bit comes from the column in the rank's output.
The write is the actual unit event of that issued record. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer Script

set_option maxHeartbeats 1350000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {w : Grad} {p : Product t} {slot : Option Nat}

theorem out_at {m : Mma} (ht : Active D t) (rank : block t+j=c)
    (lay : PairedLayout m) (row : r < 128) (lo : m.d ≤ d)
    (hi : d < m.d+(if m.m=128 then 64 else 128)) :
    (some 1,.cell c r d) ∈ outFp t j m := by
  rw [outFp,lay.cells]
  rcases lay.form with ⟨hm,_⟩|⟨hm,_⟩
  · rw [ite_eq_left hm] at hi
    refine List.mem_map.mpr ⟨(r%64,d-m.d+64*(r/64)),?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by rw [hm]; omega),
        List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩⟩
    simp only [lay.narrow hm,ht.launch,rank,Prod.mk.injEq,Loc.cell.injEq,true_and]
    omega
  rw [ite_eq_right (show m.m ≠ 128 by omega)] at hi
  refine List.mem_map.mpr ⟨(r,d-m.d),?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by rw [hm]; omega),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩⟩
  simp only [lay.wide hm,ht.launch,rank,Nat.add_sub_of_le lo]

theorem realization (step : Destination D t z k) :
    ∃ p slot, Kind D t k p slot ∧ p.x.d=z := by
  cases step with
  | score h i => exact ⟨_,_,.score h i,rfl⟩
  | gv h i => exact ⟨_,_,.gv h i,rfl⟩
  | value h i => exact ⟨_,_,.value h i,rfl⟩
  | key h i => exact ⟨_,_,.key h i,rfl⟩
  | query h q i => exact ⟨_,_,.query h q i,rfl⟩

theorem at_product (ht : Selected D t) (h : Kind D t k p slot) :
    (Main.actions D t)[site D t k]? = some (.mma p) := by
  have hit := (h.facts ht.active ht.even ht.elect).2.2
  rw [site,issuer_path D ht.role,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    Nat.add_comm 1,List.getElem?_cons_succ,Issuer.program,Issuer.leg,ite_eq_left ht.even,List.append_assoc,
    List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]

theorem cell_writer (path : Load.Evidence D H pos) (root : Pairing D t c)
    (step : Destination D t z k) (past : H.Present t (pos t n))
    (lt : site D t k < n) (row : r < 128) (lo : z ≤ d)
    (up : d < z+(if z=64 then 64 else 128)) :
    ∃ w, Matrix D H pos t c r d w z k ∧ H.X.Writes w := by
  obtain ⟨p,slot,kind,rfl⟩ := realization step
  rw [← kind.width] at up
  obtain ⟨_,_,hr,hs,_⟩ := (path.emb root.active).prior past
    ((path.emb root.active).mono lt) (at_product root.toSelected kind)
  obtain ⟨⟨b,v,rfl⟩,_⟩ := hs.1
  have lay := (kind.facts root.active root.even root.elect).1.layout
  obtain ⟨o,obs⟩ := Product.observed path.runs hr (by omega : c%2 < 2)
  obtain ⟨w,ev⟩ := obs.write
  have hit := out_at root.active root.rank.symm lay row lo up
  have wr : H.X.Writes w := by rw [Writes,acc?,ev]; rfl
  have operand : H.X.operand? w = none := by rw [Exec.operand?,acc?,ev]; rfl
  refine ⟨w,make_matrix kind hr row (.inl ⟨wr,operand⟩) lo up ?_,wr⟩
  exact ⟨root.active,.multiply root.role root.even root.elect kind hr
      ⟨c%2,by omega,root.rank.symm⟩ row (.inl ⟨.inl ⟨wr,operand⟩,lo,up⟩),
    ⟨o,obs.issue,by rw [issueOf,ev]⟩,payload_write ev,
    whole (dest_cells root.active) (fun _ => by rw [In,fp_unit ev]),
    Touch.output root.active ev (by simp [Op.operand?]) hit⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.cell_writer
