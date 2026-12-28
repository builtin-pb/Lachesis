import Kernels.FA4Backward.Main.ComputeValueUnit

/-! # One paired product feeds the next

Consecutive chunks have the same output layout, even with a
different elected issuer or operand address. The accumulator
read covers exactly that footprint. -/

namespace Lachesis.Backward.Main.Product
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {D : Setup S} {t u : S.Thread} {x y : Mma}
  {j r l n a k : Nat} {o s e w : H.E} {v : Val}

theorem sameOutput (ht : Active D t) (hu : Active D u) (same : block t = block u)
    (hx : PairedLayout x) (hy : PairedLayout y) (hm : x.m = y.m) (hd : x.d = y.d)
    (j : Nat) : outFp t j x = outFp u j y := by
  rw [outFp,outFp,hx.cells,hy.cells,hm]
  apply List.map_congr_left
  rintro ⟨r,n⟩ _
  have coord : x.dAt r n 2 = y.dAt r n 2 := by
    rcases hx.form with ⟨small,_⟩|⟨wide,_⟩
    · rw [hx.narrow small,hy.narrow (hm.symm.trans small)]
    rw [hx.wide wide,hy.wide (hm.symm.trans wide)]
  simp only [coord,ht.launch,hu.launch,same,hd]

theorem carry (ht : Active D t) (hx : PairedLayout x)
    (hr : r < x.m/2) (hl : l < 128)
    (read : H.X.ev e = .unit o ⟨outFp t j x,.read .weak (.feed .acc) v⟩)
    (write : H.X.ev w = .unit s ⟨outFp t j x,.write .weak a⟩)
    (rf : ∀ b ∈ outFp t j x, H.X.rf w b e)
    (item : (H.X.wv w).part 32 (128*r+l) = some k) :
    v.part 32 (128*r+l) = some k := by
  have rd : H.X.Reads e := by rw [Reads,acc?,read]; rfl
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,read]; rfl
  have fr : H.X.fp e = outFp t j x := by rw [fp_unit read]; exact out_map t j x
  have fw : H.X.fp w = outFp t j x := by rw [fp_unit write]; exact out_map t j x
  have ret := H.ok.wf.rv_wf _ rd
  rw [rv,fr] at ret
  rcases ret with ⟨obj,u,b,edge,eq⟩ | ⟨_,parts⟩
  · have hit := (H.ok.wf.rf_wf _ _ _ edge).2.2.2
    rw [In,fr] at hit
    rw [eq,H.ok.wf.rf_unique _ _ _ _ edge (rf _ hit),wv,acc?,write] at obj
    cases obj
  let b : Place := (some t.1.val,.cell (block t+j) (x.dAt r l 2).1 (x.d+(x.dAt r l 2).2))
  have atR : (outFp t j x)[128*r+l]? = some b := hx.out_get t j hr hl
  have width : (H.X.space b).bits = 32 := by
    rw [H.graph.space]
    simp [b,ht.launch,Launches.prog,D.ls,Vars.spaceOf,Space.bits]
  have got := (parts w b (rf _ (List.mem_of_getElem? atR))).2 _ (128*r+l) k
    atR (by rw [fw]; exact atR) (by rw [width]; exact item)
  rw [width] at got
  exact got

end Lachesis.Backward.Main.Product
#print axioms Lachesis.Backward.Main.Product.sameOutput
#print axioms Lachesis.Backward.Main.Product.carry
