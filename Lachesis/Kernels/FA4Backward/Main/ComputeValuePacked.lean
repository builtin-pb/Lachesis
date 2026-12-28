import Kernels.FA4Backward.Main.ComputeValueCells
import Kernels.FA4Backward.Main.ComputeValueWrites
import Kernels.FA4Backward.Main.ComputeValueTable

/-! # What reaches a packed A operand

An answer carries 1024 cells, each containing two bf16 factors.
All cells are covered by the lane stores, so the read cannot return
an object. The choice of one half then commutes with truncating the
32-bit write. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {D : Setup S} {u : S.Thread}
  {a i d turn : Nat} {v : Val} {e o : H.E}

private theorem cut {x y r z : Nat}
    (h : bits x (32*(8*r+z/2)) 32 = bits y (32*0) 32) :
    bits x (16*(16*r+z)) 16 = bits y (16*(z%2)) 16 := by
  have item := congrArg (fun a => bits a (16*(z%2)) 16) h
  simp only [bits] at item ⊢
  rw [bits_mod _ _ _ _ (by omega),bits_mod _ _ _ _ (by omega),
    Nat.div_div_eq_div_mul,← pow_add,
    show 32*(8*r+z/2)+16*(z%2) = 16*(16*r+z) by omega] at item
  simpa only [Nat.mul_zero,pow_zero,Nat.div_one] using item

private theorem packedRead (D : Setup S) (h : Active D u)
    (read : H.X.ev e = .unit o ⟨packedFp u a (256*d+8*i),.read .weak (.feed .tmem) v⟩)
    (f : Nat → Nat → Nat)
    (links : ∀ r < 128, ∀ z < 16,
      let l : Place := (some 1,.cell (block u+a) r (256*d+(16*i+z)/2))
      ∃ w o' y, H.X.ev w = .unit o' ⟨[l],.write .weak y⟩ ∧
        H.X.rf w l e ∧ bits y (16*(z%2)) 16 = f r z) :
    ∀ r < 128, ∀ z < 16, v.part 16 (16*r+z) = some (f r z) := by
  have hr : H.X.Reads e := by rw [Exec.Reads,acc?,read]; rfl
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,read]; rfl
  have fr : H.X.fp e = packedFp u a (256*d+8*i) := by
    rw [fp_unit read]
    change (packedFp u a (256*d+8*i)).map _ = _
    simp only [packedFp,List.map_map]
    apply List.map_congr_left
    intro l hl
    obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl
    exact Launches.byte_own (by simp)
  have ret := H.ok.wf.rv_wf _ hr
  rw [rv,fr] at ret
  rcases ret with ⟨obj,s,l,src,eq⟩ | ⟨⟨x,rfl,_⟩,parts⟩
  · have hit := (H.ok.wf.rf_wf _ _ _ src).2.2.2
    rw [In,fr,packedFp] at hit
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
    obtain ⟨r,hr,j,hj,rfl⟩ := mem_rectangle.mp hb
    obtain ⟨w,o',y,store,rf,_⟩ := links r hr (2*j) (by omega)
    rw [show (16*i+2*j)/2 = 8*i+j by omega, ← Nat.add_assoc] at rf
    rw [h.launch] at src
    rw [eq,H.ok.wf.rf_unique _ _ _ _ src rf,Exec.wv,acc?,store] at obj
    cases obj
  intro r hr z hz
  let l : Place := (some 1,.cell (block u+a) r (256*d+(16*i+z)/2))
  obtain ⟨w,o',y,store,rf,half⟩ := links r hr z hz
  have atR : (packedFp u a (256*d+8*i))[8*r+z/2]? = some l := by
    rw [packedFp_get hr hz,h.launch]
  have atW : (H.X.fp w)[0]? = some l := by
    rw [fp_unit store]
    exact congrArg some (Launches.byte_own (by simp))
  have width : (H.X.space l).bits = 32 := by
    rw [H.graph.space]
    simp [l,Launches.prog,D.ls,Vars.spaceOf,Space.bits]
  have pay := (parts w l rf).2 _ _ (bits y (32*0) 32) atR atW (by
    rw [width,Exec.wv,acc?,store]; rfl)
  rw [width] at pay
  rw [← half]
  exact congrArg some (cut (Option.some.inj pay))

/-- The A half-words for the dV (d = 0) or dK (d = 1) unit. The
ordering obligation concerns only stores for the selected rank,
turn and chunk and identifies them by their instruction position. -/
theorem packedFactors (h : Active D u) (even : block u%2 = 0) (ht : turn < work D u)
    (ha : a < 2) (hi : i < 8) (hd : d < 2)
    (read : H.X.ev e = .unit o ⟨packedFp u a (256*d+8*i),.read .weak (.feed .tmem) v⟩)
    (all : S.prog.Executes H.runs H.X)
    (R : Producer D → Transfer) (pos : Producer D → Nat → Nat)
    (valid : ∀ p, (R p).Valid D p.t p.i)
    (present : ∀ p, ∃ m, ∀ j z, ((R p).records p.t p.i m []).reverse[j]? = some z →
      (H.runs p.t)[pos p j]? = some z)
    (T : Table) (stored : ∀ p : Producer D,
      let b := Load.batch D p.t
      let x := element D p.t p.i p.g p.j
      p.products (R p) = (T.prob b x.h x.i x.j,T.ds b x.h x.i x.j))
    (feed : ∀ p : Producer D, block p.t = block u+a → p.i = turn → p.column/16 = i →
      let l : Place := (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column/2))
      ∀ o' w y, H.X.ev o' = .own p.t (p.t,pos p (p.tensorSite d)) 0 (.issue .tcSt) →
        H.X.ev w = .unit o' ⟨[l],.write .weak y⟩ → H.X.rf w l e) :
    ∀ r < 128, ∀ z < 16,
      let c := 16*i+z
      v.part 16 (16*r+z) =
        some ((if d=0 then T.prob else T.ds) (Load.batch D u)
          (4*Load.pack D u+c%4) (32*(firstTile D u+turn)+c/4) (256*pairX D u+128*a+r)) := by
  refine packedRead D h read
    (fun r z => (if d=0 then T.prob else T.ds) (Load.batch D u)
      (4*Load.pack D u+(16*i+z)%4) (32*(firstTile D u+turn)+(16*i+z)/4)
      (256*pairX D u+128*a+r)) ?_
  intro r hr z hz l
  obtain ⟨p,⟨loc,time,row,col⟩,_⟩ := at_cell h even ht ha hr (c:=16*i+z) (by omega)
  obtain ⟨m,seen⟩ := present p
  obtain ⟨o',w,y,iss,wr,eq⟩ := p.tensor_event (valid p) all seen hd
  have rf := feed p loc time (by omega) o' w y iss wr
  rw [loc,row,col] at wr rf
  rw [col,show (16*i+z)%2 = z%2 by omega] at eq
  obtain ⟨b,x⟩ := p.coordinates h even ha loc
  have actual := stored p
  dsimp only at actual
  rw [b,x,row,col,time] at actual
  refine ⟨w,o',y,wr,rf,eq.trans ?_⟩
  by_cases key : d=0
  · rw [if_pos key,if_pos key]
    exact (Prod.mk.inj actual).1
  rw [if_neg key,if_neg key]
  exact (Prod.mk.inj actual).2

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.packedFactors
