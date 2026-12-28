import Kernels.FA4Backward.Main.ReduceTrace

/-! # Following a dQ word between the two engines

The word number in the 4096-byte source determines a unique storing
thread, vector and lane. The same three numbers select one of the
two 32-word reads and the entry in the paired MMA output.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j z k n : Nat}

/-- An issue in block `t` reads word `n` from this unique thread. -/
theorem owner (h : Active D t) (hn : n < 1024) :
    ∃! u : S.Thread, Active D u ∧ block u = block t ∧ warp u < 4 ∧
      4*tid u + 512*(n/512) + n%4 = n := by
  have cap : n/4%128 < (job t).ℓ.nthreads := by rw [h.threads]; omega
  let u : S.Thread := ⟨t.1,t.2.1,⟨_,cap⟩⟩
  have line : tid u = n/4%128 := rfl
  refine ⟨u,⟨⟨h.launch⟩,rfl,by unfold warp; omega,by omega⟩,?_⟩
  rintro v ⟨hv,hb,_,eq⟩
  exact thread_ext (u:=v) (v:=u) (hv.launch.trans h.launch.symm) hb (by omega)

/-- Both issued tensor loads use the row of the same warpgroup. -/
theorem read_slot (hw : warp t < 4) (hn : n < 64) :
    (cells t (if n < 32 then 64 else 96) 32)[n%32]? =
      some (some 1,.cell (block t) (tid t) (64+n)) := by
  have row : 32*(warp t%4)+lane t = tid t := by
    rw [Nat.mod_eq_of_lt hw]
    change 32*(tid t/32)+tid t%32 = _
    omega
  rw [cells,List.getElem?_map,List.getElem?_range (Nat.mod_lt _ (by decide)),Option.map_some,row,
    show (if n < 32 then 64 else 96)+n%32 = 64+n by split <;> omega]

theorem from_product (hu : Active D u) (pair : block u + block t%2 = block t)
    {x : Mma} (e : PairedLayout x) (hm : x.m = 128)
    (hw : warp t < 4) (hn : n < 64) :
    (cells t (if n < 32 then 64 else 96) 32)[n%32]? =
      (outFp u (block t%2) x)[128*(tid t%64)+(64*(tid t/64)+n)]? := by
  have lt : tid t < 128 := by unfold warp at hw; omega
  rw [read_slot hw hn,e.split_get hm lt hn,hu.launch,pair]

/-- Match the pair's output row and column with a valid caller cell.
This binds the payload, the RMW address and the contributor label. -/
theorem to_cell (h : Active D t) (hw : warp t < 4) (hi : i < work D t)
    (hj : j < 8) (hz : z < 2) (hk : k < 4) :
    let n := 4*tid t + 512*z + k
    let y := Strips.queryCell (Load.batch D t) (Load.pack D t) (tile D t i) (block t%2) j n
    y.Valid D.c ∧ pairX D t ∈ labels D.c y ∧ writer D.c y (pairX D t) = block t ∧
      accumulator D.c y = dest D t i j + 4*n ∧
      y.h = 4*Load.pack D t + tid t%4 ∧
      y.i = 32*tile D t i + 16*(block t%2) + tid t%64/4 ∧
      y.e = 64*(tid t/64) + (j*8+z*4+k) := by
  intro n y
  have hn : n < 1024 := (source_slot hw hz hk j).1
  obtain ⟨_,hp,hr,ha,hb,_,index⟩ := D.main_bounds t h.launch
  have low : firstQuery D.c (256*pairX D t)/32 ≤ tile D t i := Nat.le_add_right _ _
  obtain ⟨valid,label,owner',loc⟩ := Strips.query D.inv.sizes hb ha hp hr low (tile_lt hi) hj hn
  refine ⟨valid,label,owner'.trans index.symm,?_,?_,?_,?_⟩
  · rw [dest_eq]
    exact loc
  all_goals
    unfold warp at hw
    simp only [y,Strips.queryCell,n]
    omega

variable {H : History S}

private theorem read_event (all : S.prog.Executes H.runs H.X)
    {a pc m d : Nat} {u : Told} {l : Place}
    (hr : (H.runs t)[a]? = some (tcRead t m pc d u))
    (hc : (cells t d 32)[n]? = some l) :
    ∃ e f, H.X.ev e = .own t (t,a) 0 (.issue .tcLd) ∧
      H.X.ev f = .unit e ⟨[l],.read .weak (.feed .tmem) (u.unit 0 n)⟩ := by
  have own : ownAt H.runs t a 0 0 = some (.issue .tcLd) := by rw [ownAt,hr]; rfl
  have part : ((tcRead t m pc d u).unit[0]?).bind (·[n]?) =
      some (⟨[l],.read .weak (.feed .tmem) (u.unit 0 n)⟩ :
        Lachesis.Access Place Nat .unit) := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hc
    simp [tcRead,issue,List.getElem?_zipIdx,lt]
  obtain ⟨f,e,⟨fp,op⟩,ev,iss,_,eq⟩ := all.unit_event hr part own
  cases op <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨e,f,iss,ev⟩

/-- The actual consuming event and its issuing instruction. The selected
pick survives until read-from supplies a written numerical word. -/
theorem Captured.tensor {m b : Nat} {p : Fragment} {log : List Record}
    (h : Captured D t i m p b log)
    {A : Type} {q : Script A} {f : List A} {atLine : Nat → Nat}
    (trace : q.Positions t 0 (H.runs t) f log atLine)
    (all : S.prog.Executes H.runs H.X) (hw : warp t < 4) (hn : n < 64) :
    ∃ e r v w, H.X.ev e = .own t (t,atLine (b+2+n/32)) 0 (.issue .tcLd) ∧
      H.X.ev r = .unit e ⟨[(some 1,.cell (block t) (tid t) (64+n))],
        .read .weak (.feed .tmem) v⟩ ∧ p.raw n = v.loaded 4 w := by
  have loc := read_slot hw hn
  by_cases lo : n < 32
  · rw [ite_eq_left lo,Nat.mod_eq_of_lt lo] at loc
    obtain ⟨e,r,a,b'⟩ := read_event all (trace.lookup h.low) loc
    rw [show n/32 = 0 by omega,Fragment.raw,ite_eq_left lo]
    exact ⟨e,r,p.u.unit 0 n,p.v.num n,a,b',rfl⟩
  rw [ite_eq_right lo,show n%32 = n-32 by omega] at loc
  obtain ⟨e,r,a,b'⟩ := read_event all (trace.lookup h.high) loc
  rw [show n/32 = 1 by omega,Fragment.raw,ite_eq_right lo]
  exact ⟨e,r,p.u'.unit 0 (n-32),p.v'.num (n-32),a,b',rfl⟩

/-- Combine the load and spill at their actual instruction positions.
The shared address uses the index within the corresponding bulk read. -/
theorem Captured.transfer {m b : Nat} {p : Fragment} {log : List Record}
    (h : Captured D t i m p b log)
    {A : Type} {q : Script A} {f : List A} {atLine : Nat → Nat}
    (trace : q.Positions t 0 (H.runs t) f log atLine)
    (all : S.prog.Executes H.runs H.X) (hw : warp t < 4)
    (hj : j < 8) (hz : z < 2) (hk : k < 4) :
    let n := j*8+z*4+k
    let idx := 4*tid t+512*z+k
    ∃ e r g v w, H.X.ev e = .own t (t,atLine (b+2+n/32)) 0 (.issue .tcLd) ∧
      H.X.ev r = .unit e ⟨[(some 1,.cell (block t) (tid t) (64+n))],
        .read .weak (.feed .tmem) v⟩ ∧
      H.X.ev g = .own t (t,atLine (b+leading D t+j*width D t+z)) 0 (.acc
        ⟨sharedBytes (block t) (source j+4*idx) 4,.write .weak (v.loaded 4 w % 2^32)⟩) := by
  intro n idx
  obtain ⟨e,r,v,w,own,read,raw⟩ := h.tensor trace all hw (n:=n) (by unfold n; omega)
  obtain ⟨g,store⟩ := all.own_event ((h.sent j hj).store_word trace hz hk)
  refine ⟨e,r,g,v,w,own,read,?_⟩
  rw [← raw]
  rw [(source_slot hw hz hk j).2] at store
  exact store

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.to_cell
#print axioms Lachesis.Backward.Main.Reduce.Captured.transfer
