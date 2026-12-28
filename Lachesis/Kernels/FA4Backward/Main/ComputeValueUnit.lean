import Kernels.FA4Backward.Main.ComputeValueDots
import Kernels.FA4Backward.Main.ReductionSource

/-! # A paired result in a completed history

Both issue events in the record have the same opcode. Select the
rank by its event name and retain one common issuer for the reads
and the write. -/

namespace Lachesis.Backward.Main.Product
open Front Setup Exec
open FA4Causal (Dots)

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {t : S.Thread} {p : Product t}
  {u : Told} {v : Pick} {n j r l c : Nat} {o : H.E}

structure Observed (H : History S) (p : Product t) (n j : Nat) (u : Told) (v : Pick)
    (o : H.E) : Prop where
  issue : H.X.ev o = .own t (t,n) 0 (.issue p.x.issue)
  reads : ∀ i fp op, (p.inputs j)[i]? = some (fp,op) →
    ∃ e, H.X.ev e = .unit o ⟨fp,.read .weak (.feed op) (u.unit j i)⟩
  write : ∃ w, H.X.ev w = .unit o
    ⟨outFp t j p.x,.write .weak ((p.words j u v).foldr (fun z s => z+2^32*s) 0)⟩

private theorem unit_read {fp : List Place} {op : AsyncOperand} {i : Nat}
    (h : (p.inputs j)[i]? = some (fp,op)) :
    (p.unit j u v)[i]? =
      some ⟨fp,.read .weak (.feed op) (u.unit j i)⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [unit,List.getElem?_append_left (by simp [hi])]
  simp [List.getElem?_zipIdx,h]

private theorem unit_write (p : Product t) (j : Nat) (u : Told) (v : Pick) :
    (p.unit j u v)[(p.inputs j).length]? = some
      ⟨outFp t j p.x,.write .weak ((p.words j u v).foldr (fun z s => z+2^32*s) 0)⟩ := by
  rw [unit,List.getElem?_append_right (by simp)]
  simp only [List.length_map,List.length_zipIdx,Nat.sub_self]
  rfl

theorem observed (all : S.prog.Executes H.runs H.X)
    (hit : (H.runs t)[n]? = some (p.record u v)) (hj : j < 2) :
    ∃ o, Observed H p n j u v o := by
  obtain ⟨name,inj,cov,hn,_⟩ := all
  have own : ownAt H.runs t n 0 j = some (.issue p.x.issue) := by
    rw [ownAt,hit]
    interval_cases j <;> rfl
  obtain ⟨o,ho⟩ := cov (.own t n 0 j) (by simp [Prog.evAt,own])
  have items (i : Nat) (a : Lachesis.Access Place Nat .unit)
      (atI : (p.unit j u v)[i]? = some a) :
      ∃ e b, H.X.ev e = .unit o b ∧
        (⟨b.fp,b.op.mapR name⟩ : Lachesis.Access Place _ .unit) =
          ⟨a.fp,a.op.mapR (.unit t n j)⟩ := by
    have atUnit : ((p.record u v).unit[j]?).bind (·[i]?) = some a := by
      interval_cases j <;> exact atI
    obtain ⟨e,he⟩ := cov (.unit t n j i) (by
      simp only [Prog.evAt,hit,Option.bind_some]
      cases s : (p.record u v).unit[j]? with
      | none => simp [s] at atUnit
      | some xs => simp [s] at atUnit; simp [atUnit])
    obtain ⟨a',b,event,issuer,eq⟩ := Prog.unit_ev hn he hit atUnit
    rw [inj (issuer.trans ho.symm)] at event
    exact ⟨e,b,event,eq⟩
  refine ⟨o,Prog.ev_own hn ho own,?_,?_⟩
  · intro i fp op entry
    obtain ⟨e,⟨f,x⟩,read,eq⟩ := items i _ (unit_read entry)
    cases x <;> simp [Op.mapR] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact ⟨e,read⟩
  obtain ⟨w,⟨f,x⟩,write,eq⟩ := items _ _ (unit_write p j u v)
  cases x <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨w,write⟩

theorem Observed.loadA (h : Observed H p n j u v o) :
    ∃ e, H.X.ev e = .unit o ⟨p.rows j,
      .read .weak (.feed (if p.x.aTmem then .tmem else .src)) (u.unit j 0)⟩ :=
  h.reads 0 _ _ rfl

theorem Observed.loadB (h : Observed H p n j u v o) (hl : l < 128) :
    ∃ e, H.X.ev e = .unit o ⟨p.cols (l/64),.read .weak (.feed .src) (u.unit j (1+l/64))⟩ := by
  refine h.reads _ _ _ ?_
  rcases (show l/64=0 ∨ l/64=1 by omega) with e|e <;> rw [e] <;> rfl

theorem Observed.loadC (h : Observed H p n j u v o) (acc : p.x.accumulate = true) :
    ∃ e, H.X.ev e = .unit o ⟨outFp t j p.x,.read .weak (.feed .acc) (u.unit j 3)⟩ := by
  refine h.reads _ _ _ ?_
  rw [inputs,if_pos acc]; rfl

theorem out_map (t : S.Thread) (j : Nat) (x : Mma) :
    (outFp t j x).map (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).byte =
      outFp t j x := by
  simp only [outFp,List.map_map]
  apply List.map_congr_left
  intro i _
  exact Launches.byte_own (by simp)

theorem Observed.output (obs : Observed H p n j u v o) (h : p.Ready)
    (hr : r < p.x.m/2) (hl : l < 128) {a b : Nat → Nat}
    (ha : ∀ z < 16, (u.unit j 0).part 16 (16*r+z) = some (a z))
    (hb : ∀ z < 16, (u.unit j (1+l/64)).part 16 (16*(l%64)+z) = some (b z))
    (hc : (if p.x.accumulate then (u.unit j 3).part 32 (128*r+l) else some 0) = some c) :
    ∃ w y z, H.X.ev w = .unit o ⟨outFp t j p.x,.write .weak y⟩ ∧
      H.X.fp w = outFp t j p.x ∧ (H.X.wv w).part 32 (128*r+l) = some z ∧ Dots a b c z := by
  obtain ⟨w,wr⟩ := obs.write
  refine ⟨w,_,_,wr,?_,?_,h.dots hr hl ha hb hc v⟩
  · rw [fp_unit wr]
    exact out_map t j p.x
  rw [wv,acc?,wr]
  rfl

end Lachesis.Backward.Main.Product
#print axioms Lachesis.Backward.Main.Product.observed
#print axioms Lachesis.Backward.Main.Product.Observed.output
