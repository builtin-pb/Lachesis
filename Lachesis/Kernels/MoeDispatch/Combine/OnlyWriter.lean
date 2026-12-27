import Kernels.MoeDispatch.Combine.Position
import Kernels.MoeDispatch.Combine.Regions
import Kernels.MoeDispatch.Launch.Lanes

/-! # An output byte fixes its writing event

The row identifies a CTA. Dividing the vector number by the block
size determines the lane and iteration. Finally the byte offset
within that vector determines the component of the store. -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k j r b : Nat} {e f : H.E} {route : Router}

private theorem different {q off n op} (hq : q < 8)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val q off n,op⟩))
    (hit : H.X.In e (byte (localMem j r 6) b)) : False := by
  rw [In,H.heap_own ev (H.buffers_at t.1 hq).memory] at hit
  obtain ⟨_,_,eq⟩ := AllReduce.globalBytes.mem.mp hit
  simp only [byte,Prod.mk.injEq,Loc.heap.injEq,localMem] at eq
  omega

private theorem only (h : Access H t i k e) (hit : H.X.In e (byte (localMem j r 6) b)) :
    k = 0 ∧ ∃ off v, H.X.ev e =
      .own t (t,i) 0 (.acc ⟨heapBytes t.1.val 8 off 4,.write .weak v⟩) := by
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  cases h with
  | output _ _ _ stage ev => subst k; exact ⟨rfl,_,_,ev⟩
  | signal lane _ _ _ ev => exact (different lane ev hit).elim
  | pull peer _ _ _ _ _ _ _ ev => exact (different peer ev hit).elim
  | _ => rename_i ev; exact (different hr ev hit).elim

private theorem component {x a off v w : Nat} {out : Nat → Nat}
    (mem : (((store t.1.val x a out).own[0]?).bind (·[w]?)) =
      some (.acc ⟨heapBytes t.1.val 8 off 4,.write .weak v⟩)) :
    w < 4 ∧ off = x*rowBytes+16*a+w*4 := by
  simp only [store,AllReduce.writeVec,List.getElem?_cons_zero,Option.bind_some,List.getElem?_map] at mem
  obtain ⟨⟨ls,y⟩,hz,hit⟩ := Option.map_eq_some_iff.mp mem
  have pos := (List.getElem?_zip_eq_some.mp hz).1
  have bound := (List.getElem?_eq_some_iff.mp pos).1
  simp only [AllReduce.heapVec,List.length_map,List.length_range] at bound
  simp only [AllReduce.heapVec,List.getElem?_map,List.getElem?_range bound,
    Option.map_some,Option.some.injEq] at pos
  subst ls
  have eq := congrArg (fun x => x.fp[0]?) (Ev.acc.inj hit)
  simp [AllReduce.heapBytes] at eq
  exact ⟨bound,eq.symm⟩

theorem Replay.output_once (R : Replay H route) (ready : H.Ready)
    (scope : H.OutputOnly) (hj : j < C.count) (hr : r < 8)
    (ne : ¬H.X.IsInit e) (me : H.X.IsMemOp e) (he : H.X.In e (byte (localMem j r 6) b))
    (nf : ¬H.X.IsInit f) (mf : H.X.IsMemOp f) (hf : H.X.In f (byte (localMem j r 6) b)) :
    e = f := by
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  have key {e} (ni : ¬H.X.IsInit e) (me : H.X.IsMemOp e) (hit : H.X.In e (byte (localMem j r 6) b)) :
      ∃ (t : S.Thread), ∃ z w d, t.1.val = launch j 5 r ∧ t.2.2.val < 256 ∧
        t.2.2.val+256*z < 896 ∧ w < 4 ∧ d < 4 ∧
        b = t.2.1.val*rowBytes + 16*(t.2.2.val+256*z) + w*4 + d ∧
        name e = .own t (storage (S:=S) t (forThread (S:=S) route t) z) 0 w := by
    obtain ⟨t,i,k,id,hg⟩ := scope hj hr ni me hit
    have hc : t.1.val/8%6 = 5 := by unfold launch at id; omega
    have pa := R.aligned ready hc
    let p := R.path t hc
    obtain ⟨rfl,off,v,ev⟩ := only (p.access pa hc hg) hit
    obtain ⟨z,hz,eq,step⟩ := p.saved pa ev
    obtain ⟨u,w,key,nm,mem⟩ := Prog.own_name valid ev
    obtain rfl : i = u := (Prod.mk.inj key).2
    rw [ownAt,(R.view t).agree i (pa.seen ev),step,Option.bind_some] at mem
    obtain ⟨hw,base⟩ := component mem
    have hm := (H.tensor_at t.1 (i:=0) (p:=6) (by rw [hc]; rfl)).memory
    rw [In,H.heap_own ev hm] at hit
    obtain ⟨d,hd,addr⟩ := AllReduce.globalBytes.mem.mp hit
    simp only [byte,Prod.mk.injEq,Loc.heap.injEq] at addr
    have lane := (H.combine_dims t hc).2
    exact ⟨t,z,w,d,id,lane,(cover _ lane z).mp hz,hw,hd,by omega,by rw [nm,eq]⟩
  obtain ⟨u,z,w,d,hu,lu,xu,wu,du,bu,eu⟩ := key ne me he
  obtain ⟨v,y,x,g,hv,lv,xv,wv,dv,bv,fv⟩ := key nf mf hf
  unfold rowBytes at bu bv
  have same : u = v := thread_ext (hu.trans hv.symm) (by omega) (by omega)
  subst v
  obtain rfl : z = y := by omega
  obtain rfl : w = x := by omega
  exact inj (eu.trans fv.symm)

theorem Replay.output_safe (R : Replay H route) (ready : H.Ready)
    (scope : H.OutputOnly) (hj : j < C.count) (hr : r < 8) (b : Nat) :
    ¬ H.X.RaceAt (byte (localMem j r 6) b) := by
  rintro ⟨w,e,ww,mem,ni,ne,wl,el,diff,weak,_⟩
  exact ne_of_conflict ww ni diff weak (R.output_once ready scope hj hr ni (.inr ww) wl ne mem el)

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Replay.output_safe
