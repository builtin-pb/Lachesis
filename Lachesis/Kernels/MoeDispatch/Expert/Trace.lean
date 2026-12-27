import Kernels.MoeDispatch.Expert.Plan
import Kernels.MoeDispatch.Send.Layout

/-! # The client's vector reads and writes -/

namespace Lachesis.Dispatch.Expert
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {i x u v : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem read (H : History S C) (hk : t.1.val/8%6 = 3)
    (hv : 256*x + u < 896 * (8*C.slots (t.1.val/48)))
    (p : T.Walk i i 0 0 (initial [x,u]) []) :
    let v := 256*x+u
    let m := C.slots (t.1.val/48)
    ∃ first a, T.Walk i (after i m v) 11 0 [(5,16*v)]
      (trigger i first ++ [(i+5,scalar (S := S) t.1 1 4)] ++
        receive (S := S) t.1 (t.1.val%8) i C.capacity m v a) := by
  let r := t.1.val%8
  let m := C.slots (t.1.val/48)
  let b := C.buffer r r
  let v := 256*x+u
  have h := H.expert_text t hk
  have call := H.contract.call t.1
  rw [hk] at call
  have hd : S.launches[t.1].d = expertText.program := by rw [call]; rfl
  have hm : m ≤ C.capacity := (H.contract.valid.step _ (H.contract.bound t.1)).2.1
  have hc := H.contract.valid.room
  have hv' : v < 2^32 := by dsimp [v]; omega
  have sum : widths.sum = 7456 := rfl
  have max : 8*m*widths.sum/16 < 2^32 := by rw [sum]; omega
  obtain ⟨first,p⟩ := p.launchDependents h rfl rfl
  have p := p.alu (ns := [x]) (w := x) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x,256,u]) (w := v) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mul_comm x]; exact Nat.mod_eq_of_lt hv')
  have p := p.alu (ns := [v,16]) (w := 16*v) h rfl rfl rfl rfl rfl
    (by rw [a_wide hv' (by decide),Nat.mul_comm])
  have p := p.loadScalar (idx := 1) (x := 6) (n := 4) (v := 8*m*widths.sum/16) H h rfl rfl hd
    (.inl rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.alu (ns := [v,8*m*widths.sum/16]) (w := ind (8*m*widths.sum/16 ≤ v)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt hv',Nat.mod_eq_of_lt max])
  have p := p.branch (w := ind (8*m*widths.sum/16 ≤ v)) h rfl rfl rfl
  by_cases live : v < 8*m*widths.sum/16
  · rw [ite_eq_left (ind_zero (Nat.not_le.mpr live))] at p
    have g := H.buffers_at t.1 (show r < 8 by unfold r; omega)
    have hb : b + At.size C.capacity < 2^64 := g.bound
    have al : 128 ∣ b := H.contract.valid.buffer_aligned (show r < 8 by unfold r; omega) _
    have room := At.array_size hm (p := 3) (by decide)
    rw [At.array_end (p := 3) (by decide), At.payload_end] at room
    rw [sum] at live
    have lim : At.payload C.capacity+16*v+16 ≤ At.size C.capacity := by omega
    have pos : b+(At.payload C.capacity+16*v) < 2^64 := by omega
    have p := p.loadScalar (idx := 0) (x := 8) (n := 8) (v := b+At.payload C.capacity) H h rfl rfl hd
      (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
    have p := p.alu (ns := [b+At.payload C.capacity,16*v]) (w := b+(At.payload C.capacity+16*v)) h
      rfl rfl rfl rfl rfl (by rw [a_add,Nat.add_assoc,Nat.mod_eq_of_lt pos])
    obtain ⟨a,_,p⟩ := p.read4 h rfl rfl
      (show some (ofInt 64 (↑(b+(At.payload C.capacity+16*v)) + 0)) = some (b+(At.payload C.capacity+16*v))
        from congrArg some (ofInt_add (by omega) pos))
      (H.elems_heap t (.inl rfl) g (k := 4) (u := 4) (o := At.payload C.capacity+16*v) (by decide)
        (by change (b+(At.payload C.capacity+16*v))%16 = 0; unfold At.payload At.align; omega) lim)
    refine ⟨first,a,?_⟩
    simp only [after,receive,show 256*x+u < 8*C.slots (t.1.val/48)*widths.sum/16 from by rw [sum]; exact live,
      ↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr (Nat.le_of_not_lt live))] at p
    refine ⟨first,.all,?_⟩
    simp only [after,receive,show ¬256*x+u < 8*C.slots (t.1.val/48)*widths.sum/16 from live,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem write (H : History S C) (hk : t.1.val/8%6 = 3)
    (hv : v < 896 * (8*C.slots (t.1.val/48)))
    (p : T.Walk i i 11 0 [(5,16*v)] []) :
    ∃ y, T.Walk i (i+7) (S.prog.env t).code.length 0 []
      (send (S := S) t.1 (t.1.val%8) i C.capacity v (C.direct (t.1.val/48) (t.1.val%8)) y ++
        [(i+6,⟨[[.exit]],[]⟩)]) := by
  let j := t.1.val/48
  let r := t.1.val%8
  let d := C.direct j r
  let b := C.buffer r r
  let src := C.tensor j r 4
  let dst := if d then b+At.contributions C.capacity else C.tensor j r 5
  have hj : j < C.count := H.contract.bound t.1
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h := H.expert_text t hk
  have call := H.contract.call t.1
  rw [hk] at call
  have hd : S.launches[t.1].d = expertText.program := by rw [call]; rfl
  have hm := (H.contract.valid.step _ hj).2.1
  have hlen : 16*v+16 ≤ 8*C.slots j*rowBytes := by unfold rowBytes j; omega
  have srcReg := H.tensor_at t.1 (p := 4) (i := 0) (by
    rw [hk]; simp only [Calls.tensors]; split <;> rfl)
  have srcBound : src + 8*C.slots j*rowBytes < 2^64 := srcReg.bound
  have srcAlign : 16 ∣ src := H.contract.valid.aligned j hj r hr 4 (by decide)
  have dstReg :
      ∃ a m o b' n, Region S.launches[t.1] a m b' n ∧
        a = (if d then r else 9) ∧
        o = (if d then At.contributions C.capacity+16*v else 16*v) ∧
        dst + 16*v = b'+o ∧ (b'+o)%16 = 0 ∧ o+16 ≤ n := by
    by_cases direct : d = true
    · have g := H.buffers_at t.1 hr
      have align : 128 ∣ b := H.contract.valid.buffer_aligned hr _
      refine ⟨r,r,At.contributions C.capacity+16*v,b,At.size C.capacity,g,
        (ite_eq_left direct).symm,(ite_eq_left direct).symm,?_,?_,?_⟩
      · rw [show dst = b+At.contributions C.capacity from ite_eq_left direct,Nat.add_assoc]
      · unfold At.contributions At.align; omega
      · unfold At.size rowBytes
        unfold rowBytes at hlen
        omega
    · have g := H.tensor_at t.1 (p := 5) (i := 1) (by
        rw [hk]; simp only [Calls.tensors]; rw [ite_eq_right direct]; rfl)
      have align := H.contract.valid.aligned j hj r hr 5 (by decide)
      exact ⟨9,localMem j r 5,16*v,C.tensor j r 5,8*C.slots j*rowBytes,g,
        (ite_eq_right direct).symm,(ite_eq_right direct).symm,
        by unfold dst; rw [ite_eq_right direct],by omega,hlen⟩
  obtain ⟨a,m,o,b',n,g,ga,go,atDst,align,end_⟩ := dstReg
  have bd := g.bound
  have p := p.loadScalar (idx := 2) (x := 13) (n := 8) (v := src) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.loadScalar (idx := 3) (x := 14) (n := 8) (v := dst) H h rfl rfl hd
    (.inr rfl) rfl rfl rfl rfl (by rw [call]; rfl) trivial
  have p := p.alu (ns := [src,16*v]) (w := src+16*v) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [dst,16*v]) (w := b'+o) h rfl rfl rfl rfl rfl
    (by rw [a_add,atDst,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨w,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(src+16*v) + 0)) = some (src+16*v) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) srcReg (k := 4) (u := 4) (o := 16*v) (by decide)
      (by change (src+16*v)%16 = 0; omega) hlen)
  let y : VectorRead := ⟨w,c⟩
  have p := p.put (xs := [y.get 0,y.get 1,y.get 2,y.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(b'+o) + 0)) = some (b'+o) from
      congrArg some (ofInt_add (by omega) (by omega)))
    rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 4) (o := o) (by decide) align end_)
  have p := p.exit h rfl rfl
  rw [ga,go] at p
  exact ⟨y,p⟩

theorem trace (P : H.Prefix t (fun _ => True)) (hk : t.1.val/8%6 = 3) :
    Nonempty (Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val)
      (C.direct (t.1.val/48) (t.1.val%8))) := by
  obtain ⟨hx,hu⟩ := H.expert_dims t hk
  have hv : 256*t.2.1.val+t.2.2.val < 896*(8*C.slots (t.1.val/48)) := by
    unfold rowBytes at hx
    omega
  have ent := P.beginAt (H.expert_regs t hk)
  obtain ⟨f,a,before⟩ := read H hk hv ent.resume
  obtain ⟨y,after⟩ := write H hk hv before.resume
  refine ⟨f,a,y,?_⟩
  have run := (ent.join before).join after
  simp only [actions,List.append_assoc] at run ⊢
  exact run

end Lachesis.Dispatch.Expert
#print axioms Lachesis.Dispatch.Expert.trace
