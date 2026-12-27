import Kernels.MoeDispatch.Stage.Select

/-! # A copy of 16 bytes, from staging into the return area -/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 (fun _ => True))}
    {j x u a : Nat}

def delta (u a : Nat) := 16*u + 4096*a

set_option maxRecDepth 10000 in
theorem locations (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256)
    (ha : a < (if u < 128 then 4 else 3)) :
    let n := t.1.val/48
    let r := t.1.val%8
    let off := x*rowBytes + 16*u + 4096*a
    let sa := src C n r x + delta u a
    let da := dst C r x + delta u a
    sa < 2^64 ∧ da < 2^64 ∧
    (S.prog.env t).elems (.sp .global) 4 4 sa = some (heapVec t.1.val 8 off 4 4) ∧
    (S.prog.env t).elems (.sp .global) 4 4 da =
      some (heapVec t.1.val r (At.contributions C.capacity+off) 4 4) := by
  let n := t.1.val/48
  let r := t.1.val%8
  let w := C.buffer r r
  let s := C.tensor n r 5
  let off := x*rowBytes + 16*u + 4096*a
  have hn : n < C.count := H.contract.bound t.1
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have hm := (H.contract.valid.step n hn).2.1
  have hh : x < 8*C.slots n := hx
  have target := H.buffers_at t.1 hr
  have source := H.tensor_at t.1 (p := 5) (i := 0) (by rw [hk]; simp [Calls.tensors,staged])
  have hb : w+At.size C.capacity < 2^64 := target.bound
  have hs : s+8*C.slots n*rowBytes < 2^64 := source.bound
  have al : 128 ∣ w := H.contract.valid.buffer_aligned hr _
  have as' : 16 ∣ s := H.contract.valid.aligned n hn r hr 5 (by decide)
  have endS : off+16 ≤ 8*C.slots n*rowBytes := by
    unfold off rowBytes; split at ha <;> omega
  have endD : At.contributions C.capacity+off+16 ≤ At.size C.capacity := by
    unfold At.size rowBytes; unfold rowBytes at endS; omega
  have sAddr : src C n r x + delta u a = s+off := by unfold src s off delta; omega
  have dAddr : dst C r x + delta u a = w+(At.contributions C.capacity+off) := by unfold dst w off delta; omega
  dsimp only
  rw [sAddr,dAddr]
  refine ⟨by omega,by omega,?_,?_⟩
  · exact H.elems_heap t (.inl rfl) source (k := 4) (u := 4) (o := off) (by decide)
      (by change (s+off)%16 = 0; unfold off rowBytes; omega) endS
  · exact H.elems_heap t (.inl rfl) target (k := 4) (u := 4) (o := At.contributions C.capacity+off) (by decide)
      (by change (w+(At.contributions C.capacity+off))%16 = 0
          unfold At.contributions At.align off rowBytes; omega) endD

def loopRegs (C : Calls) (n r x u a : Nat) : Regs :=
  [(44,src C n r x),(52,dst C r x),(67,2),(70,delta u a),(71,4096),(74,(2^32-3+a)%2^32)]

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem body (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 256) (high : ¬ u < 128)
    (ha : a < 3)
    (p : T.Walk (j+52+9*a) (j+52+9*a) 81 0 (loopRegs C (t.1.val/48) (t.1.val%8) x u a) []) :
    ∃ v, T.Walk (j+52+9*a) (j+52+9*(a+1)) (if a+1 < 3 then 81 else 90) 0
      (loopRegs C (t.1.val/48) (t.1.val%8) x u (a+1))
      (copy t.1.val (t.1.val%8) C.capacity j x u a v) := by
  let n := t.1.val/48
  let r := t.1.val%8
  let s := src C n r x
  let d := dst C r x
  let off := delta u a
  have h := H.stage_text t hk
  obtain ⟨hs,hd,rs,rd⟩ := locations H hk staged hx hu (a := a) (by rw [ite_eq_right high]; exact ha)
  have p := p.alu (ns := [s,off]) (w := s+off) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hs)
  obtain ⟨z,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(s+off)+0)) = some (s+off) from congrArg some (ofInt_add (by omega) hs)) rs
  let v : VectorRead := ⟨z,c⟩
  have p := p.alu (ns := [d,off]) (w := d+off) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt hd)
  have p := p.put (xs := [v.get 0,v.get 1,v.get 2,v.get 3]) h rfl rfl
    (show some (ofInt 64 (↑(d+off)+0)) = some (d+off) from congrArg some (ofInt_add (by omega) hd)) rfl rd
  have p := p.alu (ns := [off,4096]) (w := delta u (a+1)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold off delta; omega)
  have p := p.alu (ns := [delta u (a+1)]) (w := delta u (a+1)) h rfl rfl rfl rfl rfl
    (by rw [a_cvt]; unfold delta; omega)
  let tick := (2^32-3+(a+1))%2^32
  have p := p.alu (ns := [(2^32-3+a)%2^32,1]) (w := tick) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold tick; omega)
  have p := p.alu (ns := [tick,0]) (w := ind (a+1 < 3)) h rfl rfl rfl rfl rfl
    (by unfold tick; interval_cases a <;> rfl)
  have p := p.branch (w := ind (a+1 < 3)) h rfl rfl rfl
  refine ⟨v,?_⟩
  simp only [ind_eq,ite_not] at p
  unfold copy readAt
  rw [ite_eq_right high,show j+53+9*a = j+52+9*a+1 by omega,
      show j+52+9*(a+1) = j+52+9*a+9 by omega]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Stage
