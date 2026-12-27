import Kernels.MoeDispatch.Area.All
import Kernels.MoeDispatch.Launch.Source
import Kernels.MoeDispatch.Choice.ID

/-! # The four transmitted tensors are immutable

The routing ID and the four data words that include that ID use the
very same initial bytes. Recover each 32-bit word from read-from. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends) (R : H.Ready)
    {t : S.Thread} {e : H.E} {i k b p j r off : Nat} {v : Val}

private theorem unpack {x : Nat} (f : Nat → Nat) (n : Nat)
    (parts : ∀ i < n, bits x (8*i) 8 = f i) :
    ((List.range n).map fun i => f i * 256^i).sum + x / 256^n * 256^n = x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      Nat.add_assoc,← parts k (by omega)]
    have step : bits x (8*k) 8 * 256^k + x/256^(k+1)*256^(k+1) = x/256^k*256^k := by
      rw [bits,pow_mul,show 2^8=256 by decide,pow_succ,← Nat.div_div_eq_div_mul,
        Nat.mul_comm (256^k) 256,← Nat.mul_assoc,Nat.mul_comm (x/256^k/256),
        ← Nat.add_mul,Nat.mod_add_div]
    rw [step]
    exact ih fun i hi => parts i (by omega)

include D R
theorem fixed (hp : p < 4) (wr : H.X.Writes e)
    (hit : H.X.In e (byte (localMem j r p) b)) : H.X.IsInit e := by
  by_contra ni
  have typed := D.by_area R (Area.private_at j r b (show p < 7 by omega)) wr ni hit
  interval_cases p <;> cases typed

theorem input_value (hk : t.1.val/8%6=1) (hp : p < 4)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (8+p) off 4,.read .weak .ret v⟩)) :
    let m := localMem (t.1.val/48) (t.1.val%8) p
    ∃ x, v=.num x ∧ x<2^32 ∧ ∀ b < 4, bits x (8*b) 8 = (C.data m (off+b)).val := by
  have fp := H.heap_own ev (Send.input H t.1 hk hp).memory
  have rd : H.X.Reads e := by rw [Reads,acc?,ev]; rfl
  rw [← show H.X.rv e = v by rw [rv,acc?,ev]; rfl]
  apply H.parts rd fp
  intro b hb w rf
  obtain ⟨ww,_,mem,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  exact H.private_init (by unfold localMem; omega) ww (D.fixed R hp ww mem) mem

theorem ids : H.IDReads := by
  intro t hk hn hu i e v ev
  obtain ⟨x,rfl,lt,parts⟩ := D.input_value R hk (by decide : 2 < 4) ev
  have hx := unpack _ 4 parts
  rw [Nat.div_eq_of_lt (show x < 256^4 from lt),Nat.zero_mul,Nat.add_zero] at hx
  exact congrArg Val.num hx.symm

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.ids
