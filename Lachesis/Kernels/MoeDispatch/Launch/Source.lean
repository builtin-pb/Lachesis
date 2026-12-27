import Kernels.MoeDispatch.Launch.Address
import Kernels.AllReduce.Ring.Initial

/-! # Read-from and byte extraction

A global word can be supplied by four initial events. The statement
also applies when a unique vector store supplies the whole word.
-/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C)
    {e w : H.E} {m off n : Nat}

theorem parts (rd : H.X.Reads e) (fp : H.X.fp e = globalBytes m off n)
    (f : Nat → Nat)
    (value : ∀ i < n, ∀ w, H.X.rf w (byte m (off+i)) e → puts H.X w m (off+i) (f i)) :
    ∃ v, H.X.rv e = .num v ∧ v < 2^(8*n) ∧ ∀ i < n, bits v (8*i) 8 = f i := by
  have src (w l) (rf : H.X.rf w l e) : (H.X.wv w).obj = false := by
    have hl := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    rw [In,fp] at hl
    obtain ⟨i,lt,rfl⟩ := AllReduce.globalBytes.mem.mp hl
    obtain ⟨_,_,_,put⟩ := value i lt w rf
    cases val : H.X.wv w <;> rw [val] at put <;> first | rfl | cases put
  obtain ⟨v,hv⟩ := (H.ok.wf.rv_wf _ rd).number src
  have bound := H.ok.rv_num_lt rd hv
  rw [fp,width_sum (AllReduce.globalBytes.eight H.graph),AllReduce.globalBytes.length] at bound
  refine ⟨v,hv,bound,?_⟩
  intro i hi
  let l := byte m (off+i)
  have he : (H.X.fp e)[i]? = some l := by rw [fp]; exact AllReduce.globalBytes.get hi
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total e l rd (List.mem_of_getElem? he)
  obtain ⟨_,k,hw,put⟩ := value i hi w rf
  have sp : (H.X.space l).bits = 8 := by rw [H.graph.space]; rfl
  rcases H.ok.wf.rv_wf _ rd with ⟨obj,_⟩|⟨_,parts⟩
  · rw [hv] at obj; cases obj
  have got := (parts w l rf).2 i k (f i) he hw (by rw [sp]; exact put)
  rw [hv,sp] at got
  exact Option.some.inj got

theorem private_init {b : Nat} (tensor : 8 ≤ m) (write : H.X.Writes w)
    (init : H.X.IsInit w) (mem : H.X.In w (byte m b)) :
    puts H.X w m b (C.data m b).val := by
  obtain ⟨l,u,ev⟩ := init
  rw [In,fp,ev] at mem
  obtain rfl : byte m b = l := List.mem_singleton.mp mem
  have data : S.init m b = some (C.data m b) := by
    rw [H.contract.program]
    simp [Calls.program,Calls.init,Nat.not_lt.mpr tensor]
  refine ⟨write,0,by rw [fp,ev]; rfl,?_⟩
  rw [wv,ev,H.graph.initial_value ev]
  simp [byte,Launches.prog,data,Val.part,bits]

end Lachesis.Dispatch.History
