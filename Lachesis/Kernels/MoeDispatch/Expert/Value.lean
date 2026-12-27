import Kernels.MoeDispatch.Launch.Source
import Kernels.MoeDispatch.Launch.Vector
import Kernels.MoeDispatch.Launch.Records

/-! # Values copied out by the expert

Private tensor 4 contains the supplied expert output. A store
names the four returned words from the immediately preceding vector
load. That load must itself be present whenever its store is observed.
-/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i k r m a o b n v : Nat}
    {e : H.E} {d : Bool} {x : Ev Location}

theorem History.vector_word {vec : VectorRead} {j : Nat}
    (pa : P.Aligned) (ev : H.X.ev e = .own t (t,i) k x)
    (record : P.recd j = readVec (heapVec t.1.val a o 4 4) .weak vec.told)
    (lt : j < i) (hb : b < 4) (mem : S.launches[t.1].memory a = n) (data : Nat → Nat)
    (given : ∀ w, H.X.ev w = .own t (t,j) 0
        (.acc ⟨heapBytes t.1.val a (o+4*b) 4,.read .weak .ret (vec.told.own b)⟩) →
      ∀ z < 4, ∀ y, H.X.rf y (byte n (o+4*b+z)) w → puts H.X y n (o+4*b+z) (data z)) :
    ∀ z < 4, bits (vec.get b % 2^32) (8*z) 8 = data z := by
  obtain ⟨w,hw,_⟩ := History.Prefix.before4 pa ev lt record hb
  have rd : H.X.Reads w := by simp [Reads,acc?,hw,Op.reads]
  obtain ⟨y,hy,small,parts⟩ := H.parts rd (H.heap_own hw mem) data (given w hw)
  have eq : vec.told.own b = .num y := by simpa [rv,acc?,hw,Op.rv?] using hy
  rw [AllReduce.VectorRead.get,AllReduce.reply,eq,Val.loaded,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show y < 2^32 from small)]
  exact parts

namespace Expert.Plan

theorem origin (p : Plan P r m v d) (hk : t.1.val/8%6 = 3) (pa : P.Aligned)
    (ev : H.X.ev e = .own t (t,after (entry t.1.val) m v+5) k x)
    (hb : b < 4)
    (untouched : ∀ ⦃w z⦄, H.X.Writes w →
      H.X.In w (byte (localMem (t.1.val/48) (t.1.val%8) 4) z) → H.X.IsInit w) :
    ∀ z < 4, bits (p.y.get b % 2^32) (8*z) 8 =
      (C.data (localMem (t.1.val/48) (t.1.val%8) 4) (16*v+4*b+z)).val := by
  have src := H.tensor_at t.1 (i := 0) (p := 4) (by
    rw [hk]; simp only [Calls.tensors]; split <;> rfl)
  refine History.vector_word (vec := p.y) pa ev p.output_read (by omega) hb src.memory
    (fun z => (C.data (localMem (t.1.val/48) (t.1.val%8) 4) (16*v+4*b+z)).val) ?_
  intro w _ z _ y rf
  obtain ⟨write,_,mem,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  exact H.private_init (by unfold localMem; omega) write (untouched write mem) mem

end Expert.Plan

end Lachesis.Dispatch
