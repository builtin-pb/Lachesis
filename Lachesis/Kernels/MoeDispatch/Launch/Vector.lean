import Kernels.MoeDispatch.Launch.Grid
import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Prefix

/-! # Events of four-word vectors

The component index in the vector is also the last coordinate of the
event name. In particular two different stores in one instruction
cannot both supply the same word.
-/

namespace Lachesis.Dispatch.History.Prefix
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {i k j b z a o : Nat} {xs : List Nat}
    {x : Ev Location} {e f : H.E} {v : Told}

theorem read4 (cut : i < P.cut)
    (record : P.recd i = readVec (heapVec t.1.val a o 4 4) .weak v) (hb : b < 4) :
    ownAt H.runs t i 0 b = some (.acc ⟨heapBytes t.1.val a (o+4*b) 4,
      .read .weak .ret (v.own b)⟩) := by
  rw [ownAt,P.agree _ cut,record]
  interval_cases b <;> rfl

theorem before4 (pa : P.Aligned) (ev : H.X.ev e = .own t (t,j) k x) (lt : i < j)
    (record : P.recd i = readVec (heapVec t.1.val a o 4 4) .weak v) (hb : b < 4) :
    ∃ f, H.X.ev f = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val a (o+4*b) 4,
      .read .weak .ret (v.own b)⟩) ∧ H.X.po f e :=
  H.earlier_po ev lt (read4 (lt.trans (pa.seen ev)) record hb)

theorem write4 (cut : i < P.cut)
    (record : P.recd i = writeVec (heapVec t.1.val a o 4 4) .weak 4 xs)
    (hb : b < 4) (hz : xs[b]? = some z) :
    ownAt H.runs t i 0 b = some (.acc ⟨heapBytes t.1.val a (o+4*b) 4,
      .write .weak (z%2^32)⟩) := by
  rw [ownAt,P.agree _ cut,record]
  have addr : (heapVec t.1.val a o 4 4)[b]? = some (heapBytes t.1.val a (o+4*b) 4) := by
    interval_cases b <;> rfl
  have zipped : ((heapVec t.1.val a o 4 4).zip xs)[b]? =
      some (heapBytes t.1.val a (o+4*b) 4,z) := List.getElem?_zip_eq_some.mpr ⟨addr,hz⟩
  simp only [AllReduce.writeVec,List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,zipped]
  rfl

theorem once4 (pa : P.Aligned)
    (record : P.recd i = writeVec (heapVec t.1.val a o 4 4) .weak 4 xs)
    {u w : Nat}
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val a (o+4*b) 4,.write .weak u⟩))
    (hf : H.X.ev f = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val a (o+4*b) 4,.write .weak w⟩)) :
    e = f := by
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  have key {e v} (ev : H.X.ev e = .own t (t,i) 0
      (.acc ⟨heapBytes t.1.val a (o+4*b) 4,.write .weak v⟩)) : name e = .own t i 0 b := by
    obtain ⟨p,j,eq,at_,mem⟩ := Prog.own_name valid ev
    obtain rfl : i = p := (Prod.mk.inj eq).2
    rw [ownAt,P.agree _ (pa.seen ev),record] at mem
    simp only [AllReduce.writeVec,List.getElem?_cons_zero,Option.bind_some,List.getElem?_map] at mem
    obtain ⟨⟨ls,y⟩,hz,hit⟩ := Option.map_eq_some_iff.mp mem
    have pos := (List.getElem?_zip_eq_some.mp hz).1
    have bound := (List.getElem?_eq_some_iff.mp pos).1
    simp only [AllReduce.heapVec,List.length_map,List.length_range] at bound
    have addr : (heapVec t.1.val a o 4 4)[j]? = some (heapBytes t.1.val a (o+4*j) 4) := by
      interval_cases j <;> rfl
    obtain rfl := Option.some.inj (pos.symm.trans addr)
    have eq := congrArg (fun a => a.fp[0]?) (Ev.acc.inj hit)
    simp [AllReduce.heapBytes] at eq
    rwa [show b = j by omega]
  exact inj ((key he).trans (key hf).symm)

end Lachesis.Dispatch.History.Prefix
