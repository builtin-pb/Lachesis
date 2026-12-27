import Kernels.AllReduce.TransferNames
import Kernels.AllReduce.Ring.Thread

/-! # Vector component numbers and unique event names -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {t : S.Thread} {j r d g i k : ℕ} {x : Arr} {a b : H.E}

namespace Control.NormTransfers
variable (N : A.NormTransfers t)

theorem store_at (hx : x.Written) (hd : d < 2) :
    (((A.path t).recd (N.storeAt x)).own[0]?).bind (·[d]?) = some (.acc ⟨heapBytes t.1.val
      (9+x.nth) (8*(2*(896*t.2.1.val+t.2.2.val)+d)) 8,.write .weak ((N.words x).getD d 0 % 2^64)⟩) := by
  rw [N.store_record hx,show 8*(2*(896*t.2.1.val+t.2.2.val)+d) =
    14336*t.2.1.val+16*t.2.2.val+d*8 by omega]
  rcases hx with rfl|rfl <;> interval_cases d <;> rfl

theorem sum_at (hd : d < 4) :
    (((A.path t).recd N.saveAt).own[0]?).bind (·[d]?) = some (.acc ⟨sharedBytes t.1.val t.2.1.val
      rowName (16*t.2.2.val+4*d) 4,.write .weak (N.V d % 2^32)⟩) := by
  rw [N.sum_record]
  interval_cases d <;> rfl

theorem load_at (hg : g < 3) (hd : d < 4) :
    (((A.path t).recd (N.loadAt g)).own[0]?).bind (·[d]?) = some (.acc ⟨sharedBytes t.1.val t.2.1.val
      rowName (14336*g+16*t.2.2.val+4*d) 4,.read .weak .ret ((N.reader g).told.own d)⟩) := by
  rw [N.load_record hg]
  interval_cases d <;> rfl

theorem store_index {e} (hx : x.Written)
    (h : (((A.path t).recd (N.storeAt x)).own[k]?).bind (·[d]?) = some e) : k = 0 ∧ d < 2 := by
  obtain ⟨s,hs,hd⟩ := Option.bind_eq_some_iff.mp h
  rw [N.store_record hx] at hs
  cases k <;> simp [writeVec] at hs
  subst s
  have := (List.getElem?_eq_some_iff.mp hd).1
  simp only [List.length_map,List.length_zip,heapVec,List.length_range] at this
  omega

theorem sum_index {e}
    (h : (((A.path t).recd N.saveAt).own[k]?).bind (·[d]?) = some e) : k = 0 ∧ d < 4 := by
  obtain ⟨s,hs,hd⟩ := Option.bind_eq_some_iff.mp h
  rw [N.sum_record] at hs
  cases k <;> simp [writeVec] at hs
  subst s
  exact ⟨rfl,(List.getElem?_eq_some_iff.mp hd).1⟩

theorem load_index {e} (hg : g < 3)
    (h : (((A.path t).recd (N.loadAt g)).own[k]?).bind (·[d]?) = some e) : k = 0 ∧ d < 4 := by
  obtain ⟨s,hs,hd⟩ := Option.bind_eq_some_iff.mp h
  rw [N.load_record hg] at hs
  cases k <;> simp [readVec] at hs
  subst s
  exact ⟨rfl,(List.getElem?_eq_some_iff.mp hd).1⟩

end Control.NormTransfers

namespace Transfers
variable (T : Transfers B) {name : H.E → Name S.Thread Location}
    (valid : ∀ x, S.prog.evAt H.runs (name x) = some ((H.X.ev x).mapE name))

include A valid in
private theorem name_at {e} (ev : H.X.ev a = .own t (t,i) 0 e) :
    ∃ l, name a = .own t i 0 l ∧ (((A.path t).recd i).own[0]?).bind (·[l]?) = some e := by
  obtain ⟨p,l,eq,nx,h⟩ := Prog.own_name valid ev
  obtain rfl : i = p := (Prod.mk.inj eq).2
  rw [ownAt,(A.path t).agree _ ((A.path t).seen (A.aligned t) ev)] at h
  exact ⟨l,nx,h⟩

include valid in
private theorem store_name {hn v} (hx : x.Written)
    (ev : H.X.ev a = .own t (t,(T.norm t hn).storeAt x) 0
      (.acc ⟨heapBytes t.1.val (9+x.nth) (8*i) 8,.write .weak v⟩)) :
    name a = .own t ((T.norm t hn).storeAt x) 0 (i%2) := by
  obtain ⟨l,nx,h⟩ := name_at (A:=A) valid ev
  have lt := ((T.norm t hn).store_index hx h).2
  have eq := Option.some.inj (h.symm.trans ((T.norm t hn).store_at hx lt))
  have fp := congrArg (fun a => a.fp[0]?) (Ev.acc.inj eq)
  simp [heapBytes] at fp
  rwa [show i%2 = l by omega]

theorem store_once (ha : T.Store j r x i a) (hb : T.Store j r x i b) : a = b := by
  obtain ⟨_,hw,t,hn,ht,hp,ea⟩ := ha
  obtain ⟨_,_,s,hm,hs,hq,eb⟩ := hb
  have := (H.norm_dims t hn).2
  have := (H.norm_dims s hm).2
  have eq : s = t := thread_ext (hs.trans ht.symm) (by omega) (by omega)
  subst s
  obtain ⟨_,inj,_,valid,_⟩ := H.graph
  exact inj ((T.store_name valid hw ea).trans (T.store_name valid hw eb).symm)

include valid in
private theorem sum_name {hn v}
    (ev : H.X.ev a = .own t (t,(T.norm t hn).saveAt) 0
      (.acc ⟨sharedBytes t.1.val t.2.1.val rowName (16*t.2.2.val+4*d) 4,.write .weak v⟩)) :
    name a = .own t (T.norm t hn).saveAt 0 d := by
  obtain ⟨l,nx,h⟩ := name_at (A:=A) valid ev
  have lt := ((T.norm t hn).sum_index h).2
  have eq := Option.some.inj (h.symm.trans ((T.norm t hn).sum_at lt))
  have fp := congrArg (fun a => a.fp[0]?) (Ev.acc.inj eq)
  simp [sharedBytes] at fp
  rwa [show d = l by omega]

theorem sum_once (ha : T.Sum t d a) (hb : T.Sum t d b) : a = b := by
  obtain ⟨_,_,ea⟩ := ha
  obtain ⟨_,_,eb⟩ := hb
  obtain ⟨_,inj,_,valid,_⟩ := H.graph
  exact inj ((T.sum_name valid ea).trans (T.sum_name valid eb).symm)

end Transfers
end Lachesis.AllReduce.History
