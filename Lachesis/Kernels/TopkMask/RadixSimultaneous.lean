import Kernels.TopkMask.RadixSharedCases
import Kernels.TopkMask.Between
import Kernels.TopkMask.LaneOne

/-! # Shared accesses with the same barrier count

The two initial words are written by thread zero. In the body the
barrier count determines both digit and interval. The pivot read and
the clearing store to the warp accumulator can share a count but use
different words. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i j u o n m k l : Nat} {e f : H.E}
  {a b : Op Empty .thread} {A : Crew T κ c i}

private theorem scratch_unique
    (he : H.X.ev e = .own (A.thread 0) (A.thread 0,(T (A.thread 0)).path.pos
      ((A.body 0).maskIndex 1)) k (.acc ⟨Lane.sharedWord (A.thread 0) 1024,.write .weak 0⟩))
    (hf : H.X.ev f = .own (A.thread 0) (A.thread 0,(T (A.thread 0)).path.pos
      ((A.body 0).maskIndex 1)) l (.acc ⟨Lane.sharedWord (A.thread 0) 1024,.write .weak 0⟩)) :
    e = f := by
  let t := A.thread 0
  let r := A.body 0
  let z := Action.writes .weak [Lane.sharedWord t 1024] [0]
  have get : r.last[1]? = some (588,z) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,eq⟩ := r.mask
    rw [eq,Lane.opening,ite_eq_left (A.lane 0 (by decide))]
    rfl
  have stage {k e x} (h : H.X.ev e = .own t (t,(T t).path.pos (r.maskIndex 1)) k x) :
      k = 0 ∧
        (H.runs t)[(T t).path.pos (r.maskIndex 1)]? = some z := by
    obtain ⟨p,seen,_,_,_,hit,eq,own⟩ := (T t).cover h
    obtain rfl := (T t).path.inc.injective eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans (r.mask_get get)))
    have run := (T t).get seen (r.mask_get get)
    exact ⟨(VectorPass.one_stage own).1,run⟩
  obtain ⟨rfl,run⟩ := stage he
  obtain ⟨rfl,_⟩ := stage hf
  exact H.one_event run rfl he hf

theorem simultaneous (clean : ¬H.X.Failed)
    (bounds : ∀ {d}, A.Ready d 22 → ∀ v < 256, A.sums d 0 v ≤ maxGlobal)
    (hj : j < 1024) (hu : u < 1024)
    (left : A.Point j n e (.acc ⟨Lane.sharedWord (A.thread j) o,a⟩))
    (right : A.Point u m f (.acc ⟨Lane.sharedWord (A.thread u) o,b⟩))
    (eq : n = m) (ne : e ≠ f) (write : H.X.Writes e) :
    H.X.AtomicWith e f ∨ H.X.Cause e f ∨ H.X.Cause f e := by
  cases left with
  | setup h =>
    cases right with
    | setup g =>
      have same : j = u := (A.lane j hj).symm.trans
        (h.initial.2.trans (g.initial.2.symm.trans (A.lane u hu)))
      subst u
      exact (ne (h.same_write g)).elim
    | _ => omega
  | pivot h =>
    have w : a.writes := by
      rw [Writes,acc?,h.event] at write
      cases a <;> exact write
    exact (Bool.false_ne_true (h.no_write.symm.trans w)).elim
  | @digit d p _ _ _ h =>
    have hd := h.hd
    have hp := h.hb
    cases right with
    | @digit d' p' _ _ _ g =>
      have hp' := g.hb
      obtain rfl : d' = d := by omega
      obtain rfl : p' = p := by omega
      refine no_conflict clean (A.between clean) hj hu h g ?_ (fun _ => bounds) ne write
      intro vote
      exact A.earlier clean h.event (A.launch j hj) (A.cta j hj) hd (by decide)
        (by rw [h.clock clean,A.start_eq hj]; omega)
    | _ => omega

theorem unordered (clean : ¬H.X.Failed)
    (bounds : ∀ {d}, A.Ready d 22 → ∀ v < 256, A.sums d 0 v ≤ maxGlobal)
    (hj : j < 1024) (hu : u < 1024) (ho : o < 2080)
    (left : (A.body j).Uses o e a) (right : (A.body u).Uses o f b)
    (ne : e ≠ f) (write : H.X.Writes e) (ef : ¬H.X.Cause e f) (fe : ¬H.X.Cause f e) :
    H.X.AtomicWith e f := by
  have hk := (A.launch j hj).trans (A.launch u hu).symm
  have hc := (A.cta j hj).trans (A.cta u hu).symm
  have clock {n m k l}
      (he : H.X.ev e = .own (A.thread j) (A.thread j,n) k
        (.acc ⟨Lane.sharedWord (A.thread j) o,a⟩))
      (hf : H.X.ev f = .own (A.thread u) (A.thread u,m) l
        (.acc ⟨Lane.sharedWord (A.thread u) o,b⟩))
      (no : ¬H.barAt (A.thread j) n) (nf : ¬H.barAt (A.thread u) m) :
      H.barIndex (A.thread j) n = H.barIndex (A.thread u) m := by
    rcases lt_trichotomy (H.barIndex (A.thread j) n) (H.barIndex (A.thread u) m) with lt|eq|gt
    · exact (ef (History.shared_order he hf hk hc lt no)).elim
    · exact eq
    · exact (fe (History.shared_order hf he hk.symm hc.symm gt nf)).elim
  rcases point_or_tail left clean ho hj with ⟨n,h⟩|⟨lo,_,_,he,no,first⟩
  · obtain ⟨_,_,he,no,time⟩ := h.location clean hj
    rcases point_or_tail right clean ho hu with ⟨m,g⟩|⟨ro,_,_,hf,nf,second⟩
    · obtain ⟨_,_,hf,nf,last⟩ := g.location clean hu
      have eq := clock he hf no nf
      exact (simultaneous clean bounds hj hu h g (by omega) ne write).resolve_right
        (fun h => h.elim ef fe)
    · have eq := clock he hf no nf
      have endTime := h.last
      rcases second with ⟨_,_⟩|⟨_,_⟩ <;> omega
  · rcases point_or_tail right clean ho hu with ⟨m,g⟩|⟨_,_,_,hf,nf,second⟩
    · obtain ⟨_,_,hf,nf,last⟩ := g.location clean hu
      have eq := clock he hf no nf
      have endTime := g.last
      rcases first with ⟨_,_⟩|⟨_,_⟩ <;> omega
    · have eq := clock he hf no nf
      rcases first with ⟨_,rfl,rfl,rfl⟩|⟨_,_,_,rfl⟩ <;>
        rcases second with ⟨_,rfl,rfl,rfl⟩|⟨_,_,_,rfl⟩
      · subst o
        exact (ne (scratch_unique he hf)).elim
      · omega
      · omega
      · exact (H.gpu_strong he hf hk
          (by rw [scope?,acc?,he]; rfl) (by rw [scope?,acc?,hf]; rfl)
          (fun _ _ => word_eq hk hc _)).atomic

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.unordered
