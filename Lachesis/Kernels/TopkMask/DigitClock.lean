import Kernels.TopkMask.TurnClock
import Kernels.TopkMask.RadixTurn
import Kernels.TopkMask.SiteBars
import Kernels.TopkMask.LaneCause

/-! # Locating an issued access between two CTA barriers

A complete prefix of b segments adds b barrier arrivals, independent
of the lane's branch and responses. Prefixes of the final segment add
none until its closing barrier. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t u : S.Thread} {T : H.Trace t} {U : H.Trace u}
  {i d b j pc : Nat} {z : Record} {e f : H.E} {x : Ev (Option Nat × Loc)}

theorem weight.blocks (g : Nat → Actions) {m n j : Nat} (hm : m < n)
    (hj : j ≤ (g m).length) (w : Nat) (hw : ∀ k < m, weight (g k) = w) :
    weight (((List.range n).flatMap g).take (blockStart g m + j)) =
      w*m + weight ((g m).take j) := by
  have hs : List.range n = List.range (m+1) ++ (List.range (n-(m+1))).map (m+1+·) := by
    rw [← List.range_add,Nat.add_sub_of_le hm]
  rw [hs,List.range_succ,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,
    List.append_assoc,blockStart,weight.before,weight.repeat_blocks g w hw,
    List.take_append_of_le_length hj]

namespace History.Trace

theorem work_time (T : H.Trace t) {k : Nat} (hi : i < T.seq.count)
    (hj : j ≤ (T.seq.atRow i).actions.length)
    (seen : T.seq.kPos i + 1 + j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.kPos i + 1 + j)) k x) :
    (T.seq.atRow i).limit = .num (TopkMask.k S.launches[t.1].ℓ (assigned t i)) ∧
    weight (T.seq.full.take (T.seq.kPos i + 1 + j)) =
      Sites.base S.launches[t.1].ℓ (t.2.1.val/3) i +
        weight ((T.seq.atRow i).actions.take j) := by
  have lim := T.earlier_limit he seen hi (by omega)
  have prev := T.counters hi.le (fun a ha =>
    T.earlier_limit he seen (ha.trans hi) ((T.seq.increasing ha).trans (by omega)))
  exact ⟨lim,by rw [T.work_weight hi hj,prev.2]⟩

theorem not_bar (T : H.Trace t) (hj : j < T.path.count)
    (hit : T.seq.full[j]? = some (pc,z)) (q : Lane.Quiet z) :
    ¬H.barAt t (T.path.pos j) := by
  rintro ⟨p,m,v,h⟩
  obtain rfl := Option.some.inj ((T.get hj hit).symm.trans h)
  exact q (k := 0) (j := 0) rfl (.inr ⟨_,_,_,rfl⟩)

end History.Trace

namespace Radix.Row
variable (r : Row T i)

theorem segment_weight (hd : d < 4) (hb : b < 25) (hj : j ≤ (r.segment d b).length) :
    weight ((T.seq.atRow i).actions.take (r.offset d b j)) = 4 + 25*d + b := by
  let g := (r.data d).block t i (T.seq.atRow i).phase d ((T.seq.atRow i).meets+4+25*d)
  have len : j < (g b).length := by
    simp only [g,PassData.block,List.length_append,Bar.item,List.length_cons,List.length_nil]
    exact Nat.lt_succ_of_le hj
  have part : blockStart g b + j < (r.passes d).length := block_lt g hb len
  have all := block_lt r.passes hd part
  have pos : r.offset d b j = (r.stage ++ r.first).length +
      (blockStart r.passes d + (blockStart g b + j)) := by
    simp only [offset,List.length_append,g,Nat.add_assoc]
  have sw : weight r.stage = 0 := weight.none t (fun _ => stage_quiet)
  have gw : ∀ k < b, weight (g k) = 1 := by
    intro k hk
    unfold g
    rw [PassData.block,weight.append,weight.segment _ _ _ _ _ (hk.trans hb),
      weight.bar]
  have qw : weight ((r.segment d b).take j) = 0 := by
    apply weight.silent
    exact fun _ _ h => Lane.free (t := t) (xs := r.segment d b)
      (fun _ => (r.data d).segment_tagged hb) (List.mem_of_mem_take h)
  rw [r.eq,pos,List.append_assoc,weight.before,weight.append,sw,weight.setup r.setup,
    List.take_append_of_le_length all.le,weight.blocks r.passes hd part.le 25
      (fun a ha => weight.digit (r.pass (ha.trans hd)))]
  change 0 + 4 + (25*d + weight (((List.range 25).flatMap g).take (blockStart g b + j))) = _
  rw [weight.blocks g hb len.le 1 gw]
  change 0 + 4 + (25*d + (1*b + weight ((r.segment d b ++ _).take j))) = _
  rw [List.take_append_of_le_length hj,qw]
  omega

variable {r}
namespace At

theorem time (a : r.At d b pc e x) :
    (T.seq.atRow i).limit = .num (TopkMask.k S.launches[t.1].ℓ (assigned t i)) ∧
    weight (T.seq.full.take (r.index d b a.j)) =
      Sites.base S.launches[t.1].ℓ (t.2.1.val/3) i + (4 + 25*d + b) := by
  have len := (List.getElem?_eq_some_iff.mp (r.work a.hd a.hb a.hit)).1
  obtain ⟨lim,ht⟩ := T.work_time r.live len.le a.seen a.event
  rw [r.segment_weight a.hd a.hb (List.getElem?_eq_some_iff.mp a.hit).1.le] at ht
  exact ⟨lim,ht⟩

theorem clock (a : r.At d b pc e x) (clean : ¬H.X.Failed) :
    H.barIndex t (T.path.pos (r.index d b a.j)) =
      Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + (4 + 25*d + b) := by
  have ho :
      Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3) i := (T.value r.live a.time.1).2 ▸ r.ordinary
  have v := T.seq.valid_at r.live
  unfold assigned at v
  have bd : 4 + 25*d + b ≤ 104 := by have := a.hd; have := a.hb; omega
  have hw : 4 + 25*d + b ≤ Sites.width S.launches[t.1].ℓ (t.2.1.val/3) i := by
    rw [Sites.width,ite_eq_left v,ite_eq_left ho]; omega
  rw [T.clock clean a.seen a.event,a.time.2,Sites.sites,Sites.within hw]
  unfold Sites.elapsed
  omega

theorem nonbar (a : r.At d b pc e x) :
    ¬H.barAt t (T.path.pos (r.index d b a.j)) :=
  T.not_bar a.seen (r.get a.hd a.hb a.hit)
    (Lane.free (t := t) (xs := r.segment d b) (fun _ => (r.data d).segment_tagged a.hb)
      (List.mem_of_getElem? a.hit))

theorem before {s : Row U i} {q c : Nat} {v w}
    (a : r.At d b pc e (.acc v)) (g : s.At d c q f (.acc w))
    (clean : ¬H.X.Failed) (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (lt : b < c) (ad : H.X.address e = H.X.address f) : H.X.Cause e f := by
  have ae := a.event
  have ge := g.event
  have regular {t : S.Thread} {i phase d b p j k e} {u} (a : Access t i phase d b p (.acc u))
      (h : H.X.ev e = .own t (t,j) k (.acc u)) :
      H.X.tcgen05 e = false ∧ H.X.proxy e = .generic := by
    cases a <;> simp [tcgen05,proxy,h]
  obtain ⟨ta,pa⟩ := regular a.access ae
  obtain ⟨tg,pg⟩ := regular g.access ge
  refine H.bar_cause ae ge hk hc ?_ a.nonbar ta tg pa pg ad
  rw [a.clock clean,g.clock clean,hc]
  rw [congrArg (fun κ : Fin S.launches.length => Sites.start S.launches[κ].ℓ (u.2.1.val/3) i) hk]
  omega

end At
end Radix.Row
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Radix.Row.At.before
