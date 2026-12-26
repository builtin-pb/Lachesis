import Kernels.TopkMask.RangeStageEvents
import Kernels.TopkMask.LaneCount

/-! # Shared keys, one writer and a different reader

The producing loop visits one vector at a time. In the radix and
masking loops a lane visits one scalar at a time. A local word index
gives the vector, owner thread and ordinal in that vector. -/

namespace Lachesis.TopkMask
open Front VectorPass

variable {S : Launches} {t u : S.Thread} {j e n b : Nat}

theorem History.key_owner (H : History S) (t : S.Thread) (hj : j < Lane.countVisits t) :
    ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
      ∃ n < count u, ∃ e < 4, Stage.word u n e = Lane.keyWord t j ∧
        col u n e = t.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 1 t.2.2.val j := by
  obtain ⟨_,hc⟩ := H.call t.1
  have h := (hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))).1
  have lt := (cursor_lt (.inl rfl) h (H.tid t)).mpr hj
  obtain ⟨hu,hn,hb,hx⟩ := cursor_cover (.inr rfl) h lt
  let x := cursor 1 t.2.2.val j
  let a := (x / 4) % 1024
  let n := x / (1024 * 4)
  let e := x % 4
  let u : S.Thread := ⟨t.1,t.2.1,⟨a,by rw [hc.nthreads]; exact hu⟩⟩
  have eq : cursor 4 u.2.2.val n + e = x := hx
  refine ⟨u,rfl,rfl,n,hn,e,hb,?_,?_⟩
  · exact (Stage.read_key (u := t) (t := u) rfl rfl eq.symm).symm
  · let start := t.2.1.val % 3 * chunk S.launches[t.1].ℓ
    exact (Nat.add_assoc start _ e).trans (congrArg (start + ·) eq)

namespace Stage

theorem overlap (H : History S) (he : e < 4) (hb : b < 4)
    {l : Option Nat × Loc} (hl : l ∈ word t j e) (hl' : l ∈ word u n b) :
    t = u ∧ j = n ∧ e = b := by
  simp only [word,Lane.sharedWord,List.mem_map,List.mem_range] at hl hl'
  obtain ⟨c,hc,eq⟩ := hl
  obtain ⟨d,hd,eq'⟩ := hl'
  obtain ⟨hk,hl⟩ := Prod.mk.inj (eq.trans eq'.symm)
  obtain ⟨_,hm,hi⟩ := Loc.byte.inj hl
  have hc' := (Prod.mk.inj (Option.some.inj hm)).1
  obtain ⟨ht,hj,he⟩ := cursor_inj (n := j) (n' := n) (.inr rfl)
    (H.tid t) (H.tid u) he hb (by omega)
  exact ⟨History.thread_inj t (Fin.ext (Option.some.inj hk)) hc' ht,hj,he⟩

theorem word_eq (H : History S) (he : e < 4) (hb : b < 4) (eq : word t j e = word u n b) :
    t = u ∧ j = n ∧ e = b := by
  have hm := List.mem_of_getElem? (show (word t j e)[0]? =
      some (some t.1.val,.byte smem (some (t.2.1.val,none))
        (2080 + 4 * cursor 4 t.2.2.val j + e * 4)) from rfl)
  exact overlap H he hb hm (eq ▸ hm)

end Stage
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.key_owner
#print axioms Lachesis.TopkMask.Stage.overlap
