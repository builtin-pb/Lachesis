import Kernels.FA4Backward.Main.ComputeValueLoud
import Kernels.FA4Backward.Main.NamedPosition

/-! # Relating a passed action to its position in the event census

Two classifications of an initial segment agree at every visible
action. Use ComputeValueLoud's treatment of empty spill vectors.
Only the left classification needs a path. For the right one the
two local laws of an embedding suffice, even for a stopped thread. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {a : Act}
  {i j n m : Nat} {r : Record} {rs log : List Record} {f g : List Act}
  {pos left : Nat → Nat}

private theorem first_or_empty (h : Active D t) (ha : (actions D t)[i]? = some a)
    (sh : shape t a m r) :
    r.unit = [] ∨ (∃ y, (r.own[0]?).bind (·[0]?) = some y) ∨ ∃ l o ins, MeetR r l o ins := by
  have check (x : Point) (hp : point a = some x) :
      r.unit = [] ∨ (∃ y, (r.own[0]?).bind (·[0]?) = some y) ∨ ∃ l o ins, MeetR r l o ins := by
    obtain ⟨_,_,met⟩ := Named.point_head sh hp
    exact .inr (.inr ⟨_,_,_,met⟩)
  obtain ⟨_,all⟩ := Reduction.index h
  rcases all _ _ ha with other|⟨_,_,_,send⟩
  · cases other with
    | gate | take | stop | give => exact check _ rfl
    | load => obtain ⟨_,rfl⟩ := sh; exact .inl rfl
    | basic b =>
      cases b with
      | elect | send | recv | first | bar | tcWait | warpBarrier | tcLoad | tcStore | broadcast =>
        exact check _ rfl
      | start | exit | fence | commit | wait | seed =>
        obtain ⟨rfl,_⟩ := sh
        exact .inl rfl
      | poll | signal | store4 | stats =>
        obtain ⟨⟨_,rfl⟩,_⟩ := sh
        exact .inl rfl
      | score | kv | dq =>
        obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
        exact .inr (.inl ⟨_,rfl⟩)
      | report | tile | bulk | peer =>
        obtain ⟨⟨_,rfl⟩,_⟩ := sh
        exact .inr (.inl ⟨_,rfl⟩)
  cases send <;> obtain ⟨⟨_,rfl⟩,_⟩ := sh <;> exact .inr (.inl ⟨_,rfl⟩)

theorem seen_present (h : Active D t) (ha : (actions D t)[i]? = some a)
    (hr : (H.runs t)[n]? = some r) (cov : H.Covered t n)
    (sh : shape t a m r) (vis : ¬Hidden t r) : H.Present t n := by
  have existsAt {k j : Nat} {y : Ev Place} (atY : (r.own[k]?).bind (·[j]?) = some y) :
      H.Present t n := by
    obtain ⟨_,ev⟩ := cov (k:=k) (j:=j) (y:=y) (by rw [ownAt,hr,Option.bind_some]; exact atY)
    exact ⟨_,_,_,ev⟩
  rcases first_or_empty h ha sh with empty|⟨_,atY⟩|⟨_,_,_,met⟩
  · by_contra neg
    apply vis
    refine ⟨empty,?_⟩
    intro stage hs e he
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp he
    exact (neg (existsAt (k:=k) (j:=j) (y:=e) (by rw [hk,Option.bind_some]; exact hj))).elim
  · exact existsAt atY
  exact Named.present hr cov met

theorem track (h : Active D t)
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) pos)
    (path : (schedule (actions D) (finish D) t).Positions t 0 rs f log left)
    (acts : actions D t = f ++ g) (sub : List.IsPrefix rs (H.runs t))
    (cov : ∀ n < rs.length, H.Covered t n)
    (ha : f[i]? = some a) (hr : rs[left i]? = some r) (vis : ¬ Hidden t r) :
    pos i = left i := by
  obtain ⟨tail,atEnd⟩ := sub
  have full {j : Nat} {z : Act} (hj : f[j]? = some z) : (actions D t)[j]? = some z := by
    rw [acts,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1,hj]
  induction i using Nat.strong_induction_on generalizing a r with
  | ind i ih =>
    obtain ⟨r',_,hr',sh,_⟩ := path.seen _ _ ha
    have eq : r' = r := Option.some.inj (hr'.symm.trans hr)
    subst r'
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    have atR : (H.runs t)[left i]? = some r := by
      rw [← atEnd,List.getElem?_append_left lt,hr]

    have pe := seen_present h (full ha) atR (cov _ lt) sh.1 vis
    rcases emb.observed atR pe with quiet|⟨j,y,m,hy,eq,sh'⟩
    · exact (vis (.quiet quiet)).elim
    rcases lt_trichotomy i j with low|rfl|high
    · have strict := (emb.mono low).trans_eq eq
      obtain ⟨u,n,hu,su,_⟩ := emb.prior pe strict (full ha)
      have bound := strict.trans lt
      rw [← atEnd,List.getElem?_append_left bound] at hu
      have shown : ¬Hidden t u := fun hid => vis (Hidden.action h (full ha) su.1 sh.1 hid)
      rcases path.cover _ _ hu with q|⟨d,hd,ed⟩
      · exact (shown (.quiet q.1)).elim
      have earlier := path.mono.lt_iff_lt.mp (ed.trans_lt strict)
      rw [← ed] at hu
      have id := ih d earlier (List.getElem?_eq_getElem hd) hu shown
      exact ((emb.mono earlier).ne (id.trans ed)).elim
    · exact eq
    have jlt := high.trans (List.getElem?_eq_some_iff.mp ha).1
    have atJ : f[j]? = some y := by
      rwa [acts,List.getElem?_append_left jlt] at hy
    obtain ⟨u,_,hu,su,_⟩ := path.seen _ _ atJ

    have shown : ¬Hidden t u := fun hid => vis (Hidden.action h hy su.1 sh'.1 hid)
    have id := ih j high atJ hu shown
    exact ((path.mono high).ne (id.symm.trans eq)).elim

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.track
