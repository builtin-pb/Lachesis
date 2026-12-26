import Kernels.TopkMask.RangeAllowed
import Kernels.TopkMask.LaneAccess
import Kernels.TopkMask.LaneTape

/-! # The only global writes after the pivot

The pivot load, optional initialization, key count and warp exchanges
all precede the output pass. None can write a global address, even if
a rendezvous issued a failure. -/

namespace Lachesis.TopkMask
open Front Exec

variable {S : Launches} {t : S.Thread} {H : History S} {E : H.E}
    {n m r pc i j k : Nat} {x : Ev (Option Nat × Loc)} {z : Record}
    {l : Option Nat × Loc} {xs : Actions}

theorem History.Allowed.of_meeting (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x) (hm : Lane.Meeting t m pc z)
    (own : (z.own[k]?).bind (·[j]?) = some x) : H.StateAccess E t := by
  have eq := hm.space H he own hl
  rw [hg] at eq
  cases eq

namespace Lane

private theorem opening_not_global {y : Told}
    (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x)
    (hit : (pc,z) ∈ opening t y) (own : (z.own[k]?).bind (·[j]?) = some x) : False := by
  rcases List.mem_cons.mp hit with eq | hm
  · obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    have hx := mem_flat own
    simp [Action.reads] at hx
    subst x
    exact History.not_shared hl hg he
  · split at hm
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      have hx := mem_flat own
      simp [Action.writes] at hx
      subst x
      exact History.not_shared hl hg he
    · cases hm

/-- Obtain the precise position of the output action and the reply
to the pivot read that determines the threshold for its mask. -/
theorem Mask.contents (mask : Mask t r m xs) :
    ∃ (y : Told) (p : Pick) (o : Replies) (pre : Actions),
      let out := masked t r (Radix.unkey ((y.own 0).loaded 4 (p.num 0) % 2^32)) Script.finish 0 (m+7) o
      pre[0]? = some (585,Action.reads [sharedWord t 2048] y) ∧
      xs = pre ++ out ∧
      ∀ {H : History S} {E : H.E} {l} {n k j pc : Nat} {x} {z : Record}, H.X.In E l →
        H.X.space l = .global → H.X.ev E = .own t (t,n) k x →
        (pc,z) ∈ pre → (z.own[k]?).bind (·[j]?) = some x → False := by
  obtain ⟨y,p,u,q,steps,extra,w,o,hlen,sites,ex,rfl⟩ := mask
  let pre := opening t y ++ Bar.item t Site.pivot m u ++ loads t q ++ steps ++ extra ++
    Bar.item t Site.totals (m+6) w
  refine ⟨y,p,o,pre,rfl,rfl,?_⟩
  intro H E l n k j pc x z hl hg he hmem own
  have hm {m pc' : Nat} (h : Meeting t m pc' z) : False := by
    have eq := h.space H he own hl
    rw [hg] at eq
    cases eq
  simp only [pre,List.mem_append] at hmem
  rcases hmem with (((((h|h)|h)|h)|h)|h)
  · exact opening_not_global hl hg he h own
  · exact hm (Meeting.of_item (pc := Site.pivot) rfl h)
  · obtain ⟨b, _, h⟩ := List.mem_map.mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    have hx := mem_flat own
    simp [Action.reads] at hx
    subst x
    exact History.not_shared (o := 2080 + 4 * cursor 1 t.2.2.val b) hl hg he
  · obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp h
    have ha' : a < 5 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨_,_,_,_,eq,rep⟩ := sites a ha'
    rw [ha] at eq
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact hm (Meeting.of_reply ha' rep)
  · rcases ex with rfl | ⟨_,_,_,_,_,rfl⟩
    · cases h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    have hx := mem_flat own
    simp [atom,Action.add] at hx
    subst x
    exact History.not_shared hl hg he
  · exact hm (Meeting.of_item (pc := Site.totals) rfl h)

end Lane

theorem History.Allowed.of_mask (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x) (hr : r < rows S.launches[t.1].ℓ)
    (mask : Lane.Mask t r m xs) (hit : xs[i]? = some (pc,z))
    (own : (z.own[k]?).bind (·[j]?) = some x) : H.Global E t := by
  obtain ⟨y,p,o,pre,_,eq,localOnly⟩ := mask.contents
  rw [eq] at hit
  have hi : pre.length ≤ i := by
    by_contra! hi
    rw [List.getElem?_append_left hi] at hit
    exact localOnly hl hg he (List.mem_of_getElem? hit) own
  rw [List.getElem?_append_right hi] at hit
  exact of_vector he hr
    (Lane.outputs t r (Radix.unkey ((y.own 0).loaded 4 (p.num 0) % 2^32)) (m+7) o) hit own

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Allowed.of_mask
