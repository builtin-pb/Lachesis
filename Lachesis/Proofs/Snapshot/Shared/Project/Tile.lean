import Proofs.Snapshot.Shared.Project.Delivery

/-! # The only writes by a unit are to the box and the completion word -/
namespace Lachesis.Project
open Flow

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L}
    {x y n m j : Nat} {cs : List (Src Nat)} {map : Tmap} {rm u : List (Access L Nat .unit)}
    {a : Access L Nat .unit} {lm : List L} {loc : Nat → L} {l : L}

theorem Descriptor.placedOnly (d : Descriptor e y map rm) {m : Tmap} (eq : e.tmap y = some m) :
    map = m ∧ rm = [] := by
  cases d with
  | placed h => exact ⟨Option.some.inj (h.symm.trans eq),rfl⟩
  | fetched h => rw [eq] at h; contradiction

theorem placedPacket {mask : Option Nat}
    (run : Took e s (.cpBulk dw (.sp .global) dst src (.tile [cs]) (some mb) cm g) r z)
    (hd : s.val e dst = some x) (hs : s.val e src = some y) (hb : s.val e mb = some m)
    (hc : cm.mapM (s.val e) = some mask) {map : Tmap} (hm : e.tmap y = some map)
    (unit : r.unit[j]? = some u) :
    ∃ w ad, (e.dests dw mask)[j]? = some (w,ad) ∧ Packet e s cs x y m g w ad map [] u := by
  obtain ⟨_,_,w,ad,p,rm,hs',hc',atD,result⟩ := packet run hd hb unit (by
    intro a atA missing
    cases Option.some.inj (atA.symm.trans hs)
    rw [hm] at missing
    contradiction)
  cases Option.some.inj (hs'.symm.trans hs)
  cases Option.some.inj (hc'.symm.trans hc)
  obtain ⟨rfl,rfl⟩ := result.1.placedOnly hm
  exact ⟨_,_,atD,result⟩

theorem Delivery.signal (d : Delivery e s cs x n map [] u lm loc) :
    ∃ w, u[2]? = some (Access.signal lm (.mb 0 (-n)) w) := by
  obtain ⟨_,_,_,_,_,v,_,rfl,_⟩ := d
  exact ⟨v,rfl⟩

theorem Delivery.written (d : Delivery e s cs x n map [] u lm loc)
    (ha : u[j]? = some a) (wr : a.op.writes = true) (mem : l ∈ a.fp) :
    (∃ i < n, loc i = l) ∨ j = 2 ∧ l ∈ lm := by
  obtain ⟨_,_,ld,lf,_,_,_,rfl,perm,_⟩ := d
  have payload (inData : l ∈ ld ++ lf) : ∃ i < n, loc i = l := by
    obtain ⟨i,hi,same⟩ := List.mem_map.mp (perm.mem_iff.mp inData)
    exact ⟨_,List.mem_range.mp hi,same⟩
  rcases j with _|(_|(_|j))
  · cases Option.some.inj ha; cases wr
  · cases Option.some.inj ha
    exact .inl (payload (List.mem_append_left _ mem))
  · cases Option.some.inj ha
    exact .inr ⟨rfl,mem⟩
  simp only [List.nil_append,List.cons_append,List.getElem?_cons_succ] at ha
  have inTail := List.mem_of_getElem? ha
  split at inTail
  · contradiction
  cases List.mem_singleton.mp inTail
  exact .inl (payload (List.mem_append_right _ mem))

theorem Delivery.writes (d : Delivery e s cs x n map [] u lm loc)
    (ha : a ∈ u) (wr : a.op.writes = true) (mem : l ∈ a.fp) :
    (∃ j < n, loc j = l) ∨ l ∈ lm := by
  obtain ⟨_,pos⟩ := List.mem_iff_getElem?.mp ha
  exact (d.written pos wr mem).imp_right And.right

theorem Touch.payload {dw : Win} {dst src mb : Src Nat} {cm : Option (Src Nat)} {g : Bool}
    (h : Touch r l true)
    (run : Took e s (.cpBulk dw (.sp .global) dst src (.tile [cs]) (some mb) cm g) r z) :
    ∃ k : Nat, ∃ u a, r.unit[k]? = some u ∧ a ∈ u ∧ a.op.writes = true ∧ l ∈ a.fp := by
  rcases h with ⟨st,ac,_,_⟩ | ⟨unit,ha,mem,wr⟩
  · rw [(tensorIssues run).1] at st
    cases List.mem_singleton.mp st
    simp at ac
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp unit
  exact ⟨j,_,_,hj,ha,wr,mem⟩

end Lachesis.Project
