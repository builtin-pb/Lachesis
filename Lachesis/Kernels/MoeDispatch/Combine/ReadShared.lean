import Kernels.MoeDispatch.Combine.Aligned

/-! # Matching shared reads with their producing lanes -/

namespace Lachesis.Dispatch.Combine
open Front Exec
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    {R : Replay H route} {t : S.Thread} {a : Routes} {allow : Record → Prop}
    {P : H.Prefix t allow} {r : Record} {i k κ c b : Nat} {name : String}
    {e w : H.E} {access : Lachesis.Access Location Empty .thread}

private theorem Touch.readVec {κ q o} {v : Told}
    (hit : Touch (Dispatch.readVec (heapVec κ q o 4 4) .weak v)) : False := by
  obtain ⟨st,hs,ac,ha,share⟩ := hit
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨fp,j⟩,hp,eq⟩ := List.mem_map.mp ha
  obtain rfl := Ev.acc.inj eq
  have loc := List.mk_mem_zipIdx_iff_getElem?.mp hp
  rw [AllReduce.heapVec,List.getElem?_map] at loc
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp loc
  simp [Share,heapBytes] at share

private theorem Touch.store {κ x a : Nat} {out : Nat → Nat}
    (hit : Touch (Combine.store κ x a out)) : False := by
  obtain ⟨st,hs,ac,ha,share⟩ := hit
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp ha
  obtain rfl := Ev.acc.inj eq
  obtain ⟨_,_,eq⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  simp [←eq,Share,heapBytes] at share

private theorem read_activity {st : Nat} {v : Nat → Vector} {f : Bool}
    (hit : Touch r)
    (m : (i,r) ∈ activity t.1.val t.2.1.val C (t.1.val/48) (t.1.val%8)
      a.compact t.2.2.val st v f) :
    ∃ l z, Expected (S:=S) t C a l z ∧ r = oneRead l (.num z) := by
  simp only [activity,List.mem_append] at m
  rcases m with ((count|vec)|trig)|out
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp count)
    exact ⟨_,_,.count,rfl⟩
  · obtain ⟨_,_,m⟩ := List.mem_flatMap.mp vec
    rcases List.mem_append.mp m with loads|save
    · obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp loads
      rcases List.mem_cons.mp m with ptr|val
      · obtain ⟨_,rfl⟩ := Prod.mk.inj ptr
        exact ⟨_,_,.ptr k (List.mem_range.mp hk),rfl⟩
      rw [(Prod.mk.inj (List.mem_singleton.mp val)).2] at hit
      exact hit.readVec.elim
    rw [(Prod.mk.inj (List.mem_singleton.mp save)).2] at hit
    exact hit.store.elim
  · rw [(Prod.mk.inj (List.mem_singleton.mp trig)).2] at hit
    simp [Touch] at hit
  · rw [(Prod.mk.inj (List.mem_singleton.mp out)).2] at hit
    simp [Touch] at hit

private theorem sharing_no_read {v : Told}
    (h : Sharing (S:=S) t C a v i r) (hit : AllReduce.Record.Has r k (.acc access))
    (rd : access.op.reads) : False := by
  obtain ⟨j,hj⟩ := hit
  cases h <;> cases k <;> cases j <;>
    simp [countWrite,sourceWrite,writeVec,AllReduce.sharedVec] at hj
  all_goals subst access; contradiction

theorem Plan.read_shared (p : Plan P a) (cut : i < P.cut)
    (ev : H.X.ev e = .own t (t,i) k (.acc access)) (rd : H.X.Reads e)
    (share : Share access.fp) :
    active (S:=S) t C ∧ rowsStep (S:=S) t a < i ∧
      ∃ l z, Expected (S:=S) t C a l z ∧ access = ⟨l,.read .weak .ret (.num z)⟩ := by
  obtain ⟨n,j,key,own⟩ := H.own ev
  obtain rfl : i = n := (Prod.mk.inj key).2
  rw [ownAt,P.agree _ cut,Option.bind_some] at own
  obtain ⟨s,hs,hx⟩ := Option.bind_eq_some_iff.mp own
  have touch : Touch (P.recd i) := ⟨s,List.mem_of_getElem? hs,_,List.mem_of_getElem? hx,share⟩
  obtain ⟨hn,kind⟩ := p.touch (cut.trans_le p.last) touch
  have lt := kind.resolve_left (fun h => sharing_no_read h ⟨_,own⟩ (by
    simp only [Reads,acc?,ev,Option.any_some] at rd
    cases h : access.op <;> rw [h] at rd <;> exact rd))
  refine ⟨hn,lt,?_⟩
  have lower := (initial_lt_rows (S:=S) t a).trans lt
  have mem := (p.back.path.at_step lower.le (cut.trans_le p.last)).2.resolve_left
    (fun h => by rw [h] at touch; exact touch.silent)
  rw [records,ite_eq_left hn] at mem
  have late := (List.mem_append.mp mem).resolve_left (fun m =>
    (Nat.not_lt_of_ge lt) ((p.middle hn).path.record m).2.1)
  obtain ⟨l,z,expected,eq⟩ := read_activity touch late
  rw [eq] at own
  cases k <;> cases j <;> simp [oneRead] at own
  exact ⟨l,z,expected,own.symm⟩

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.read_shared
