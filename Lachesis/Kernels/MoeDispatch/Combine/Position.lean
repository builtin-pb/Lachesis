import Kernels.MoeDispatch.Combine.Aligned

/-! # Inverting the store of an output vector -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes}
    {i : Nat} {e : H.E} {r : Record}

def iteration (t : S.Thread) (a : Routes) (z : Nat) :=
  startLoop a.compact.count (rowsStep (S:=S) t a+1) + cost a.compact.count*z

def storage (t : S.Thread) (a : Routes) (z : Nat) :=
  saveAt a.compact.count (iteration (S:=S) t a z)

private def writesRow (r : Record) : Bool :=
  r.own.flatten.any fun x => match x with
    | .acc ⟨l,.write .weak _⟩ => match l with
      | (_, .heap 8 _)::_ => true
      | _ => false
    | _ => false

private theorem absent {rs : Actions} (mem : (i,r) ∈ rs) (has : writesRow r)
    (all : rs.all (fun p => !writesRow p.2)) : False := by
  have h := List.all_eq_true.mp all _ mem
  simp [has] at h

set_option maxRecDepth 8000 in
private theorem position (p : Plan P a) (has : writesRow r)
    (mem : (i,r) ∈ (admission t.1.val ++ grid (S:=S) t.1 (entry t.1.val) ++
       announce (S:=S) t.1 C (t.1.val%8) t.2.1.val t.2.2.val (entry t.1.val+14) p.f p.c p.s) ++
       records (S:=S) t C a p.data) :
    ∃ z < trips t.2.2.val, i = storage (S:=S) t a z ∧
      r = store t.1.val t.2.1.val (t.2.2.val+256*z) (p.data.vectors z).out := by
  rcases List.mem_append.mp mem with front|back
  · rcases List.mem_append.mp front with init|send
    · rcases List.mem_append.mp init with adm|grid'
      · exact (absent adm has (by unfold admission; split <;> rfl)).elim
      exact (absent grid' has rfl).elim
    apply (absent send has ?_).elim
    unfold announce
    split_ifs <;> rfl
  unfold records at back
  split at back
  case isFalse => exact (absent back has rfl).elim
  rcases List.mem_append.mp back with first|loop'
  · rcases List.mem_append.mp first with pre|warp
    · exact (absent pre has rfl).elim
    apply (absent warp has ?_).elim
    unfold compaction firstWarp fetchIndex publishCount
    split_ifs <;> rfl
  simp only [activity,List.mem_append] at loop'
  rcases loop' with ((count|vec)|trig)|out
  · exact (absent count has rfl).elim
  · obtain ⟨z,hz,m⟩ := List.mem_flatMap.mp vec
    rcases List.mem_append.mp m with pulls'|save
    · obtain ⟨_,_,m⟩ := List.mem_flatMap.mp pulls'
      exact (absent m has rfl).elim
    exact ⟨z,List.mem_range.mp hz,Prod.mk.inj (List.mem_singleton.mp save)⟩
  · exact (absent trig has rfl).elim
  exact (absent out has rfl).elim

theorem Plan.saved (p : Plan P a) (pa : P.Aligned) {off v}
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val 8 off 4,.write .weak v⟩)) :
    ∃ z < trips t.2.2.val, i = storage (S:=S) t a z ∧
      P.recd i = store t.1.val t.2.1.val (t.2.2.val+256*z) (p.data.vectors z).out := by
  have cut := pa.seen ev
  obtain ⟨n,j,eq,hit⟩ := H.own ev
  obtain rfl : i = n := (Prod.mk.inj eq).2
  rw [ownAt,P.agree _ cut,Option.bind_some] at hit
  obtain ⟨s,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
  have has : writesRow (P.recd i) :=
    List.any_eq_true.mpr ⟨_,List.mem_flatten.mpr ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? hx⟩,rfl⟩
  apply position p has
  exact ((p.front.join p.back).path.at_step (Nat.zero_le _) (cut.trans_le p.last)).2.resolve_left
    (by intro eq; rw [eq] at has; contradiction)

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.saved
