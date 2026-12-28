import Kernels.FA4Backward.GlobalOrder

/-! # Race separation for the five grids -/

namespace Lachesis.Backward
open Front Setup Exec

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {l : Place} {e : H.E}

private theorem tag {t : S.Thread} {o : Option Nat} {z : Loc} (ho : o = some t.1.val)
    (eq : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).byte (o,z) = l)
    (sp : H.X.space l ≠ .global) : l.1 = some t.1.val := by
  subst o
  by_cases hp : ∀ i j, z ≠ .heap i j
  · rw [Launches.byte_own hp] at eq
    exact congrArg Prod.fst eq.symm
  push Not at hp
  obtain ⟨i,j,rfl⟩ := hp
  rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)] at eq
  exact (sp (eq ▸ H.global _)).elim

theorem History.private_tag (ni : ¬ H.X.IsInit e) (hi : H.X.In e l)
    (sp : H.X.space l ≠ .global) : l.1 = some (H.X.ctaOf e).1 := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own t rr k y =>
    rw [In,fp_own he] at hi
    obtain ⟨⟨o,z⟩,hit,eq⟩ := List.mem_map.mp hi
    obtain ⟨i,j,rfl,hj⟩ := H.own he
    obtain ⟨r,hr,st,hs,hy⟩ :
        ∃ r, (H.runs t)[i]? = some r ∧ ∃ st, r.own[k]? = some st ∧ st[j]? = some y := by
      simpa only [ownAt,Option.bind_eq_some_iff] using hj
    rw [H.graph.own_cta he]
    exact tag (H.own_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hs)
      (List.mem_of_getElem? hy) hit) eq sp
  | unit b y =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨t,n,d,j,r,y',_,hr,hj,issuer,eq⟩ := Prog.unit_name hn he
    have valid := hn b
    rw [issuer,Prog.evAt] at valid
    obtain ⟨v,atV,_⟩ := Option.map_eq_some_iff.mp valid
    have atB := Prog.ev_own hn issuer atV
    obtain ⟨u,who,ct⟩ := H.issuer ni
    simp only [thOf,he,atB,Option.some.injEq] at who
    subst u
    rw [ct]
    simp only [Lachesis.Access.mk.injEq] at eq
    rw [In,fp_unit he,eq.1] at hi
    obtain ⟨⟨o,z⟩,hit,mapped⟩ := List.mem_map.mp hi
    obtain ⟨us,hus,atJ⟩ := Option.bind_eq_some_iff.mp hj
    exact tag (H.unit_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hus)
      (List.mem_of_getElem? atJ) hit) mapped sp

theorem History.no_race (D : Setup S) (ok : H.Sound)
    (safe : ∀ z, ¬ H.X.RaceAt (some 1,z)) : ¬ H.X.Race := by
  rintro ⟨l,race⟩
  have issue := race
  obtain ⟨a,b,wa,mb,na,nb,ia,ib,_,atomic,forward,back,_⟩ := issue
  have same : (H.X.ctaOf a).1 = (H.X.ctaOf b).1 := by
    by_cases sp : H.X.space l = .global
    · rcases lt_trichotomy (H.X.ctaOf a).1 (H.X.ctaOf b).1 with lt|eq|lt
      · exact (forward ((History.started D ok nb ib sp).after D na lt)).elim
      · exact eq
      exact (back ((History.started D ok na ia sp).after D nb lt)).elim
    exact Option.some.inj ((History.private_tag na ia sp).symm.trans (History.private_tag nb ib sp))
  by_cases hp : (H.X.ctaOf a).1 = 0
  · exact atomic (Pre.no_race D ok hp (same.symm.trans hp) na nb ia ib wa mb)
  by_cases hm : (H.X.ctaOf a).1 = 1
  · by_cases sp : H.X.space l = .global
    · exact atomic (Main.no_race D ok hm (same.symm.trans hm) na nb ia ib wa sp)
    have tagA := History.private_tag na ia sp
    rw [hm] at tagA
    obtain ⟨o,z⟩ := l
    change o = some 1 at tagA
    subst o
    exact safe z race
  obtain ⟨g,hg⟩ := H.post_job D na hp hm
  exact (Post.no_race D g ok hg (same.symm.trans hg) na nb ia ib wa mb).elim atomic forward

end Lachesis.Backward
#print axioms Lachesis.Backward.History.no_race
