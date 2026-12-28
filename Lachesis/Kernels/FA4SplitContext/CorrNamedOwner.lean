import Kernels.FA4SplitContext.CorrNamedZone

/-! # Barrier slots three through ten exclude all other warp roles -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Prepare Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {e : H.E} {x : Nat} {id : BarId}

private theorem no_unit (F : Frame H) (lo : 3 ≤ id.val) {w y}
    (he : H.X.ev e = .unit w y) (hl : H.X.In e (some 1,.bar x id)) : False := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
    (some 1,.bar x id) := inferInstance
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j,r,y,_,hr,hy,hi,hb⟩ := Prog.unit_name hn he
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit he,hb.1] at hl
  have raw := lone.mem.mp hl
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  have mem := List.mem_of_getElem? hj
  have at_ := List.mem_of_getElem? hs
  have ht : u.1.val = 1 := by
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact Option.some.inj (Prod.mk.inj eq).1
  obtain ⟨w,n,_,z,_,_,issue⟩ := H.issuer he
  obtain ⟨n',m,eq,em,_⟩ := Prog.own_name hn issue
  have idx := (Prod.mk.inj eq).2
  subst n'
  cases em.symm.trans hi
  rcases restriction F ht lo issue hr with clear | ⟨_,h⟩
  · exact clear.2 st at_ _ mem _ _ raw
  rw [h.1] at hs
  simp at hs

theorem namedOwner (F : Frame H) (lo : 3 ≤ id.val) (_hi : id.val ≤ 10)
    (ni : ¬H.X.IsInit e) (hl : H.X.In e (some 1,.bar x id)) :
    ∃ t : S.Thread, ∃ i k y, t.1.val = 1 ∧ t.2.1.val = x ∧ t.2.2.val < 384 ∧
      H.X.ev e = .own t (t,i) k y := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | unit => exact (no_unit F lo he hl).elim
  | own t q k y =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    obtain ⟨r,hr,hk⟩ := Option.bind_eq_some_iff.mp hx
    rw [In,fp_own he] at hl
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
        (some 1,.bar x id) := inferInstance
    have raw := lone.mem.mp hl
    have ht : t.1.val = 1 := (Option.some.inj (H.raw_owner hx raw)).symm
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hk
    have here := List.mem_of_getElem? hs
    have word := List.mem_of_getElem? hj
    rcases restriction F ht lo he hr with clear|⟨bound,home⟩
    · exact (clear.1 st here y word _ _ raw).elim
    exact ⟨t,i,k,y,ht,(home.2 _ here _ word _ raw).1,bound,rfl⟩

theorem namedRecord {t : S.Thread} {i k j : Nat} {y : Ev Location} {r : Dispatch.Record}
    (F : Frame H) (ht : t.1.val = 1) (lo : 3 ≤ id.val)
    (ev : H.X.ev e = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r)
    (hk : (r.own[k]?).bind (·[j]?) = some y) (fp : (some 1,.bar x id) ∈ y.fp) :
    ∃ v, r.own[2]?=some [.acc ⟨[(some 1,.bar x id)],Soft.Link.bar v⟩] := by
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
  have here := List.mem_of_getElem? hs
  have word := List.mem_of_getElem? hy
  rcases restriction F ht lo ev hr with clear|⟨_,home⟩
  · exact (clear.1 st here y word _ _ fp).elim
  exact (home.2 _ here _ word _ fp).2

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.namedOwner
