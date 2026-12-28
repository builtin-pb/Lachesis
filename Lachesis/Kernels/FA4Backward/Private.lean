import Kernels.FA4Backward.Replies

/-! # Ownership of every non-heap location

This holds before a prefix is known to follow its script. A failed
instruction can change register contents but the environment's location
map still assigns its accesses to the issuing launch. -/

namespace Lachesis.Backward
open Front Setup Exec

variable {S : Launches} {H : History S} {t : S.Thread} {r : Record}
  {s z : TState Reg} {l : Loc} {o : Option Nat}

private theorem from_launch (hv : Valid (S.prog.env t) s r z) :
    ∃ q : StepOut Loc, r = q.map (fun l => (some t.1.val,l)) := by
  let e := (Launches.own (job t)).env t.2
  have ren : Pair.Renames (fun l => (some t.1.val,l))
      (Launches.late (job t) e).pair (S.prog.env t).pair := by
    unfold Launches.late
    split <;> exact Launches.pair_own t
  rw [Launches.env_own t] at hv
  obtain ⟨q,_,eq⟩ := (Rename.valid ren).mp hv
  exact ⟨q,eq⟩

private theorem tagged (hn : Next (S.prog.env t) s r z) :
    ∃ q : StepOut Loc, r = q.map (fun l => (some t.1.val,l)) := by
  rcases hn with h|h
  · exact from_launch h
  cases h with
  | error => exact ⟨(⟨[],[]⟩ : StepOut Loc).fail,rfl⟩
  | unset _ _ _ yes =>
    obtain ⟨q,rfl⟩ := from_launch yes
    exact ⟨q.fail,by rw [StepOut.map_fail]⟩

theorem History.tagged (H : History S) (hr : r ∈ H.runs t) :
    ∃ q : StepOut Loc, r = q.map (fun l => (some t.1.val,l)) := by
  obtain ⟨z,h⟩ := H.issued.1 t
  exact Prog.all_records h (fun _ _ _ h => Backward.tagged h) r hr

theorem History.own_launch (H : History S) (hr : r ∈ H.runs t)
    {st y} (hs : st ∈ r.own) (he : y ∈ st) (hl : (o,l) ∈ y.fp) : o = some t.1.val := by
  obtain ⟨q,rfl⟩ := H.tagged hr
  obtain ⟨es,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  have eq : (Ev.map (fun l => (some t.1.val,l)) x).fp = x.fp.map (fun l => (some t.1.val,l)) := by
    cases x <;> rfl
  rw [eq] at hl
  obtain ⟨_,_,e⟩ := List.mem_map.mp hl
  exact (Prod.mk.inj e).1.symm

theorem History.unit_launch (H : History S) (hr : r ∈ H.runs t)
    {us y} (hs : us ∈ r.unit) (he : y ∈ us) (hl : (o,l) ∈ y.fp) : o = some t.1.val := by
  obtain ⟨q,rfl⟩ := H.tagged hr
  obtain ⟨es,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,_,e⟩ := List.mem_map.mp hl
  exact (Prod.mk.inj e).1.symm

/-- Any location untouched by async units is accessed only by the issuing launch. -/
theorem History.local_event (H : History S) {κ : Nat} {e : H.E}
    [one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some κ,l)]
    (plain : ∀ t : S.Thread, t.1.val = κ → ∀ {i r}, (H.runs t)[i]? = some r → H.Present t i →
      ∀ us ∈ r.unit, ∀ a ∈ us, (some κ,l) ∉ a.fp)
    (hi : H.X.In e (some κ,l)) (hn : ¬H.X.IsInit e) :
    ∃ t : S.Thread, t.1.val = κ ∧ ∃ (i k j : Nat) (y : Ev Place),
      H.X.ev e = .own t (t,i) k y ∧ ownAt H.runs t i k j = some y ∧
      (some κ,l) ∈ y.fp := by
  cases he : H.X.ev e with
  | init => exact (hn ⟨_,_,he⟩).elim
  | own t rr k y =>
    rw [In,fp_own he] at hi
    have atLoc : (some κ,l) ∈ y.fp := one.mem.mp hi
    obtain ⟨i,j,rfl,hj⟩ := H.own he
    obtain ⟨r,hr,st,hs,hy⟩ :
        ∃ r, (H.runs t)[i]? = some r ∧ ∃ st, r.own[k]? = some st ∧ st[j]? = some y := by
      simpa only [ownAt,Option.bind_eq_some_iff] using hj
    have who := H.own_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hs)
      (List.mem_of_getElem? hy) atLoc
    exact ⟨t,(Option.some.inj who).symm,i,k,j,y,rfl,hj,atLoc⟩
  | unit i b =>
    obtain ⟨_,_,_,valid,_⟩ := H.graph
    obtain ⟨t, n, u, j, rec, b0, -, hrec, hb0, ha, hb⟩ := Prog.unit_name valid he
    simp only [Lachesis.Access.mk.injEq] at hb
    obtain ⟨us,hus,hj⟩ := Option.bind_eq_some_iff.mp hb0
    rw [In,fp_unit he,hb.1] at hi
    have who := H.unit_launch (List.mem_of_getElem? hrec) (List.mem_of_getElem? hus)
      (List.mem_of_getElem? hj) (one.mem.mp hi)
    have pe : H.Present t n := by
      have atIssue := valid i
      rw [ha,Prog.evAt] at atIssue
      obtain ⟨_,_,ho⟩ := Option.map_eq_some_iff.mp atIssue
      cases hx : H.X.ev i <;> rw [hx] at ho <;> cases ho
      exact ⟨_,_,_,hx⟩
    exact (plain t (Option.some.inj who).symm hrec pe us (List.mem_of_getElem? hus)
      b0 (List.mem_of_getElem? hj) (one.mem.mp hi)).elim

/-- For grids without async units it is enough to classify own events. -/
theorem History.private_event (H : History S) {κ : Nat} {e : H.E}
    [one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some κ,l)]
    (plain : ∀ t : S.Thread, t.1.val = κ → ∀ {i r}, (H.runs t)[i]? = some r → H.Present t i → r.unit = [])
    (hi : H.X.In e (some κ,l)) (hn : ¬H.X.IsInit e) :
    ∃ t : S.Thread, t.1.val = κ ∧ ∃ (i k j : Nat) (y : Ev Place),
      H.X.ev e = .own t (t,i) k y ∧ ownAt H.runs t i k j = some y ∧
      (some κ,l) ∈ y.fp := by
  refine H.local_event (fun t ht i r hr pe us hus => ?_) hi hn
  rw [plain t ht hr pe] at hus
  simp at hus

end Lachesis.Backward
#print axioms Lachesis.Backward.History.local_event
#print axioms Lachesis.Backward.History.private_event
