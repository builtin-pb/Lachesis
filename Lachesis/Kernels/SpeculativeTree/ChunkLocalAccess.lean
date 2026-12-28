import Kernels.SpeculativeTree.Arrival

/-! # A non-heap byte belongs to its issuing launch

The projection of several launches onto one memory renames heap
bytes only. Even an instruction beyond the first failed step sees
the local address space of its own launch. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls) {t : S.Thread}
    {i k j : Nat} {e : H.E} {a : Access Location Empty .thread}

include H in
private theorem valid_local {r s z} (v : Valid (S.prog.env t) s r z)
    (ha : Ev.acc a ∈ r.own.flatten) {l : Loc} {o} (hl : (o,l) ∈ a.fp) : o = some t.1.val := by
  have plain : S.launches[t.1].multi = [] := (H.stream.at_index t.1.isLt).2.2.1
  have eq : S.prog.env t =
      (Launches.late S.launches[t.1] ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)).map
        (fun l => (some t.1.val, l)) (S.prog.env t).pair := by
    conv => lhs; rw [Launches.env_own, Launches.own_plain plain]
  have ren : Pair.Renames (fun l => (some t.1.val, l))
      (Launches.late S.launches[t.1] ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)).pair
      (S.prog.env t).pair := by
    unfold Launches.late
    split <;> exact Launches.pair_own t
  rw [eq] at v
  obtain ⟨q,_,rfl⟩ := (Rename.valid ren).mp v
  obtain ⟨b,_,rfl⟩ := Launches.mem_acc ha
  obtain ⟨l',_,h⟩ := List.mem_map.mp hl
  exact (Prod.mk.inj h).1.symm

theorem at_launch (own : ownAt H.runs t i k j = some (.acc a))
    {l : Loc} {o} (hl : (o,l) ∈ a.fp) : o = some t.1.val := by
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨s,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  have mem := List.mem_flatten.mpr ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact H.valid_local v mem hl
  cases f with
  | error => simp [StepOut.fail] at mem
  | unset _ _ _ v _ =>
    simp [StepOut.fail] at mem
    exact H.valid_local v (List.mem_flatten.mpr mem) hl

theorem local_access {κ x b : Nat} {name : String} (ni : ¬H.X.IsInit e)
    (mem : H.X.IsMemOp e) (hit : H.X.In e (some κ,.byte name (some (x,none)) b)) :
    ∃ t : S.Thread, ∃ i k a, t.1.val=κ ∧ H.X.ev e=.own t (t,i) k (.acc a) ∧
      (some κ,.byte name (some (x,none)) b) ∈ a.fp := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | unit f a =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,q,r,x,_,hr,hx,-⟩ := Prog.unit_name hn he
    rw [H.noUnits u n r hr] at hx
    simp at hx
  | own t q k x' =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    cases x' <;> try (simp [IsMemOp,Reads,Writes,acc?,he] at mem; done)
    case acc a =>
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
          (some κ,.byte name (some (x,none)) b) := inferInstance
      have raw : (some κ,.byte name (some (x,none)) b) ∈ a.fp :=
        lone.mem.mp (by rwa [In,fp_own he] at hit)
      exact ⟨t,i,k,a,Option.some.inj (H.at_launch hx raw).symm,rfl,raw⟩

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.local_access
