import Kernels.AllReduce.Meet.Local

/-! # Finding the record that touched a private word

At a location with just one name a mapped access names that location already in the thread's path. A unit's record is in the path because its issuing event is present. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}

theorem access_at (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) {e : H.E} {l : Location}
    [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l]
    (hl : H.X.In e l) (ne : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) :
    ∃ t i, i < (P t).cut ∧ touches ((P t).recd i) l ∧
      ((∃ k x, H.X.ev e = .own t (t,i) k x ∧ l ∈ x.fp) ∨ ((P t).recd i).unit ≠ []) := by
  cases ev : H.X.ev e with
  | init => exact (ne ⟨_,_,ev⟩).elim
  | own t q k x =>
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    have lt := (P t).seen (aligned t) ev
    have raw : l ∈ x.fp := lone.mem.mp (by rwa [In,fp_own ev] at hl)
    refine ⟨t,i,lt,?_,.inl ⟨_,_,rfl,raw⟩⟩
    have hit : Record.Has ((P t).recd i) k x := (P t).own (aligned t) ev
    obtain ⟨st,hs,h⟩ := hit.mem
    cases x <;> simp [IsMemOp,Exec.Reads,Writes,acc?,ev] at mem
    exact .inl ⟨st,hs,_,h,raw⟩
  | unit y w =>
    obtain ⟨name,_,_,hn,_⟩ := H.graph
    obtain ⟨t,i,u,j,r,a,_,hr,hu,hy,eq⟩ := Prog.unit_name hn ev
    have issue : ∃ x, ownAt H.runs t i 0 u = some x := by
      have hm := hn y
      rw [hy,Prog.evAt] at hm
      exact (Option.map_eq_some_iff.mp hm).imp (fun _ h => h.1)
    obtain ⟨x,hx⟩ := issue
    have lt := (P t).seen (aligned t) (Prog.ev_own hn hy hx)
    obtain rfl := Option.some.inj (((P t).agree _ lt).symm.trans hr)
    obtain ⟨us,hk,hj⟩ := Option.bind_eq_some_iff.mp hu
    have hmem := List.mem_of_getElem? hk
    refine ⟨t,i,lt,.inr ⟨us,hmem,_,List.mem_of_getElem? hj,?_⟩,.inr (by intro h; rw [h] at hmem; contradiction)⟩
    rw [In,fp_unit ev,(Access.mk.inj eq).1] at hl
    exact lone.mem.mp hl

end Lachesis.AllReduce.History
