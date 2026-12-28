import Kernels.FA4SplitContext.CorrQueryCheck
import Kernels.FA4SplitContext.SoftSitesLow
import Kernels.FA4SplitContext.SoftSignals

/-! # Static origin of every potential Q credit and load -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Tile Output
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {pc addr : Nat} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 3000000 in
theorem step (regs : Addresses s) (good : Low.classified s.pc op)
    (safe_ : examine s.pc op)
    (next : Instr.step (S.prog.env t) s u v op = some (r,z)) :
    loader s.pc ∨ Silent r := by
  rcases Bool.or_eq_true_iff.mp safe_ with yes|yes
  · exact .inl yes
  right
  unfold Low.classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .only (independent_step safe H ht plain next)
  split at good
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨fp,hf,n,hn,b,hb,rfl,_⟩ := next
    refine ⟨?_,by simp⟩
    intro st hs b he rd
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp he
    cases rd
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := next
    refine ⟨?_,by simp⟩
    intro st hs b he _ wr
    rcases List.mem_cons.mp hs with rfl|hs
    · cases List.mem_singleton.mp he; cases wr
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp he; cases wr
  · obtain ⟨_,val,sep⟩ := separated_at H ht regs (test:=middle) yes
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := next
    refine ⟨?_,by simp⟩
    intro st hs b he _ _ x o low
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp he
    exact away H ht (.inl rfl) hf sep x o (.inl low)
  · obtain ⟨_,val,sep⟩ := separated_at H ht regs (test:=middle) yes
    simp only [Instr.step,val,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,us,hu,rfl,_⟩ := next
    refine ⟨?_,?_⟩
    · intro st hs b he
      obtain rfl := List.mem_singleton.mp hs
      simp at he
    intro bs hbs b hb _
    obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
    obtain rfl := List.mem_singleton.mp hd
    simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨fp,hf,rfl⟩ := read
    obtain rfl := List.mem_singleton.mp hb
    exact away H ht (.inr rfl) hf sep
  · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨_,_,fps,hf,rfl,_⟩ := next
    refine ⟨?_,by simp⟩
    intro st hs b hb _ wr
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb; cases wr
  · obtain ⟨_,val,_⟩ := Low.above_valid H ht regs good
    simp only [Instr.step,val,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨fps,hf,_,_,rfl,_⟩ := next
    refine ⟨?_,by simp⟩
    intro st hs b hb rd
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb; cases rd
  · obtain ⟨_,val,sep⟩ := separated_at H ht regs (test:=middle) yes
    refine .only (restrict_alloc H ht val ?_ next)
    intro a h g
    simp only [middle,safe,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at sep ⊢
    omega
  · have sides : (S.prog.env t).sides = some [.own] := by
      unfold Env.sides
      rw [(plain H ht).1]
    simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at next
    obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := next
    refine ⟨?_,?_⟩
    · intro st hs b he
      obtain rfl := List.mem_singleton.mp hs
      simp at he
    intro bs hb e he wr cta j _ hit
    obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨_,hr,d,which,_,hd,rfl⟩ := eq
    rcases List.mem_append.mp he with he|he
    · obtain ⟨⟨⟨l,o⟩,_⟩,hz,rfl⟩ := List.mem_map.mp he
      cases wr
    split at he
    · contradiction
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? which)
    unfold Env.mmaCells at hd
    obtain ⟨_,_,q⟩ := mapM_mem hd _ hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at q
    obtain ⟨_,loc,same⟩ := q
    exact (tensor_outside (keep:=fun _ => false) loc cta j rfl) (by rw [same]; rfl)
  · contradiction
  contradiction

theorem route : Criterion H t (fun pc r => loader pc ∨ Silent r) := by
  refine ⟨fun _ => .inr (by constructor <;> simp),fun h => h.imp_right Silent.failed,?_⟩
  intro s z r u v op small regs cohort hline h
  have good := List.all_eq_true.mp Low.all_sites _ (List.mem_range.mpr small)
  have safe := List.all_eq_true.mp tested _ (List.mem_range.mpr small)
  rw [← hline] at good safe
  exact step H ht regs good safe h

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.route
