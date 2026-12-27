import Kernels.AllReduce.Meet.Word

/-! # Each meeting counter starts empty and admits only counter operations -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)
    (κ : Fin S.launches.length) (c w m : Nat)

include aligned K N

theorem counted : H.X.Counted (some κ.val,.meet c w full m) where
  init z hi hl := by
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word κ (l:=.meet c w full m) nofun
  acc e hl hi := by
    by_cases mem : H.X.IsMemOp e
    · obtain ⟨t,i,x,y,_,_,_,ev⟩ := meet_mem P aligned K N hl hi mem
      rcases ev with ev|ev
      · exact .inl ⟨_,_,_,_,_,ev⟩
      · exact .inr (.inr ⟨_,_,_,_,_,_,ev⟩)
    cases he : H.X.ev e with
    | init => exact (hi ⟨_,_,he⟩).elim
    | unit _ a =>
      obtain ⟨_,op⟩ := a
      cases op <;> simp [IsMemOp,Exec.Reads,Writes,acc?,he,Op.reads,Op.writes] at mem
    | own t q k x =>
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
          (some κ.val,.meet c w full m) := inferInstance
      have h : (some κ.val,Loc.meet c w full m) ∈ x.fp := lone.mem.mp (by rwa [In,fp_own he] at hl)
      cases x <;> try contradiction
      case acc a =>
        obtain ⟨_,op⟩ := a
        cases op <;> simp [IsMemOp,Exec.Reads,Writes,acc?,he,Op.mapR,Op.reads,Op.writes] at mem
      case meet l x ins =>
        cases List.mem_singleton.mp h
        exact .inr (.inl ⟨_,_,_,_,_,rfl⟩)

theorem meet_safe :
    ¬H.X.RaceAt (some κ.val,.meet c w full m) ∧ H.X.FedAt (some κ.val,.meet c w full m) := by
  have h := counted P aligned K N κ c w m
  constructor
  · rintro ⟨a,b,ha,hb,ia,ib,la,lb,_,ne,_⟩
    exact ne (h.atomic (.inr ha) hb ia ib la lb)
  · intro a b hr ia no la
    exact (Bool.false_ne_true (no.symm.trans (h.reads (.inl hr) ia la).2)).elim

end Lachesis.AllReduce.History
