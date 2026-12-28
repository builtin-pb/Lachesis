import Kernels.SpeculativeTree.PhaseAddress

/-! # Matching each write instruction with its byte interval -/

namespace Lachesis.SpeculativeTree.Phase
open Front Flow FinalShared
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3=2)
  {s z : State} {r : Record} {κ b o pc p d : Nat} {name : String} {l : Location}

include H ht

private theorem symbol (a : Nat) :
    s.val (S.prog.env t) (.shared a) = some a := by
  rw [TState.val,(H.final_text ht).window,Nat.zero_add]

private theorem indirect {k : Int} (regs : Registers t.2.2.val s)
    (hd : d ∈ live s.pc)
    (eq : (image t.2.2.val d : Int) + k = ↑(7184+p)) (hp : p < 8192) :
    s.val (S.prog.env t) (.disp d 32 k) = some (7184+p) := by
  rw [TState.val,regs _ hd]
  exact congrArg some (ofInt_add eq (by omega))

private theorem fixed {q : Nat} (hq : q < 3)
    (hc : (finalText.line s.pc).1 = none)
    (hi : footprint (finalText.line s.pc).2 = some (.shared (1024+4*q),4))
    (hl : s.pc < 681)
    (val : Valid (S.prog.env t) s r z)
    (hw : Written r (some κ,.byte name (some (b,none)) o))
    (he : pc = 145) : Range t pc κ b name o := by
  subst pc
  have line := (H.final_text (t:=t) ht).code (Nat.blt_eq.mpr hl)
  obtain ⟨j,hj,h⟩ := position (i:=(finalText.line s.pc).2)
    (by rw [line,←hc]) hi (symbol H ht _) val hw
  exact scalar H ht hq hj h

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem target (reg : Registers t.2.2.val s)
    (gate : pc ∈ zone s.pc) (site : s.pc ∈ stores)
    (val : Valid (S.prog.env t) s r z)
    (hw : Written r (some κ,.byte name (some (b,none)) o)) : Range t pc κ b name o := by
  have hu := ((H.thread_lt t).2.2 ht).2
  have at_ {q : Nat} (h : s.pc = q) (v : List Nat) (hv : zone q = v) : pc ∈ v :=
    by rw [h,hv] at gate; exact gate
  simp only [stores,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · have hpc := List.mem_singleton.mp (at_ hp [145] rfl)
    refine dyn_word H ht (p:=2048) (w:=8) (a:=.shared 9232) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (symbol H ht _)
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · exact fixed H ht (q:=0) (by decide) (by rw [hp]; rfl) (by rw [hp]; rfl)
      (by omega) val hw (List.mem_singleton.mp (at_ hp [145] rfl))
  · exact fixed H ht (q:=1) (by decide) (by rw [hp]; rfl) (by rw [hp]; rfl)
      (by omega) val hw (List.mem_singleton.mp (at_ hp [145] rfl))
  · exact fixed H ht (q:=2) (by decide) (by rw [hp]; rfl) (by rw [hp]; rfl)
      (by omega) val hw (List.mem_singleton.mp (at_ hp [145] rfl))
  · have hpc := List.mem_singleton.mp (at_ hp [291] rfl)
    refine dyn_word H ht (p:=32+4*(t.2.2.val/32)) (w:=4) (a:=.disp 309 32 32) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (indirect H ht reg (by rw [hp]; decide) (by simp only [image]; omega) (by omega))
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [389] rfl)
    refine dyn_word H ht (p:=2060) (w:=4) (a:=.shared 9244) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (symbol H ht _)
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [434] rfl)
    refine dyn_word H ht (p:=4*(t.2.2.val/32)) (w:=4) (a:=.disp 309 32 0) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (indirect H ht reg (by rw [hp]; decide) (by simp only [image]; omega) (by omega))
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [495] rfl)
    refine dyn_word H ht (p:=4*t.2.2.val) (w:=4) (a:=.disp 455 32 0) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (indirect H ht reg (by rw [hp]; decide) (by simp only [image]; omega) (by omega))
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [549] rfl)
    refine dyn_word H ht (p:=1024+t.2.2.val) (w:=1) (a:=.disp 523 32 1024) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (indirect H ht reg (by rw [hp]; decide) (by simp only [image]; omega) (by omega))
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [581] rfl)
    refine dyn_word H ht (p:=2048) (w:=4) (a:=.shared 9232) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (symbol H ht _)
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [581] rfl)
    refine dyn_word H ht (p:=2048) (w:=4) (a:=.shared 9232) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (symbol H ht _)
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [581] rfl)
    refine dyn_word H ht (p:=2048) (w:=4) (a:=.shared 9232) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (symbol H ht _)
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [581] rfl)
    refine dyn_word H ht (p:=2048) (w:=4) (a:=.shared 9232) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (symbol H ht _)
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega
  · have hpc : pc = 434 ∨ pc = 594 := by simpa using at_ hp [434,594] rfl
    refine dyn_word H ht (p:=32+4*(t.2.2.val/32)) (w:=4) (a:=.disp 309 32 32) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (indirect H ht reg (by rw [hp]; decide) (by simp only [image]; omega) (by omega))
      (by omega) val hw ?_
    intro j hj
    rcases hpc with rfl|rfl <;> simp [History.Possible] <;> omega
  · have hpc := List.mem_singleton.mp (at_ hp [615] rfl)
    refine dyn_word H ht (p:=2052) (w:=4) (a:=.shared 9236) (by omega)
      (by rw [hp]; rfl) (by rw [hp]; rfl)
      (symbol H ht _)
      (by omega) val hw ?_
    intro j hj
    subst pc <;> simp [History.Possible] <;> omega

end Lachesis.SpeculativeTree.Phase
