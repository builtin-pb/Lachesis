import Kernels.SpeculativeTree.PhaseCode
import Kernels.SpeculativeTree.ChunkPublish

/-! # Shared addresses use only lane numbers and fixed offsets -/

namespace Lachesis.SpeculativeTree.Phase
open Front Flow
variable {s z : State} {r : Record} {e : Env Reg Location} {u d p : Nat}

private def known (u p : Nat) := (live p).map (fun d => (d,image u d))

private theorem compute (text : OfText e finalText.line 681 0) (step : Next e s r z)
    (h : Registers u s) (hp : s.pc = p) {o : AluOp} {src : List (Src Reg)} {ns : List Nat}
    (bound : Nat.blt p 681)
    (line : finalText.line p = (none,.alu o d src))
    (hv : vals 0 (known u p) src = some ns) (len : src.length = o.arity)
    (fixed : o.unspec ns = none)
    (eq : o.apply ns = image u d) : z.regs d = some (image u d) := by
  have kn : Knows s (known u p) := by
    intro x v hx
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hx
    have hm : (x,v) ∈ known u p := by rw [eq]; simp
    obtain ⟨_,hd,e⟩ := List.mem_map.mp hm
    cases e
    exact h _ (hp.symm ▸ hd)
  have a : At (fun _ => True) s p s.meets (known u p) := ⟨hp,rfl,kn,trivial⟩
  have can := alu_can (x:=d) text a hv len ((gives_apply fixed).2 eq.symm)
  have code := a.fetch text bound line
  have val : Valid e s r z := by
    rcases step with v|f
    · exact v
    obtain ⟨b,y,v⟩ := can.valid code rfl
    exact (f.noStep.2 b y v).elim
  obtain ⟨_,w,hw,after⟩ := alu_did text a hv len (took code rfl val)
  rw [← eq,← (gives_apply fixed).1 hw]
  exact after.kn (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem computed_value (text : OfText e finalText.line 681 0) (step : Next e s r z)
    (h : Registers u s) (hu : u < 1024)
    (he : computed s.pc = d) (hn : d ≠ 0) : z.regs d = some (image u d) := by
  subst d
  generalize hp : s.pc = p at hn ⊢
  unfold computed at hn
  split at hn
  · exact compute (d:=260) text step h hp (ns:=[7184]) rfl rfl rfl rfl rfl rfl
  · exact compute (d:=307) text step h hp (ns:=[u,3]) rfl rfl rfl rfl rfl
      (by rw [a_shr_div (P:=8) rfl, Nat.mod_eq_of_lt (show u < 2^32 by omega)]; rfl)
  · exact compute (d:=308) text step h hp (ns:=[u/8,124]) rfl rfl rfl rfl rfl (Chunk.laneSlot hu)
  · exact compute (d:=309) text step h hp (ns:=[7184,4*(u/32)]) rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt (by omega))
  · exact compute (d:=453) text step h hp (ns:=[u,2]) rfl rfl rfl rfl rfl
      (by rw [a_shl (P:=4) rfl,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]; rfl)
  · exact compute (d:=454) text step h hp (ns:=[7184]) rfl rfl rfl rfl rfl rfl
  · exact compute (d:=455) text step h hp (ns:=[7184,4*u]) rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt (by omega))
  · exact compute (d:=522) text step h hp (ns:=[7184]) rfl rfl rfl rfl rfl rfl
  · exact compute (d:=523) text step h hp (ns:=[7184,u]) rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt (by omega))
  · contradiction

end Lachesis.SpeculativeTree.Phase
