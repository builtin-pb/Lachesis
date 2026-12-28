import Kernels.FA4SplitContext.CombineRegisters

/-! # Verifying the register updates in the shared address invariant -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow

variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L}
  {pc d t u : Nat} {o : AluOp} {as : List (Src Nat)} {ns : List Nat}
  (T : Text e) (step : Next e s r z) (ht : t < 256)

include T step
private theorem put (eq : s.pc = pc) (h : Holds t u pc s)
    (range : Nat.blt pc 567)
    (code : combine.line pc = (none,.alu o d as))
    (src : vals 0 ((live pc).map fun x => (x,value t u x)) as = some ns)
    (len : as.length = o.arity) (sure : o.unspec ns = none)
    (eval : o.apply ns = value t (index pc u) d) :
    z.regs d = some (value t (index pc u) d) := by
  let b := (live pc).map fun x => (x,value t u x)
  have at_ : At (fun _ => True) s pc s.meets b := by
    refine ⟨eq,rfl,?_,trivial⟩
    intro x w hx
    have mem : (x,w) ∈ b := by
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hx
      rw [eq]; simp
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact h _ hy
  have line := at_.fetch T.code range code
  have valid := Control.real step ((alu_can T.code at_ src len ((gives_apply sure).2 eval.symm)).valid line rfl)
  obtain ⟨_,w,gives,hy⟩ := alu_did T.code at_ src len (took line rfl valid)
  rw [(gives_apply sure).1 gives,eval] at hy
  exact hy.kn (by simp)

include ht
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 13000 in
theorem updates (eq : s.pc = pc) (hu : u < 4) (h : Holds t u pc s) (mem : (pc,d) ∈ edits) :
    z.regs d = some (value t (index pc u) d) := by
  obtain ⟨warp,lane,_,interleave⟩ := lane_fields t ht
  rw [warp] at interleave
  have tr := (Combine.transpose (t%32) (by omega) (t/32) (by omega)).2.2.2
  have bound := slot_lt (t:=producer t) (by unfold producer; omega)
  simp only [edits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact put (ns:=[t]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[t,5]) T step eq h rfl rfl rfl rfl rfl warp
  · exact put (ns:=[t,31]) T step eq h rfl rfl rfl rfl rfl lane
  · exact put (ns:=[t,4]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[value t u 180,496]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[t/32,9]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[value t u 182,value t u 181]) T step eq h rfl rfl rfl rfl rfl interleave
  · exact put (ns:=[1024,16*t]) T step eq h rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega)))
  · exact put (ns:=[1024+16*t,1152]) T step eq h rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega)))
  · exact put (ns:=[t%32,3]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[value t u 223,t/32]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[value t u 223,5]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[value t u 225,value t u 224]) T step eq h rfl rfl rfl rfl rfl tr
  · exact put (ns:=[slot (producer t),2]) T step eq h rfl rfl rfl rfl rfl (by rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]; rfl)
  · exact put (ns:=[1024,4*slot (producer t)]) T step eq h rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega)))
  · exact put (ns:=[t/32,2]) T step eq h rfl rfl rfl rfl rfl (by rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]; rfl)
  · exact put (ns:=[1024,4*(t/32)]) T step eq h rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega)))
  · exact put (ns:=[3]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[u,12]) T step eq h rfl rfl rfl rfl rfl (by rw [a_shl (P:=4096) (by decide),Nat.mod_eq_of_lt (by omega)]; rfl)
  · exact put (ns:=[1024+16*t,u*4096]) T step eq h rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega)))
  · exact put (ns:=[u,1]) T step eq h rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega)))
  · exact put (ns:=[u,3]) T step eq h rfl rfl rfl rfl rfl rfl
  · exact put (ns:=[0,u+1,value t u 487]) T step eq h rfl rfl rfl rfl rfl (by interval_cases u <;> rfl)

theorem propagate (h : StateOk t s) :
    StateOk t z ∧ (244 ≤ s.pc → 244 ≤ z.pc) ∧ (324 ≤ s.pc → 324 ≤ z.pc) :=
  preserve T (fun eq hu hs => updates T step ht eq hu hs) h step

omit step in
theorem through {rs : List (StepOut L)} (h : StateOk t s) (tail : Issues e s rs z) :
    StateOk t z ∧ (244 ≤ s.pc → 244 ≤ z.pc) ∧ (324 ≤ s.pc → 324 ≤ z.pc) := by
  induction rs generalizing s with
  | nil => cases tail; exact ⟨h,id,id⟩
  | cons _ _ ih =>
    obtain ⟨q,v,next⟩ := tail
    obtain ⟨yes,a,b⟩ := propagate T v ht h
    obtain ⟨last,c,d⟩ := ih yes next
    exact ⟨last,c ∘ a,d ∘ b⟩

end Lachesis.FA4SplitContext.Combine.Shared

#print axioms Lachesis.FA4SplitContext.Combine.Shared.through
