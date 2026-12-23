import Tests.StrongWords

/-!
# What a failed line leaves in the registers it writes (D-UB)

Past a line with no step, each register it writes holds some number, unless only a register never written stopped the
line (`Prog.Past`, `Prog.Wanting`). Two programs, one for each half:

* `no_failure`: a load that fails feeds a comparison with itself, true for every number, that guards a trap. So the
  store after the trap is never made, and nothing supplies the failure. Were the register left with no number, as it had
  none before the load, the comparison and the trap's guard would fail in turn and the store would count.
* `copies_undefined`: two copies of a sum with a register never written may differ, as ptxas compiles them (the
  litmus file). Were the sum always a number, they could not, and the program would be safe.
-/

namespace Lachesis.FailedLoad
open Runner Replay

set_option maxHeartbeats 1900000

private def copies := (testOf (include_str "../../litmus/memory/lb-relaxed-gpu-load-feeds-add-of-unset-register-copied-twice-then-publish-if-copies-differ.litmus")).toOption.get (by native_decide)
private def copiesRun := (copies.sample "undefined").get (by native_decide)

theorem copies_undefined : (copiesRun.2.prog copies.R.d).Undefined := copies.certified copiesRun (by native_decide)

private def file := (testOf (include_str "../../litmus/memory/lb-relaxed-gpu-load-feeds-misaligned-load-into-fresh-register-self-compare-trap.litmus")).toOption.get (by native_decide)
private def sample := file.root
def program := sample.prog file.R.d

private abbrev T := RTh sample
private abbrev L := RLoc sample
private abbrev S := TState Front.Reg
private abbrev Rec := StepOut L
private def t0 : T := ⟨0,by native_decide⟩
private def t1 : T := ⟨1,by native_decide⟩
private def e := program.env t0
private def base (name : String) := ((file.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def loc (name : String) := sample.loc ((locsOf file.R.d 400 (domOf file)).idxOf (.byte name none 0))
private def X := loc "x"
private def Y := [loc "y"]
private def skip : Rec := ⟨[],[]⟩

private theorem two : ∀ t : T, t = t0 ∨ t = t1 := by native_decide

variable {qs : List Rec} {z : S}

private def load : Instr Front.Reg := .ld .weak (.sp .global) 4 [2] (.imm (base "s" + 1))
private abbrev same : Instr Front.Reg := .alu (.setp .eq 32 false) 3 [.reg 2,.reg 2]

/-- Past the failed load the thread issues nothing: the comparison holds and the trap is executed. -/
private theorem issue (hp : z.pc = 4) (hz : Prog.NoStep e z) (h : Prog.Later e z qs) : ∀ r ∈ qs, r = skip := by
  have hc : e.code[z.pc]? = some (none,load) := by rw [hp]; native_decide
  have none_steps (a : S) (ha : a.pc = z.pc) (r : Rec) (b : S) : ¬Valid e a r b := by
    intro hv
    obtain ⟨_,h⟩ := valid_line (by rw [ha]; exact hc) hv
    have bad : e.elems (.sp .global) 4 1 (base "s" + 1) = none := by native_decide
    simp [load,Instr.step,loadStep,TState.val,bad] at h
  rcases qs with _|⟨r,qs⟩
  · simp
  obtain ⟨out,u,hv,ht⟩ := h
  obtain ⟨_,rfl,eq,pc,_,_,site,-,left⟩ := hv.resolve_left (hz.2 _ _)
  cases hc.symm.trans site
  have hu : u.pc = 5 := (pc.resolve_right fun ⟨a,r,b,ha,hb,_⟩ => none_steps a ha r b hb).trans (by simp [TState.adv,hp])
  have clean : u.fault = false := congrArg TState.fault eq
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp <|
    ((show if _ then _ else _ from left 2) |> fun h => by simpa [load,Instr.dsts] using h : (u.regs 2).isSome ∨ Prog.Wanting e z).resolve_right
      fun ⟨regs,r,b,_,hb⟩ => none_steps { z with regs } rfl r b hb
  have hs : e.code[u.pc]? = some (none,same) := by rw [hu]; native_decide
  have eq1 : (AluOp.setp .eq 32 false).apply ([Src.reg 2,.reg 2].map (u.num e)) = 1 := by
    simp [TState.num,TState.val,hn,AluOp.apply,Cmp.on,Cmp.test]
  have step {r : Rec} {w : S} (hv : Valid e u r w) : r = skip ∧ w = (u.set 3 1).adv := by
    obtain ⟨hr,-,hw⟩ := valid_alu hs hv
    exact ⟨hr,eq1 ▸ hw⟩
  have can : Valid e u skip (u.set 3 1).adv := eq1 ▸ valid_of
    (c := (AluOp.setp .eq 32 false).apply ([Src.reg 2,.reg 2].map (u.num e))) hs clean (by
      simp [Instr.step,TState.num,TState.val,hn,AluOp.gives,AluOp.unspec,AluOp.arity,skip])
  rcases qs with _|⟨r',qs⟩
  · simp [skip]
  obtain ⟨w,hw,ht⟩ := ht
  obtain ⟨rfl,rfl⟩ := step (hw.resolve_right fun h => h.1.2 _ _ can)
  have ht' : e.code[(u.set 3 1).adv.pc]? = some (some (3,true),.trap) := by
    simp only [TState.adv,TState.set,hu]; native_decide
  have on : Guard.eval e (u.set 3 1).adv (some (3,true)) = some true := rfl
  have stop : Prog.NoStep e (u.set 3 1).adv := by
    refine ⟨by simp [Exited,ht'],fun r y h => ?_⟩
    unfold Valid at h
    rw [ht'] at h
    rcases post_of_step h with ⟨_,_,bad⟩|⟨off,_⟩
    · contradiction
    · exact absurd (on.symm.trans off) (by decide)
  rw [later_holds stop ⟨out,ht⟩ ht' rfl on]
  simp [skip]

/-- **The failed load cannot supply itself**: past it nothing is stored to y, so the peer copies only an initial zero. -/
theorem no_failure : ¬program.Undefined := by
  refine StrongWords.no_echo (X := X) (Y := Y) two ?_
    (fun _ _ h => StrongWords.forward (src := base "y") (dst := base "x") (k := 1) h (by native_decide)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide))
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  intro xs s h hz
  obtain ⟨hp,_,v,n,rfl,load,big⟩ := (StrongWords.low_bit (src := base "x") (X := X) (pre := [skip,skip])
    (more := [⟨[[.exit]],[]⟩]) (n := 8) (pc := 4) h (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide)).2 hz
  refine ⟨⟨v,n,rfl,load,big,?_⟩,fun _ hl r hr => .inl (issue hp hz hl r hr)⟩
  intro r hr
  simpa [skip] using hr

#print axioms no_failure
#print axioms copies_undefined

end Lachesis.FailedLoad
