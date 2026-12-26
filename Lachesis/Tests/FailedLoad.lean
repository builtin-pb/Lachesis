import Tests.StrongWords

/-!
# What a failed line leaves in the registers it writes (D-UB)

Past a line that fails, each register it writes holds some number, unless only a register never written stopped the line
(`Fails`), and such a line does what it does with any number there. Four programs:

* `no_failure`: a load that fails feeds a comparison with itself, true for every number, that guards a trap. So the
  store after the trap is never made, and nothing supplies the failure. Were the register left with no number, as it had
  none before the load, the comparison and the trap's guard would fail in turn and the store would count.
* `copies_undefined`: two copies of a sum with a register never written may differ, as ptxas compiles them (the
  litmus file). Were the sum always a number, they could not, and the program would be safe.
* `unset_store_undefined`: a store of a register never written supplies, by load buffering, the load that leads to it and
  to a trap. Were it to store nothing, the program would be safe, though ptxas emits the store before the load is used.
* `feeds_itself_undefined`: the same with nothing but the store to supply its own guard, which No Thin Air forbids: the
  false alarm that taking any number costs (D-NTA).
-/

namespace Lachesis.FailedLoad
open Runner Replay

set_option maxHeartbeats 1900000

private def copies := (testOf (include_str "../../litmus/memory/lb-relaxed-gpu-load-feeds-add-of-unset-register-copied-twice-then-publish-if-copies-differ.litmus")).toOption.get (by native_decide)
private def copiesRun := (copies.sample "undefined").get (by native_decide)

theorem copies_undefined : (copiesRun.2.prog copies.R.d).Undefined := copies.certified copiesRun (by native_decide)

private def unsetStore := (testOf (include_str "../../litmus/memory/lb-relaxed-gpu-load-skips-mov-then-store-of-unset-register-then-trap.litmus")).toOption.get (by native_decide)
private def unsetStoreRun := (unsetStore.sample "undefined" (full := true)).get (by native_decide)

theorem unset_store_undefined : (unsetStoreRun.2.prog unsetStore.R.d).Undefined := unsetStore.certified unsetStoreRun (by native_decide)

private def feedsItself := (testOf (include_str "../../litmus/memory/lb-relaxed-gpu-load-guards-store-of-unset-register-that-feeds-it.litmus")).toOption.get (by native_decide)
private def feedsItselfRun := (feedsItself.sample "undefined" (full := true)).get (by native_decide)

theorem feeds_itself_undefined : (feedsItselfRun.2.prog feedsItself.R.d).Undefined := feedsItself.certified feedsItselfRun (by native_decide)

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

/-- Past the failed load the thread accesses nothing: the comparison holds and the trap is executed. -/
private theorem issue (hp : z.pc = 4) (hz : Prog.NoStep e z) (h : Prog.Later e z qs) :
    ∀ r ∈ qs, r.unit = [] ∧ ∀ a ∈ r.own.flatten, a.fp = [] := by
  have hc : e.code[z.pc]? = some (none,load) := by rw [hp]; native_decide
  rcases qs with _|⟨r,qs⟩
  · simp
  obtain ⟨out,u,hv,ht⟩ := h
  obtain ⟨rfl,eq,left⟩ := (hv.resolve_left (hz.2 _ _)).of_set hc (by simp [load,Guard.srcs,Instr.srcs,TState.val])
  have hu : u.pc = 5 := by simpa [load,Instr.holds,hp] using congrArg TState.pc eq
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (show (u.regs 2).isSome by simpa [load,Instr.dsts] using left 2)
  have hs : e.code[u.pc]? = some (none,same) := by rw [hu]; native_decide
  have eq1 : (AluOp.setp .eq 32 false).apply ([Src.reg 2,.reg 2].map (u.num e)) = 1 := by
    simp [TState.num,TState.val,hn,AluOp.apply,Cmp.on,Cmp.test]
  have can : Valid e u skip (u.set 3 1).adv := eq1 ▸ valid_of
    (told := .all) (pick := .all ((AluOp.setp .eq 32 false).apply ([Src.reg 2,.reg 2].map (u.num e)))) hs (by
      simp [Instr.step,TState.num,TState.val,hn,AluOp.gives,AluOp.unspec,AluOp.arity,skip])
  refine List.forall_mem_cons.mpr ⟨by simp [Ev.fp],?_⟩
  rcases qs with _|⟨r',qs⟩
  · simp
  obtain ⟨w,hw,ht⟩ := ht
  obtain ⟨rfl,-,rfl⟩ := valid_alu hs (hw.resolve_right fun h => h.noStep.2 _ _ can)
  rw [eq1] at ht
  have ht' : e.code[(u.set 3 1).adv.pc]? = some (some (3,true),.trap) := by
    simp only [TState.adv,TState.set,hu]; native_decide
  have on : Guard.eval e (u.set 3 1).adv (some (3,true)) = some true := rfl
  have stop : Prog.NoStep e (u.set 3 1).adv := by
    refine ⟨by simp [Exited,ht'],fun r y h => ?_⟩
    unfold Valid at h
    rw [ht'] at h
    rcases post_of_step h with ⟨_,_,_,bad⟩|⟨off,_⟩
    · contradiction
    · exact absurd (on.symm.trans off) (by decide)
  have last := later_holds stop ⟨out,ht⟩ ht' rfl (by simp [Guard.srcs,Instr.srcs,TState.val,TState.set,TState.adv])
  refine List.forall_mem_cons.mpr ⟨by simp,fun r hr => ?_⟩
  obtain rfl := by simpa using last.subset hr
  simp [Ev.fp]

/-- **The failed load cannot supply itself**: past it nothing is stored to y, so the peer copies only an initial zero. -/
theorem no_failure : ¬program.Undefined := by
  refine StrongWords.no_echo (X := X) (Y := Y) two (by native_decide) ?_
    (fun _ _ h => StrongWords.forward (src := base "y") (dst := base "x") (k := 1) h (by native_decide)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide))
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  intro xs s h hz
  obtain ⟨hp,_,v,n,rfl,load,big⟩ := (StrongWords.low_bit (src := base "x") (X := X) (pre := [skip,skip])
    (more := [⟨[[.exit]],[]⟩]) (n := 8) (pc := 4) h (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide)).2 hz
  refine ⟨⟨v,n,rfl,load,big,?_⟩,fun _ hl => issue hp hz hl⟩
  intro r hr
  simpa [skip] using hr

#print axioms no_failure
#print axioms copies_undefined
#print axioms unset_store_undefined
#print axioms feeds_itself_undefined

end Lachesis.FailedLoad
