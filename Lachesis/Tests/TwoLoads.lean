import Tests.StrongWords

/-!
# Two strong loads (T117)

Search runs out of programs while trying to settle `program clean`. Prove safety
on the decoded launch instead. The values are unrestricted in the local proof,
including when the subtraction wraps. Every access is one of two whole words.
-/

namespace Lachesis.TwoLoads
open Runner StrongWords

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

private def text := include_str "../../litmus/memory/lb-two-strong-loads-sub-dep.litmus"
private def file := (testOf text).toOption.get (by native_decide)
private def x := file.root
def program := x.prog file.R.d
private abbrev T := RTh x
private abbrev L := RLoc x
private abbrev S := TState Front.Reg
private abbrev Rec := StepOut L
private def e (t : T) := program.env t
private def source (t : T) := if t.val = 0 then "x" else "y"
private def target (t : T) := if t.val = 0 then "y" else "x"
private def address (name : String) := ((file.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def fp (name : String) := (List.range 4).map fun i =>
  x.loc ((locsOf file.R.d 400 (domOf file)).idxOf (.byte name none i))
private def ld (t : T) (v : Val) : Ev L := .acc ⟨fp (source t),.read (.strong .relaxed .gpu) .ret v⟩
private def st (t : T) (n : Nat) : Ev L := .acc ⟨fp (target t),.write (.strong .relaxed .gpu) n⟩
private def one (a : Ev L) : Rec := ⟨[[a]],[]⟩

private def words := [fp "x",fp "y"]

private def Ready (t : T) (s : S) (n : Nat) :=
  ∀ ⦃xs z⦄, Run (e t) s xs z → ¬Prog.NoStep (e t) z ∧ xs.length ≤ n ∧ ∀ r ∈ xs, Good words r

private theorem line {t : T} {s : S} {n : Nat}
    (can : ∃ a u, Valid (e t) s a u)
    (step : ∀ a u, Valid (e t) s a u → Good words a ∧ Ready t u n) : Ready t s (n+1) := by
  intro xs z h
  cases xs with
  | nil =>
    have hz : z = s := h
    obtain ⟨a,u,hv⟩ := can
    subst z
    exact ⟨fun no => no.2 a u hv,by simp,by simp⟩
  | cons a xs =>
    obtain ⟨u,hv,ht⟩ := h
    obtain ⟨hg,hs⟩ := step a u hv
    obtain ⟨ok,le,all⟩ := hs ht
    exact ⟨ok,Nat.succ_le_succ le,fun r hr => (List.mem_cons.mp hr).elim (fun eq => eq.symm ▸ hg) (all r)⟩

private theorem load {t : T} {s : S} {n d : Nat}
    (hc : (e t).code[s.pc]? = some (none,.ld (.strong .relaxed .gpu) (.sp .global) 4 [d] (.imm (address (source t)))))
    (after : ∀ v, Ready t (s.set d v).adv n) : Ready t s (n+1) := by
  have bytes : ∀ u, (e u).bytes (.sp .global) 4 4 (address (source u)) = some (fp (source u)) := by native_decide
  refine line ⟨one (ld t (.num 0)), _, ld_steps hc rfl (bytes t) (.num 0) 0⟩ ?_
  intro r u h
  obtain ⟨l,v,k,rfl,hl,_,rfl⟩ := valid_ld hc h
  have : l = fp (source t) := Option.some.inj (hl.symm.trans (bytes t))
  subst l
  refine ⟨?_,after k⟩
  simpa [Good,ld] using Site.load ((show ∀ u, fp (source u) ∈ words by native_decide) t) v

private theorem alu {t : T} {s : S} {n d : Nat} {o : AluOp} {xs}
    (hc : (e t).code[s.pc]? = some (none,.alu o d xs))
    (ha : xs.length = o.arity)
    (hd : o.unspec (xs.map (s.num (e t))) = none)
    (hx : xs.mapM (s.val (e t)) = some (xs.map (s.num (e t))))
    (after : ∀ v, Ready t (s.set d v).adv n) : Ready t s (n+1) := by
  let v := o.apply (xs.map (s.num (e t)))
  refine line ⟨⟨[],[]⟩,(s.set d v).adv,valid_of (told := .all) (pick := .all v) hc ?_⟩ ?_
  · simp [Instr.step,hx,ha,AluOp.gives,hd,v]
  intro r u h
  obtain ⟨rfl,_,rfl⟩ := valid_alu hc h hd
  exact ⟨by simp [Good],after _⟩

private theorem ready (t : T) : Ready t (e t).start 6 := by
  have code : ∀ t, ((e t).code.drop (e t).entry).take 6 =
    [(none,.ld (.strong .relaxed .gpu) (.sp .global) 4 [0] (.imm (address (source t)))),
     (none,.ld (.strong .relaxed .gpu) (.sp .global) 4 [1] (.imm (address (source t)))),
     (none,.alu (.sub 32) 2 [.reg 0,.reg 1]),
     (none,.alu (.add 32) 2 [.reg 2,.imm 1]),
     (none,.st (.strong .relaxed .gpu) (.sp .global) 4 (.imm (address (target t))) [.reg 2]),
     (none,.exit)] := by native_decide
  have atLine (i : Nat) (hi : i < 6) :=
    (List.getElem?_take_of_lt hi (l := (e t).code.drop (e t).entry)).symm
  simp only [List.getElem?_drop,code] at atLine
  refine load (atLine 0 (by decide)) fun a => ?_
  refine load (atLine 1 (by decide)) fun b => ?_
  refine alu (atLine 2 (by decide)) rfl rfl rfl fun c => ?_
  refine alu (atLine 3 (by decide)) rfl rfl rfl fun d => ?_
  have stpc : (e t).code[(e t).entry+4]? = some
    (none,.st (.strong .relaxed .gpu) (.sp .global) 4 (.imm (address (target t))) [.reg 2]) := atLine 4 (by decide)
  have hb : ∀ u, (e u).bytes (.sp .global) 4 4 (address (target u)) = some (fp (target u)) := by native_decide
  let s := ((((((e t).start.set 0 a).adv.set 1 b).adv.set 2 c).adv.set 2 d).adv)
  have hv : Valid (e t) s (one (st t (d % 2^32))) s.adv :=
    valid_of (told := .all) (pick := .all) stpc (by simp [Instr.step,TState.val,Env.elems_one,hb,s,TState.adv,TState.set,one,st])
  refine line ⟨_,_,hv⟩ fun r u h => ?_
  obtain ⟨l,rfl,hl,rfl⟩ := valid_st stpc h
  have : l = fp (target t) := Option.some.inj (hl.symm.trans (hb t))
  subst l
  refine ⟨?_,?_⟩
  · simp [Good]; exact .store ((show ∀ u, fp (target u) ∈ words by native_decide) t) _
  have endpc : (e t).code[(e t).entry+5]? = some (none,.exit) := atLine 5 (by decide)
  have done : Valid (e t) s.adv (one .exit) { s.adv with pc := (e t).code.length } :=
    valid_of (told := .all) (pick := .all) endpc rfl
  refine line ⟨_,_,done⟩ fun r u h => ?_
  obtain ⟨rfl,rfl⟩ := valid_exit endpc h
  refine ⟨by simp [Good]; exact .exit, ?_⟩
  intro xs z hr
  have end' : Exited (e t) { s.adv with pc := (e t).code.length } := by simp [Exited]
  obtain ⟨rfl,hz⟩ := run_exited hr end'
  subst z
  exact ⟨fun h => h.1 end',by simp,by simp⟩

theorem unstuck (rs) : ¬program.Stuck rs := by
  rintro ⟨t,z,hr,hz⟩
  exact (ready t hr).1 (hz.noStep hr ((by native_decide : ∀ t, ∀ gi ∈ (program.env t).code, gi.2.quiet = true) t))

theorem no_failure : ¬program.Undefined := fun h => let ⟨rs,h,_⟩ := h.first; unstuck rs h

#print axioms no_failure

theorem safe : program.Safe :=
  StrongWords.safe words 6 (by native_decide) (by native_decide) (fun t _ _ hr => (ready t hr).2) no_failure

#print axioms safe

end Lachesis.TwoLoads
