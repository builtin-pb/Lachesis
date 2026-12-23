import Tests.StrongWords

/-!
# A guard that is redundant on all defined inputs

When the first store is aligned, the guard of the publication must hold. Removing
it leaves the ordinary defined path intact. The guarded program is safe under D-UB,
but erasing that one guard exposes a failure. This is a model comparison.
The ptxas builds in the litmus record retained the guard as a conditional exit.
-/

namespace Lachesis.Alignment
open Runner Replay

set_option maxHeartbeats 1900000

private def text := include_str "../../litmus/memory/alignment-elides-a-guard-on-publication.litmus"
private def file := (testOf text).toOption.get (by native_decide)
private def sample := file.root
def program := sample.prog file.R.d

private abbrev T := RTh sample
private abbrev L := RLoc sample
private abbrev S := TState Front.Reg
private abbrev Rec := StepOut L
private def t0 : T := ⟨0,by native_decide⟩
private def t1 : T := ⟨1,by native_decide⟩
private def e := program.env t0
private def f := program.env t1
private def base (name : String) := ((file.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def loc (name : String) (i : Nat) := sample.loc ((locsOf file.R.d 400 (domOf file)).idxOf (.byte name none i))
private def X := loc "x" 0
private def Y := [loc "y" 0,loc "y" 1]
private def Z := [loc "z" 0,loc "z" 1]
private def ld (a : List L) (v : Val) : Ev L := .acc ⟨a,.read (.strong .relaxed .gpu) .ret v⟩
private def st (a : List L) (n : Nat) : Ev L := .acc ⟨a,.write (.strong .relaxed .gpu) n⟩
private def one (x : Ev L) : Rec := ⟨[[x]],[]⟩
private def skip : Rec := ⟨[],[]⟩

private def elide := (testOf (text.replace "@%p0 st." "st.")).toOption.get (by native_decide)
/-- The program with the guard erased, as the search launches it in a run that fails. -/
def elisionRun := (elide.sample "undefined").get (by native_decide)
def elided := elisionRun.2.prog elide.R.d

theorem after_elision : elided.Undefined := elide.certified elisionRun (by native_decide)

#print axioms after_elision

private def middle (b : Nat) : List (Pick Front.Reg) :=
  [⟨.alu (.cvt 64 32 false) 1 [.reg 0], b⟩,
   ⟨.alu .mov 2 [.imm (base "z")], base "z"⟩,
   ⟨.alu (.add 64) 3 [.reg 2,.reg 1], base "z" + b⟩,
   ⟨.alu (.setp .eq 32 false) 4 [.reg 0,.imm 0], 1-b⟩]

private def access : Pick Front.Reg :=
  ⟨.st (.strong .relaxed .gpu) (.sp .global) 2 (.disp 3 64 0) [.imm 1],()⟩

private theorem two : ∀ t : T, t = t0 ∨ t = t1 := by native_decide

variable {qs : List Rec} {z : S}

private def mid : List Rec := [skip,skip,skip,skip]
private def start (v : Val) := [one (ld [X] v),skip,skip,skip,skip,skip]
private def writes := [one (st Z 1),one (st Y 1),one .exit]

private theorem path (h : Run e e.start qs z) :
    (∃ v, qs <+: start v ++ writes) ∧
    (Prog.NoStep e z → z.pc = 6 ∧ Run e (StrongWords.afterMask e 1) mid z ∧
      ∃ v n, qs = start v ∧ Loaded 1 v n ∧ 0 < n) :=
  StrongWords.low_bit (src := base "x") (X := X) (pre := mid) (more := writes) (n := 8) (pc := 6) h
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)

private theorem peer (h : Run f f.start qs z) :
    ¬Prog.NoStep f z ∧ ∃ v n, Loaded 2 v n ∧ (n ≠ 0 → qs[0]? = some (one (ld Y v))) ∧
      qs <+: [one (ld Y v),one (st [X] (n % 256)),one .exit] :=
  StrongWords.forward (X := X) (Y := Y) (src := base "y") (dst := base "x") (k := 2) h (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

/-- A failing store cannot change the predicate on its successor. -/
private theorem issue (hp : z.pc = 6) (hr : Run e (StrongWords.afterMask e 1) mid z)
    (hz : Prog.NoStep e z) (h : Prog.Later e z qs) : ∀ r ∈ qs, r = skip ∨ r = one .exit := by
  rcases qs with _|⟨r,qs⟩
  · simp
  obtain ⟨out,u,hv,ht⟩ := h
  obtain ⟨_,rfl,eq,pc,_,_,site,-,kept⟩ := hv.resolve_left (hz.2 _ _)
  have store {a : S} {r : Rec} {b : S} (ha : a.pc = z.pc) (hv : Valid e a r b) : b = a.adv := by
    have hc : e.code[a.pc]? = some (none,access.1) := by rw [ha,hp]; native_decide
    unfold access at hc
    obtain ⟨_,_,_,rfl⟩ := valid_st hc hv
    rfl
  have pc' : u.pc = z.adv.pc := by
    rcases pc with pc|⟨a,r,b,ha,hb,pc⟩
    · exact pc
    rw [pc,store ha hb]
    simp [TState.adv,ha]
  have regs' : u.regs = z.regs := by
    have hc : e.code[z.pc]? = some (none,access.1) := by rw [hp]; native_decide
    cases hc.symm.trans site
    exact funext kept
  have hu : u = z.clearFault.adv := by rw [eq,pc',regs']; rfl
  subst u
  have hw : walk e (StrongWords.afterMask e 1) 8 = some (mid,some 6) := by native_decide
  have hv : (Cert.runOf e (StrongWords.afterMask e 1) (middle 1)).any fun (xs,t) =>
      decide (xs = mid ∧ walk e t.clearFault.adv 3 = some ([skip,one .exit],none)) := by native_decide
  obtain ⟨⟨_,t⟩,ht',hk⟩ := (Option.any_eq_true _ _).mp hv
  obtain ⟨rfl,hok⟩ := of_decide_eq_true hk
  obtain rfl := walk_unique hw (Cert.run_of ht') hr
  have later := walk_later hok (rs := qs) ⟨out,ht⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact .inl rfl
  simpa using later.subset ha

/-- A failing thread has no store to y. Thus the peer can only copy an initial
zero to x, contradicting the nonzero bit in the failing load. -/
theorem no_failure : ¬program.Undefined := by
  refine StrongWords.no_echo (X := X) (Y := Y) two ?_ (fun _ _ h => peer h)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  intro xs s h hz
  obtain ⟨hp,hs,v,n,rfl,load,big⟩ := (path h).2 hz
  refine ⟨⟨v,n,rfl,load,big,?_⟩,fun _ hl => issue hp hs hz hl⟩
  intro r hr
  simp only [start,List.mem_cons,List.not_mem_nil,or_false,or_self] at hr
  exact hr

open StrongWords

theorem safe : program.Safe := by
  refine StrongWords.safe [[X],Y,Z] 9 (by native_decide) (by native_decide) ?_ no_failure
  intro t qs z h
  rcases two t with rfl|rfl
  · obtain ⟨v,hp⟩ := (path h).1
    refine ⟨hp.length_le,?_⟩
    intro r hr
    have hm := hp.subset hr
    simp only [start,writes,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [one,skip,Good]
    · exact .load (by simp) _
    · exact .store (by simp) _
    · exact .store (by simp) _
    · exact .exit
  · obtain ⟨_,v,n,_,_,hp⟩ := peer h
    refine ⟨hp.length_le.trans (by decide : 3 ≤ 9),?_⟩
    intro r hr
    have hm := hp.subset hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl <;> simp [one,Good]
    · exact .load (by simp) _
    · exact .store (by simp) _
    · exact .exit

#print axioms safe

end Lachesis.Alignment
