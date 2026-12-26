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

private def middle (b : Nat) : List Taken := [b,base "z",base "z" + b,1-b].map fun n => (.all,.all n)

private def access : Instr Front.Reg := .st (.strong .relaxed .gpu) (.sp .global) 2 (.disp 3 64 0) [.imm 1]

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
    (hz : Prog.NoStep e z) (h : Prog.Later e z qs) : ∀ r ∈ qs, r.unit = [] ∧ ∀ a ∈ r.own.flatten, a.fp = [] := by
  rcases qs with _|⟨r,qs⟩
  · simp
  obtain ⟨out,u,hv,ht⟩ := h
  have hc : e.code[z.pc]? = some (none,access) := by rw [hp]; native_decide
  have known := StrongWords.reached (n := 8) (pc := 6) (middle 1) (p := fun z =>
      (access.srcs.all fun a => (z.val e a).isSome) &&
        decide (walk e z.adv 3 = some ([skip,one .exit],none)))
    (by native_decide) hr (by native_decide)
  obtain ⟨set,hw⟩ := Bool.and_eq_true_iff.mp known
  obtain ⟨rfl,eq,kept⟩ := (hv.resolve_left (hz.2 _ _)).of_set hc (List.all_eq_true.mp set)
  have hu : u = z.adv := by rw [eq,funext kept]; rfl
  have later := walk_later (of_decide_eq_true hw) (rs := qs) (hu ▸ ⟨out,ht⟩)
  refine List.forall_mem_cons.mpr ⟨by simp [Ev.fp],fun a ha => ?_⟩
  rcases (by simpa using later.subset ha) with rfl|rfl <;> simp [skip,one,Ev.fp]

/-- A failing thread has no store to y. Thus the peer can only copy an initial
zero to x, contradicting the nonzero bit in the failing load. -/
theorem no_failure : ¬program.Undefined := by
  refine StrongWords.no_echo (X := X) (Y := Y) two (by native_decide) ?_ (fun _ _ h => peer h)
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
