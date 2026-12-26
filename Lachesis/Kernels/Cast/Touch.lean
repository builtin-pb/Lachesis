import Kernels.Cast.Pipeline.Bars
import Proofs.Kit.Separate

/-! # Writes by issued instructions, including a step using filled registers -/

namespace Lachesis.Project

open Front Flow

variable {L : Type} {r : StepOut L} {l : L} {w : Bool} {s z : State} {e : Env Nat L}
    {g : Guard Nat} {i : Instr Nat}

/-- An access to one location in a record, classified by whether it writes. -/
inductive Touch (r : StepOut L) (l : L) (w : Bool) : Prop
  | own {st : List (Ev L)} {a : Access L Empty .thread} :
      st ∈ r.own → .acc a ∈ st → l ∈ a.fp → a.op.writes = w → Touch r l w
  | unit {u : List (Access L Nat .unit)} {a : Access L Nat .unit} :
      u ∈ r.unit → a ∈ u → l ∈ a.fp → a.op.writes = w → Touch r l w

theorem Touch.issued (hit : Touch r l w) (next : Next e s r z) :
    ∃ g i, e.code[s.pc]? = some (g,i) ∧ ∃ (a : State) (r' : StepOut L) (z' : State),
      (∀ d n, s.regs d = some n → a.regs d = some n) ∧ Touch r' l w ∧ Took e a i r' z' := by
  have action {a b : State} {r' : StepOut L} (eq : a.pc = s.pc) (fill : ∀ d n, s.regs d = some n → a.regs d = some n)
      (writes : Touch r' l w) (valid : Valid e a r' b) :
      ∃ g i, e.code[s.pc]? = some (g,i) ∧ ∃ (c : State) (r'' : StepOut L) (b' : State),
        (∀ d n, s.regs d = some n → c.regs d = some n) ∧ Touch r'' l w ∧ Took e c i r'' b' := by
    unfold Valid at valid
    split at valid <;> try contradiction
    rename_i g i line
    refine ⟨g,i,eq ▸ line,a,r',b,fill,writes,?_⟩
    obtain ⟨told,pick,h⟩ := valid
    cases hg : g.eval e a with
    | none => simp [step,hg] at h
    | some x =>
      cases x with
      | true => exact ⟨told,pick,by simpa [step,hg] using h⟩
      | false =>
        simp [step,hg] at h
        cases h.1
        cases writes <;> contradiction
  rcases next with v|f
  · exact action rfl (fun _ _ => id) hit v
  cases f with
  | error => cases hit <;> simp_all [StepOut.fail]
  | @unset g i r b full regs _ _ fill v _ =>
    refine action (a := {s with regs := full}) rfl fill ?_ v
    rcases hit with ⟨hs,ha,hl,hw⟩|⟨hu,ha,hl,hw⟩
    · rcases List.mem_append.mp hs with hs|hs
      · exact .own hs ha hl hw
      · cases List.mem_singleton.mp hs; cases List.mem_singleton.mp ha
    · exact .unit hu ha hl hw

section
variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L} {x : E} {l : L}
  (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))

include hn

theorem Touch.write (wr : G.Writes x) (atByte : G.In x l) (init : ¬G.IsInit x) :
    ∃ (t : Th) (i : Nat) (r : StepOut L), (rs t)[i]? = some r ∧ Touch r l true := by
  cases he : G.ev x with
  | init u v => exact False.elim (init ⟨u,v,he⟩)
  | own t rec k ev =>
    cases ev <;> simp only [Exec.Writes,he,Exec.acc?,Option.any,reduceCtorEq] at wr
    rename_i a
    obtain ⟨i,j,_,pos,read⟩ := Prog.own_name hn he
    simp only [ownAt,Option.bind_eq_some_iff] at read
    obtain ⟨r,hr,st,hs,ha⟩ := read
    simp only [Exec.In,Exec.fp,he,Ev.fp] at atByte
    rw [Warp.writes_mapR] at wr
    exact ⟨t,i,r,hr,.own (List.mem_of_getElem? hs) (List.mem_of_getElem? ha) atByte wr⟩
  | unit e a =>
    obtain ⟨t,i,u,j,r,b,pos,hr,read,_,eq⟩ := Prog.unit_name hn he
    obtain ⟨tx,hx,ha⟩ := Option.bind_eq_some_iff.mp read
    have both := Access.mk.inj eq
    simp only [Exec.In,Exec.fp,he,both.1] at atByte
    have wr' := congrArg Op.writes both.2
    rw [Warp.writes_mapR,Warp.writes_mapR] at wr'
    simp only [Exec.Writes,he,Exec.acc?,Option.any,wr'] at wr
    exact ⟨t,i,r,hr,.unit (List.mem_of_getElem? hx) (List.mem_of_getElem? ha) atByte wr⟩

end

namespace Touch
open Warp
theorem load_only {o sp k ds a} (run : Took e s (.ld o sp k ds a) r z) :
    ¬Touch r l true := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,rfl,_⟩ := step
  rintro (⟨hs,ha,_,wr⟩ | ⟨hu,_⟩)
  · cases List.mem_singleton.mp hs
    obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
    cases eq
    cases wr
  contradiction

theorem wait_only {o sc d a ph q body p pos hint}
    (run : Took e s (.waitLoop o sc d a ph q body p pos hint) r z) :
    ¬Touch r l true := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
  rintro (⟨hs,ha,_,wr⟩ | ⟨hu,_⟩)
  · rcases List.mem_cons.mp hs with h | h
    · cases h; cases List.mem_singleton.mp ha; cases wr
    · cases List.mem_singleton.mp h; cases List.mem_singleton.mp ha; cases wr
  contradiction

variable {L : Type} {s z : State} {e : Env Nat L} {r : StepOut L} {l : L}
  {sp : Win} {a n : Src Nat} {v k : Nat} {fp : List L} {w : Bool}

theorem store {o xs} (hit : Touch r l w) (run : Took e s (.st o sp k a xs) r z)
    (ha : s.val e a = some v) :
    ∃ i < xs.length, ∃ j < k, e.locate sp 1 (v + i*k + j) = some l := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,found,_,_,rfl,_⟩ := step
  rcases hit with ⟨hs,hb,m,_⟩ | ⟨hu,_⟩
  · cases List.mem_singleton.mp hs
    obtain ⟨⟨fp,val⟩,part,eq⟩ := List.mem_map.mp hb
    cases eq
    exact Env.elems_loc found (List.of_mem_zip part).1 m
  contradiction

end Touch

open Warp
section Heap
variable {ℓ : KLaunch} {d : KDecoded} {c t k b : Nat} {s z : State} {i : Instr Nat} {r : StepOut Loc} {w : Bool}

/-- Lines that name no address of global memory, or only read there. -/
def sparesHeap : Instr Nat → Bool
  | .alu .. | .shfl .. | .bra .. | .fence .. | .bar .. | .groupCommit .. | .asyncWait .. | .exit | .mbInit .. | .mbInval ..
  | .waitLoop .. | .arrive _ (.sp .shared) .. | .st _ (.sp .shared) .. | .ld .. => true
  | .cpBulk (.sp .shared) _ _ _ (.bytes _) (some _) none false => true
  | _ => false

/-- The environment with no address of global memory: a line that still steps there names none. -/
private def hideGlobal (e : Env Nat Loc) : Env Nat Loc :=
  { e with locate := fun w => match w with | .sp .global | .generic => fun _ _ => none | _ => e.locate w }

private theorem no_heap {w : Win} {al n : Nat} : (hideGlobal (ℓ.env d c t)).locate w al n ≠ some (.heap k b) := by
  have byte {V : Vars} {c t : Nat} {sp : Space} {al n : Nat} : V.locate c t sp al n ≠ some (.heap k b) := fun h => by
    obtain ⟨v,-,h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h
  have named {w : Win} (ne : w ≠ .generic) : (d.vars ℓ.dyn).locateIn ℓ.clusters c t w al n ≠ some (.heap k b) := fun h => by
    unfold Vars.locateIn at h
    split at h <;> first | exact ne rfl | exact byte h | (split at h <;> first | exact byte h | contradiction | cases h)
  intro h
  rcases w with _|sp|_
  · cases h
  · by_cases g : sp = .global
    · subst g; cases h
    · exact named (w := .sp sp) (by simp) (by cases sp <;> first | exact (g rfl).elim | exact h)
  · exact named (w := .cluster) (by decide) h

/-- Such a line writes no allocation's byte. -/
theorem Touch.heap (single : d.paired = false) (hit : Touch r (.heap k b) true) (run : Took (ℓ.env d c t) s i r z) : sparesHeap i = false := by
  by_contra spare
  rw [Bool.not_eq_false] at spare
  have shared {al k' n : Nat} {ls : List Loc} (h : (ℓ.env d c t).bytes (.sp .shared) al k' n = some ls) :
      Loc.heap k b ∉ ls := fun hl => by
    obtain ⟨j,-,h⟩ := Pipeline.bytes_mem h hl
    exact no_heap (w := .sp .shared) h
  by_cases ld : i matches .ld ..
  · cases i <;> try contradiction
    exact Touch.load_only run hit
  by_cases wl : i matches .waitLoop ..
  · cases i <;> try contradiction
    exact Touch.wait_only run hit
  by_cases cp : i matches .cpBulk ..
  · obtain ⟨x,pick,hx⟩ := run
    unfold sparesHeap at spare
    split at spare <;> try contradiction
    obtain ⟨ls,ld,lm,v,w,-,hd,hm,rfl,-⟩ := step_cpBulk hx
    rcases hit with ⟨hs,ha,-,-⟩|⟨hu,ha,hl,wr⟩
    · simp [tileRec] at hs; subst hs; simp at ha
    · simp [tileRec,Access.signal] at hu; subst hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · cases wr
      · exact shared hd hl
      · exact shared hm hl
  obtain ⟨x,pick,hx⟩ := run
  have same : Instr.step (hideGlobal (ℓ.env d c t)) s x pick i = some (r,z) := by
    rw [← hx]
    unfold sparesHeap at spare
    split at spare <;> first | contradiction | rfl
  have miss : ∀ wr, ¬Placed (hideGlobal (ℓ.env d c t)) i wr (.heap k b) := by
    rintro wr (⟨w,al,n,loc,-⟩|⟨_,he⟩|⟨_,he⟩|he|he)
    · exact no_heap loc
    all_goals first | cases he | simp [hideGlobal,KLaunch.env,threadEnv,single] at he
  have pair : (hideGlobal (ℓ.env d c t)).pair = none := by simp [hideGlobal,KLaunch.env,threadEnv,single]
  have fp := instr_fp pair same
  rcases hit with ⟨hs,ha,hl,-⟩|⟨hu,ha,hl,-⟩
  · obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt miss (k := p) (j := q) (by rw [hp]; exact hq) hl
    cases eq
  · exact miss _ (fp.1 _ hu _ ha _ hl)

end Heap

section Sinks
variable {L : Type} {s z : State} {e : Env Nat L} {r : StepOut L} {l : L}

/-- A bulk copy out writes the bytes from its destination on. -/
theorem Touch.drain {dst src k : Src Nat} {a n : Nat} (hit : Touch r l true)
    (run : Took e s (.cpBulk (.sp .global) (.sp .shared) dst src (.bytes k) none none false) r z)
    (hd : s.val e dst = some a) (hk : s.val e k = some n) : ∃ j < n % 2^32, e.locate (.sp .global) 1 (a+j) = some l := by
  obtain ⟨x,pick,hx⟩ := run
  obtain ⟨b,hs⟩ : ∃ b, s.val e src = some b := by
    cases hs : s.val e src with
    | none => simp [Instr.step,hs,hd] at hx
    | some b => exact ⟨b,rfl⟩
  obtain ⟨ls,ld,v,-,h,rfl,-⟩ := Pipeline.step_drain hd hs hk hx
  rcases hit with ⟨hs,ha,-,-⟩|⟨hu,ha,hl,wr⟩
  · simp [storeRec] at hs; subst hs; simp at ha
  · simp [storeRec] at hu; subst hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · cases wr
    · exact Pipeline.bytes_mem h hl

/-- An atomic writes the bytes from its address on. -/
theorem Touch.atom {o op d xs} {sp : Win} {k v : Nat} {a : Src Nat} (hit : Touch r l true)
    (run : Took e s (.atom o sp k op d a xs) r z) (ha : s.val e a = some v) : ∃ j < k, e.locate sp 1 (v+j) = some l := by
  obtain ⟨_,_,hx⟩ := run
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hx
  obtain ⟨fp,h,_,_,_,_,rfl,_⟩ := hx
  rcases hit with ⟨hs,hb,m,_⟩|⟨hu,_⟩
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact Pipeline.bytes_mem h m
  · contradiction

end Sinks

end Lachesis.Project
