import Kernels.MoeDispatch.Sites
import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Prefix
import Proofs.Kit.Realizable.Front.LayoutLookup
import Proofs.Kit.Sym

/-! # The output-store address does not depend on the data

Even a thread that has gone past a failing instruction cannot use the
contents of an input vector as an output address. This file projects an
interval to the registers needed for the output address, ignoring the
others. Within the interval, a branch may skip any number of lines up
to the end of the interval. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

def internal (κ : Nat) (l : Location) (early := true) : Prop :=
  match l with
  | (some k,.byte _ (some _) _) => k = κ ∧ early = true
  | (some k,.meet ..) | (some k,.bar ..) => k = κ
  | _ => False

def Local (κ : Nat) (r : Record) (early := false) : Prop :=
  r.unit = [] ∧ ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.writes = true →
    (∀ l ∈ a.fp, internal κ l early) ∨ ∃ off v, a = ⟨heapBytes κ 8 off 4,.write .weak v⟩

variable {early : Bool}

theorem quiet {κ : Nat} : Local κ ⟨[],[]⟩ early := by simp [Local]

theorem Local.fail {κ : Nat} {r : Record} (h : Local κ r early) : Local κ r.fail early := by
  refine ⟨h.1,?_⟩
  intro st hs a he
  rcases List.mem_append.mp hs with hs|hs
  · exact h.2 st hs a he
  obtain rfl := List.mem_singleton.mp hs
  cases List.mem_singleton.mp he

theorem Local.weaken {κ : Nat} {r : Record} (h : Local κ r false) : Local κ r true := by
  refine ⟨h.1,?_⟩
  intro st hs a he hw
  rcases h.2 st hs a he hw with fp|w
  · left
    intro l hl
    have hi := fp l hl
    unfold internal at hi ⊢
    split at hi <;> grind
  exact Or.inr w

variable {S : Launches} {t : S.Thread} {r : Record} {s z : State}

private theorem shared {al n l}
    (h : (S.prog.env t).locate (.sp .shared) al n = some l) : internal t.1.val l := by
  rw [History.locate] at h
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [KLaunch.locate,Vars.locateIn] at hl
  split at hl
  · obtain ⟨_,_,hs,_,_,_,_,rfl⟩ := Realizable.Layout.varInfo hl
    rw [hs]
    exact ⟨rfl,rfl⟩
  contradiction

private theorem warp {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) : Local t.1.val r early := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    simp [Local,StepOut.fail,syncEvs,meetEv,Op.writes,History.meet,internal]

def bypass (early : Bool) : Instr Reg → Bool
  | .st _ (.sp .shared) .. => early
  | .ld .. | .alu .. | .bra .. | .shfl .. | .unpack .. | .vote .. => true
  | _ => false

private theorem local_step {i : Instr Reg} {y : Told} {p : Pick} (hi : bypass early i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Local t.1.val r early := by
  cases i <;> try cases hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,rfl,_⟩ := h
    refine ⟨rfl,?_⟩
    intro st hs a he
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨_,_,eq⟩ := List.mem_map.mp he
    cases eq
    intro hw
    contradiction
  case st sem sp k op as =>
    have eq : sp = .sp .shared := by
      unfold bypass at hi
      split at hi <;> grind
    subst sp
    change early = true at hi
    subst early
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    refine ⟨rfl,?_⟩
    intro st hs a ha _
    left
    intro l hb
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp ha
    cases eq
    simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨_,_,hi⟩ := he
    obtain ⟨_,_,hj⟩ := mapM_mem hi _ (List.of_mem_zip hp).1
    obtain ⟨_,_,hl⟩ := mapM_mem hj _ hb
    exact shared hl
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp h
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    exact quiet

def forward (early : Bool) (pc stop : Nat) (keys : List Reg) (i : Instr Reg) : Bool :=
  bypass early i && !i.holds && i.dsts.all (fun x => !keys.contains x) &&
    match i with
    | .bra k => pc < k && k ≤ stop
    | _ => Sym.writes i == some i.dsts

private theorem active {stop : Nat} {keys : List Reg} {i : Instr Reg} {v p}
    (lt : s.pc < stop) (hf : forward early s.pc stop keys i)
    (h : Instr.step (S.prog.env t) s v p i = some (r,z)) :
    Local t.1.val r early ∧ s.pc < z.pc ∧ z.pc ≤ stop ∧ ∀ x ∈ keys, z.regs x = s.regs x := by
  simp only [forward,Bool.and_eq_true] at hf
  obtain ⟨⟨⟨hi,hh⟩,keys'⟩,hw⟩ := hf
  refine ⟨local_step hi h,?_⟩
  split at hw
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hw.1,hw.2,fun _ _ => rfl⟩
  · rcases Sym.step_frame (eq_of_beq hw) h with ⟨pc,reg⟩|⟨e,_⟩
    · refine ⟨by omega,by omega,fun x hx => reg _ fun hm => ?_⟩
      have l := List.all_eq_true.mp keys' _ hm
      simp [hx] at l
    · simp [e] at hh

private theorem valid {stop : Nat} {keys : List Reg} {i : Instr Reg} {g}
    (lt : s.pc < stop) (hf : forward early s.pc stop keys i)
    (line : (S.prog.env t).code[s.pc]? = some (g,i))
    (h : Valid (S.prog.env t) s r z) :
    Local t.1.val r early ∧ s.pc < z.pc ∧ z.pc ≤ stop ∧ ∀ x ∈ keys, z.regs x = s.regs x := by
  rw [Valid,line] at h
  obtain ⟨v,p,h⟩ := h
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨b,_,h⟩ := h
  cases b
  · cases h
    exact ⟨quiet,Nat.lt_succ_self _,lt,fun _ _ => rfl⟩
  exact active lt hf h

theorem frame {stop : Nat} {keys : List Reg} {i : Instr Reg} {g}
    (lt : s.pc < stop) (hf : forward early s.pc stop keys i)
    (line : (S.prog.env t).code[s.pc]? = some (g,i))
    (h : Next (S.prog.env t) s r z) :
    Local t.1.val r early ∧ s.pc < z.pc ∧ z.pc ≤ stop ∧ ∀ x ∈ keys, z.regs x = s.regs x := by
  rcases h with h|h
  · exact valid lt hf line h
  cases h with
  | @error g i p hc _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans line))
    simp only [forward,Bool.and_eq_true] at hf
    have cleared : i.holds = false := by simpa using hf.1.1.2
    refine ⟨quiet.fail,?_,?_,?_⟩
    · simp [TState.past,cleared]
    · simp [TState.past,cleared]; exact lt
    · intro x hx
      exact ite_eq_right fun hm => by
        have := List.all_eq_true.mp hf.1.2 _ hm
        simp [hx] at this
  | @unset g i r z full regs hc _ _ does left =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans line))
    obtain ⟨hr,lo,hi,_⟩ := valid (s:={s with regs:=full}) lt hf line does
    refine ⟨hr.fail,lo,hi,fun x hx => left _ fun hm => ?_⟩
    simp only [forward,Bool.and_eq_true] at hf
    have := List.all_eq_true.mp hf.1.2 _ hm
    simp [hx] at this

end Lachesis.Dispatch.Combine.Static
