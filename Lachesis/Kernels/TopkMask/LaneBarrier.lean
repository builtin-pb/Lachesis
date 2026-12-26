import Kernels.TopkMask.Bar
import Proofs.Kit.Realizable.Front.LayoutLookup

/-! # Only the CTA barrier instruction can touch its word

A window lookup reaches data, even on a speculative address.
A shuffle reaches its warp word instead. These are all the other
locations the instructions of this body can reach. The argument
includes the two lines the host may append for launch dependencies.
-/

namespace Lachesis.TopkMask.Bar
open Front
variable {S : Launches} {t : S.Thread} {r : Record} {s z : TState Reg}

def ordinary : Instr Reg → Bool
  | .ld .. | .st .. | .alu .. | .bra .. | .exit | .shfl .. | .atom ..
  | .red .. | .spin .. | .fence .. | .asyncWait .. => true
  | _ => false

set_option maxRecDepth 100000 in
private theorem body : text.program.body.all (fun gi =>
    (gi.2 matches .bar ..) || ordinary gi.2) = true := by
  decide +kernel

theorem line (H : History S) {n : Nat} {g i} (hl : (S.prog.env t).code[n]? = some (g,i)) :
    (g,i) = (none,.bar (.imm 0) (.imm 0) .sync) ∨ ordinary i = true := by
  have h := List.mem_of_getElem? hl
  rw [H.code] at h
  rcases List.mem_append.mp h with h|h
  · have hi := List.all_eq_true.mp body (g,i) h
    simp only [Bool.or_eq_true] at hi
    rcases hi with hbar|ho
    · cases i <;> cases hbar
      obtain ⟨rfl,rfl,rfl,rfl⟩ := zero_bar h
      exact .inl rfl
    · exact .inr ho
  · right
    split at h
    · cases h
    simp at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

def Away (r : Record) : Prop :=
  r.unit = [] ∧ ∀ st ∈ r.own, ∀ x ∈ st, ∀ κ c, (some κ,Loc.bar c 0) ∉ x.fp

theorem Away.failed (h : Away r) : Away r.fail := by
  refine ⟨h.1,?_⟩
  intro st hs x hx
  rcases List.mem_append.mp hs with hs|hs
  · exact h.2 st hs x hx
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp hx
  simp [Ev.fp]

private theorem no_lookup {w al n κ c}
    (h : (S.prog.env t).locate w al n = some (some κ,.bar c 0)) : False := by
  have loc : (S.prog.env t).locate w al n =
      ((S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1 t.2.2).locate w al n).map
        (fun l => (some t.1.val,l)) := by
    obtain ⟨i,b,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [loc] at h
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : l = .bar c 0 := (Prod.mk.inj he).2
  exact (Realizable.Layout.locate hl).not_bar

private theorem bytes {sp al n a fp} (h : (S.prog.env t).bytes sp al n a = some fp)
    (κ c : Nat) : (some κ,Loc.bar c 0) ∉ fp := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hi⟩ := h
  intro he
  obtain ⟨_,_,hl⟩ := mapM_mem hi _ he
  exact no_lookup hl

private theorem elems {sp k n a fps} {xs : List (Ev (Option Nat × Loc))}
    (h : (S.prog.env t).elems sp k n a = some fps)
    (hx : ∀ x ∈ xs, x.fp ∈ fps) : Away ⟨[xs],[]⟩ := by
  refine ⟨rfl,?_⟩
  intro st hs x he κ c hl
  obtain rfl := List.mem_singleton.mp hs
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hs⟩ := h
  obtain ⟨_,_,hi⟩ := mapM_mem hs _ (hx x he)
  obtain ⟨_,_,ha⟩ := mapM_mem hi _ hl
  exact no_lookup ha

private theorem warp {i v y p so}
    (h : meetStep (S.prog.env t) s i v false y p [] so = some (r,z)) : Away r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    simp [Away,StepOut.fail,syncEvs,meetEv,Ev.fp,History.meet]

theorem away {i : Instr Reg} {y : Told} {p : Pick} (hi : ordinary i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Away r := by
  cases i <;> cases hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,rfl,_⟩ := h
    refine elems he fun x hx => ?_
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact List.fst_mem_of_mem_zipIdx hp
  case st =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    refine elems he fun x hx => ?_
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (List.of_mem_zip hp).1
  case red =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,_,_,rfl,_⟩ := h
    refine elems he fun x hx => ?_
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact List.fst_mem_of_mem_zipIdx hp
  case atom | spin =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,_,_,rfl,_⟩ := h
    simp [Away,Ev.fp,bytes he]
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp h
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    simp [Away,Ev.fp]

end Lachesis.TopkMask.Bar
#print axioms Lachesis.TopkMask.Bar.away
