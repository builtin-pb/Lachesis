import Kernels.MoeDispatch.Code
import Proofs.Kit.Realizable.Front.LayoutLookup
import Proofs.Kit.Warp.Sites

/-! # Only a CTA barrier reaches its word

This classification is prior to the paths. It applies even to records
after an instruction failed. The same check covers all six kernels. -/

namespace Lachesis.Dispatch.Bar
open Front
variable {S : Launches} {C : Calls} {t : S.Thread} {r : StepOut (Option Nat × Loc)} {s z : TState Reg}

def ordinary : Instr Reg → Bool
  | .ld .. | .st .. | .alu .. | .bra .. | .exit | .shfl .. | .atom ..
  | .spin .. | .fence .. | .asyncWait .. | .launchDependents | .unpack ..
  | .barWarp .. | .vote .. => true
  | _ => false

def arrival (e : Env Reg (Option Nat × Loc)) (pc m : Nat) (v : Told) : StepOut (Option Nat × Loc) :=
  ⟨syncEvs e { e.start with pc := pc, meets := m } full 0 false v ++
    barEvs (e.bar 0) (0, none) 0 e.ctaSize (weight e) true (v.own 2) (v.own 3), []⟩

def failed (e : Env Reg (Option Nat × Loc)) (pc m : Nat) (v : Told) : StepOut (Option Nat × Loc) :=
  ⟨[[.meet (e.meet full m) ⟨pc, 0⟩ v.ins], [.fail]], []⟩

theorem step (e : Env Reg (Option Nat × Loc)) (s : TState Reg) (v : Told) (p : Pick) :
    (Instr.bar (.imm 0) (.imm 0) .sync).step e s v p = some
      (if MeetOk s v.ins && ArgOk 0 v.ins then
        (arrival e s.pc s.meets v, { s.adv with meets := s.meets + 1 })
       else (failed e s.pc s.meets v,
          { s.past e (.bar (.imm 0) (.imm 0) .sync) p with meets := s.meets + 1 })) := by
  have i0 : s.barId e (.imm 0) = some 0 := rfl
  have imm (n : Nat) : s.val e (.imm n) = some n := rfl
  have hc : e.barCount 0 true = some e.ctaSize := rfl
  simp only [Instr.step, i0, imm, Option.bind_eq_bind, Option.bind_some, Nat.zero_mod,
    show ((BarForm.sync : BarForm Nat) != .arrive) = true from rfl, hc, Option.pure_def]
  simp only [meetStep, Instr.mask, imm, Option.bind_eq_bind, Option.bind_some,
    show full % 2^32 = full from rfl, full_names, guard, ↓reduceIte, Option.pure_def]
  simp only [show (0 : BarId).val = 0 from rfl]
  split <;> rfl

private def check : Guard Reg × Instr Reg → Bool
  | (none,.bar (.imm 0) (.imm 0) .sync) => true
  | (_,i) => ordinary i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem body : ∀ d ∈ programs, d.body.all check = true := by
  decide +kernel

theorem line (H : History S C) {n : Nat} {g i} (hl : (S.prog.env t).code[n]? = some (g,i)) :
    (g,i) = (none,.bar (.imm 0) (.imm 0) .sync) ∨ ordinary i = true := by
  have h := List.mem_of_getElem? hl
  rw [H.code] at h
  rcases List.mem_append.mp h with h|h
  · have hi := List.all_eq_true.mp (body _ (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1) (g,i) h
    unfold check at hi
    split at hi
    · left; assumption
    · right; grind only
  · right
    split at h
    · cases h
    simp at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

def Away (r : StepOut (Option Nat × Loc)) : Prop :=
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

def Located (t : S.Thread) (r : StepOut (Option Nat × Loc)) : Prop :=
  r.unit = [] ∧ ∀ st ∈ r.own, ∀ x ∈ st, ∀ l ∈ x.fp, ∃ w al n, (S.prog.env t).locate w al n = some l

private theorem bytes {sp al n a fp} (h : (S.prog.env t).bytes sp al n a = some fp)
    (l) (he : l ∈ fp) : ∃ w b x, (S.prog.env t).locate w b x = some l := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hi⟩ := h
  obtain ⟨_,_,hl⟩ := mapM_mem hi _ he
  exact ⟨_,_,_,hl⟩

private theorem elems {sp k n a fps} {xs : List (Ev (Option Nat × Loc))}
    (h : (S.prog.env t).elems sp k n a = some fps)
    (hx : ∀ x ∈ xs, x.fp ∈ fps) : Located (S := S) t ⟨[xs],[]⟩ := by
  refine ⟨rfl,?_⟩
  intro st hs x he l hl
  obtain rfl := List.mem_singleton.mp hs
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hs⟩ := h
  obtain ⟨_,_,hi⟩ := mapM_mem hs _ (hx x he)
  obtain ⟨_,_,ha⟩ := mapM_mem hi _ hl
  exact ⟨_,_,_,ha⟩

private theorem warp {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) : Away r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    simp [Away,StepOut.fail,syncEvs,meetEv,Ev.fp,History.meet]

theorem source {i : Instr Reg} {y : Told} {p : Pick} (hi : ordinary i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) :
    Located (S := S) t r ∨ ∃ v ord so, meetStep (S.prog.env t) s i v ord y p [] so = some (r,z) := by
  cases i <;> cases hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,rfl,_⟩ := h
    left
    refine elems he fun x hx => ?_
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact List.fst_mem_of_mem_zipIdx hp
  case st =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    left
    refine elems he fun x hx => ?_
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (List.of_mem_zip hp).1
  case atom | spin =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,_,_,rfl,_⟩ := h
    left
    refine ⟨rfl,?_⟩
    intro st hs x hx l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    first | subst st | rcases hs with rfl|rfl
    all_goals cases List.mem_singleton.mp hx
    all_goals exact bytes he l hl
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact .inr ⟨_,_,_,h⟩
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact .inr ⟨_,_,_,h⟩
  case barWarp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact .inr ⟨_,_,_,h⟩
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    left
    simp [Located,Ev.fp]

theorem away {i : Instr Reg} {y : Told} {p : Pick} (hi : ordinary i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Away r := by
  rcases source hi h with ⟨hu,loc⟩|⟨v,ord,so,st⟩
  · refine ⟨hu,?_⟩
    intro a ha x hx κ c hmem
    obtain ⟨_,_,_,hl⟩ := loc a ha x hx _ hmem
    exact no_lookup hl
  · exact warp st

end Lachesis.Dispatch.Bar
#print axioms Lachesis.Dispatch.Bar.away
