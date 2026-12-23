import Proofs.Kit.Flow.Simulation
import Proofs.Kit.Warp.LaneStep
import Proofs.Kit.StepFacts

/-! # Instruction effects at ports and progress for scalar transfers -/

namespace Lachesis.Flow

/-- A scalar load, with its required result if known, or a scalar store. -/
inductive Transfer
  | load (sp : Win) (k : Nat) (addr : Term) (value : Value)
  | store (sp : Win) (k : Nat) (addr : Term)
  deriving Repr

def Transfer.Ok (e : Env Nat L) (ρ : Valuation) (P Q : StepOut L → Prop) : Transfer → Prop
  | .load sp k a v =>
    ∃ fp, e.bytes sp k k (a.eval ρ) = some fp ∧ ∀ w n, Loaded k w n →
      P ⟨[[.acc ⟨fp,.read .weak .ret w⟩]],[]⟩ →
      Q ⟨[[.acc ⟨fp,.read .weak .ret w⟩]],[]⟩ ∧ Fits ρ v n
  | .store sp k a =>
    ∃ fp, e.bytes sp k k (a.eval ρ) = some fp ∧ ∀ n, Q ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩

/-- Match the address retained by a scalar port and supply its results. -/
def Transfer.reply (t : Transfer) (c : Call) : Option (List Value) :=
  match t, c.tag with
  | .load sp k a v, .load sp' k' n =>
    if sp = sp' ∧ k = k' ∧ n = 1 ∧ c.args = [a] then some [v] else none
  | .store sp k a, .store sp' k' n =>
    if sp = .sp sp' ∧ k = k' ∧ n = 1 ∧ c.args = [a] then some [] else none
  | _, _ => none

section Scalar

variable {L : Type} {e : Env Nat L} {s : State} {P Q : StepOut L → Prop}
variable {ρ : Valuation} {sp : Win} {k d : Nat} {a x : Src Nat} {addr : Term} {v : Value}
  {i : Instr Nat} {c : Call} {ds : List Nat} {vs : List Value}

private theorem load_effect (ht : (Transfer.load sp k addr v).Ok e ρ P Q)
    (ha : s.val e a = some (addr.eval ρ)) (hf : s.fault = false)
    (hfire : Fired e s (.ld .weak sp k [d] a)) :
    (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
      Q r ∧ z.pc = s.pc + 1 ∧ z.fault = false ∧ Results ρ s z [d] [v] := by
  obtain ⟨g,hc,hg⟩ := hfire
  obtain ⟨fp,he,hv⟩ := ht
  have helems : e.elems sp k 1 (s.num e a) = some [fp] := by
    simp [Env.elems_one,TState.num_of_val ha,he]
  constructor
  · apply Can.valid hc hg hf
    have h : (Instr.step e s (.ld .weak sp k [d] a) [(.num 0,0)]).isSome := by
      rw [TState.num_of_val ha] at helems
      simp [Instr.step,loadStep,ha,helems,Loaded]
    obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,r,z,hz⟩
  · intro r z hr hp
    obtain ⟨cs,h⟩ := took hc hg hf hr
    obtain ⟨hl,hn,hr,hz⟩ := Instr.step_ld h helems
    rcases cs with _ | ⟨⟨w,n⟩,_|cs⟩ <;> simp at hl
    subst r z
    obtain ⟨hq,hv⟩ := hv w n (hn _ (List.mem_cons_self)) hp
    exact ⟨hq,rfl,hf,Results.one rfl hv⟩

private theorem store_effect (ht : (Transfer.store sp k addr).Ok e ρ P Q)
    (ha : s.val e a = some (addr.eval ρ)) (hx : ([x].mapM (s.val e)).isSome)
    (hf : s.fault = false) (hfire : Fired e s (.st .weak sp k a [x])) :
    (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
      Q r ∧ z.pc = s.pc + 1 ∧ z.fault = false ∧ Results ρ s z [] [] := by
  obtain ⟨g,hc,hg⟩ := hfire
  obtain ⟨fp,he,hq⟩ := ht
  have helems : e.elems sp k 1 (s.num e a) = some [fp] := by
    simp [Env.elems_one,TState.num_of_val ha,he]
  constructor
  · apply Can.valid hc hg hf
    obtain ⟨ys,hy⟩ := Option.isSome_iff_exists.mp hx
    have h : (Instr.step e s (.st .weak sp k a [x]) ()).isSome := by
      rw [TState.num_of_val ha] at helems
      simp [Instr.step,ha,helems,hy]
    obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(),r,z,hz⟩
  · intro r z hr _
    obtain ⟨⟨⟩,h⟩ := took hc hg hf hr
    obtain ⟨rfl,rfl⟩ := Instr.step_st h helems
    exact ⟨hq _,rfl,hf,Results.keep rfl⟩

/-- Actual scalar effects, including progress before any record is available. -/
theorem Transfer.effect {t : Transfer} (ht : t.Ok e ρ P Q)
    (hr : t.reply c = some vs) (ha : AtCall e s i ρ c ds)
    (hf : s.fault = false) (hfire : Fired e s i) :
    (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
      Q r ∧ z.pc = nextPC e.code.length s.pc c.tag ∧ z.fault = false ∧ Results ρ s z ds vs := by
  obtain ⟨tag,ts⟩ := c
  obtain ⟨args,data,hport,hargs,hdata⟩ := ha
  fun_cases port i <;> simp only [port] at hport
  all_goals try split at hport
  all_goals try contradiction
  all_goals
    simp only [Option.some.injEq,Port.mk.injEq] at hport
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hport
    cases t <;> simp only [Transfer.reply] at hr <;>
      first | contradiction | split at hr <;> try contradiction
  all_goals
    rename_i he
    obtain ⟨rfl,rfl,hlen,rfl⟩ := he
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp hlen
    cases hr
  · exact load_effect ht (by simpa [Option.bind_eq_some_iff] using hargs) hf hfire
  · exact store_effect ht (by simpa [Option.bind_eq_some_iff] using hargs) hdata hf hfire

end Scalar

open Lachesis.Warp

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L} {i : Instr Nat} {ρ : Valuation}
  {p : Port} {ds : List Nat} {k : Nat} {a : Src Nat} {cs : List (Val × Nat)}

set_option maxHeartbeats 1000000 in
theorem port_footprint (hp : port i = some p) {g : Guard Nat} (hg : g.eval e s = some true) :
    Instr.dsts i = p.outputs ∧ nextPc e s g i = some (nextPC e.code.length s.pc p.tag) := by
  fun_cases port i <;> simp_all only [port, ↓reduceIte, Option.some.injEq, reduceCtorEq]
  all_goals subst p
  all_goals exact ⟨rfl, by simp only [nextPc, hg]; rfl⟩

theorem Writes.vector {sem : Strength Rd} {sp : Space}
    (h : Instr.step e s (.ld sem (.sp sp) k ds a) cs = some (r,s')) :
    cs.length = ds.length ∧ s'.regs = ((ds.zip cs).foldl (fun t (d,_,n) => t.set d n) s).regs := by
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,hg,_,rfl⟩ := h
  exact ⟨((Option.guard_eq_some' _).mp hg).1,rfl⟩

theorem Writes.tc {mt : Meet} (h : Instr.step e s (.tcLd .s32x32b false ds a 0 0) (mt,cs) = some (r,s'))
    (hf : s'.fault = false) : Results ρ s s' ds (List.replicate ds.length none) := by
  obtain ⟨_,_,_,hc,hl,_,h⟩ := tcLdStep_cases h
  replace h := tcIssue_cases h
  apply Results.any (by simpa using hl.trans (Front.tcCells_length hc))
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · simp only [tcPack, List.zip_map_right, List.foldl_map]; rfl
  · contradiction

theorem Writes.vote {mt : Meet} {d : Nat} {m : Src Nat}
    (h : Instr.step e s (.vote .ballot d a false m) mt = some (r,s')) (hf : s'.fault = false) :
    Results ρ s s' [d] [none] := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  rcases meetStep_cases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact Results.one rfl (fits_unknown _ (voteOf .ballot mt.1))
  · contradiction

theorem Writes.arrive {d : Nat} {n tx : Src Nat} {v : Val} {j : Nat}
    (h : Instr.step e s (.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) d a n tx) (v,j) = some (r,s')) :
    Results ρ s s' [d] [none] := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact Results.one rfl (fits_unknown _ (Phase.state v j))

theorem Writes.parity {d : Nat} {q : Src Nat} {hint : Option (Src Nat)} {v w : Val}
    (h : Instr.step e s (.waitLoop .acquire .cta d a .parity q [] d false hint) (v,w) = some (r,s')) :
    Results ρ s s' [d] [none] := by
  simp only [Instr.step, iter, runBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,_,_,_,rfl⟩ := h
  exact Results.one rfl (fits_unknown _ 1)

end Lachesis.Flow
