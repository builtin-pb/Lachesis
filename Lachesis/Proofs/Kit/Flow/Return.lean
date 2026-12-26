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
    (ha : s.val e a = some (addr.eval ρ)) (hfire : Fired e s (.ld .weak sp k [d] a)) :
    (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
      Q r ∧ z.pc = s.pc + 1 ∧ Results ρ s z [d] [v] := by
  obtain ⟨g,hc,hg⟩ := hfire
  obtain ⟨fp,he,hv⟩ := ht
  have helems : e.elems sp k 1 (s.num e a) = some [fp] := by
    simp [Env.elems_one,TState.num_of_val ha,he]
  constructor
  · rw [TState.num_of_val ha] at helems
    exact Can.valid hc hg ⟨.all,.all,_,_,by simp only [Instr.step,loadStep,ha,helems,List.length_singleton,Option.bind_eq_bind,Option.bind_some]; rfl⟩
  · intro r z hr hp
    obtain ⟨told,pick,h⟩ := took hc hg hr
    obtain ⟨rfl,rfl⟩ := Instr.step_ld h helems
    obtain ⟨hq,hv⟩ := hv _ _ (Val.loads k (told.own 0) (pick.num 0)) hp
    exact ⟨hq,rfl,Results.one rfl hv⟩

private theorem store_effect (ht : (Transfer.store sp k addr).Ok e ρ P Q)
    (ha : s.val e a = some (addr.eval ρ)) (hx : ([x].mapM (s.val e)).isSome)
    (hfire : Fired e s (.st .weak sp k a [x])) :
    (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
      Q r ∧ z.pc = s.pc + 1 ∧ Results ρ s z [] [] := by
  obtain ⟨g,hc,hg⟩ := hfire
  obtain ⟨fp,he,hq⟩ := ht
  have helems : e.elems sp k 1 (s.num e a) = some [fp] := by
    simp [Env.elems_one,TState.num_of_val ha,he]
  constructor
  · obtain ⟨ys,hy⟩ := Option.isSome_iff_exists.mp hx
    rw [TState.num_of_val ha] at helems
    exact Can.valid hc hg ⟨.all,.all,_,_,by simp only [Instr.step,ha,helems,hy,List.length_singleton,Option.bind_eq_bind,Option.bind_some]; rfl⟩
  · intro r z hr _
    obtain ⟨_,_,h⟩ := took hc hg hr
    obtain ⟨rfl,rfl⟩ := Instr.step_st h helems
    exact ⟨hq _,rfl,Results.keep rfl⟩

/-- Actual scalar effects, including progress before any record is available. -/
theorem Transfer.effect {t : Transfer} (ht : t.Ok e ρ P Q)
    (hr : t.reply c = some vs) (ha : AtCall e s i ρ c ds)
    (hfire : Fired e s i) :
    (∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → P r →
      Q r ∧ z.pc = nextPC e.code.length s.pc c.tag ∧ Results ρ s z ds vs := by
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
  · exact load_effect ht (by simpa [Option.bind_eq_some_iff] using hargs) hfire
  · exact store_effect ht (by simpa [Option.bind_eq_some_iff] using hargs) hdata hfire

end Scalar

open Lachesis.Warp

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L} {i : Instr Nat} {ρ : Valuation}
  {p : Port} {ds : List Nat} {k : Nat} {a : Src Nat} {told : Told} {pick : Pick}

set_option maxHeartbeats 1000000 in
theorem port_footprint (hp : port i = some p) {g : Guard Nat} (hg : g.eval e s = some true) :
    Instr.dsts i = p.outputs ∧ nextPc e s g i = some (nextPC e.code.length s.pc p.tag) := by
  fun_cases port i <;> simp_all only [port, ↓reduceIte, Option.some.injEq, reduceCtorEq]
  all_goals subst p
  all_goals exact ⟨rfl, by simp only [nextPc, hg]; rfl⟩

theorem Writes.vector {sem : Strength Rd} {sp : Space}
    (h : Instr.step e s told pick (.ld sem (.sp sp) k ds a) = some (r,s')) :
    s'.regs = ((ds.zip ((List.range ds.length).map fun j => (told.own j).loaded k (pick.num j))).foldl
      (fun t (d,n) => t.set d n) s).regs := by
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  rw [show ds.zip ((List.range ds.length).map fun j => (told.own j).loaded k (pick.num j)) =
    ds.zipIdx.map fun (d,j) => (d,(told.own j).loaded k (pick.num j)) from
      List.ext_getElem (by simp) fun i h1 h2 => by simp, List.foldl_map]
  rfl

theorem Writes.tc (h : Instr.step e s told pick (.tcLd .s32x32b false ds a 0 0) = some (r,s'))
    (hf : r.fails = false) : Results ρ s s' ds (List.replicate ds.length none) := by
  obtain ⟨_,_,_,hc,h⟩ := tcLdStep_cases h
  rcases tcIssue_cases h with ⟨_,_,rfl⟩ | ⟨_,rfl,_⟩
  · exact Results.any (by simpa [tcPack] using Front.tcCells_length hc) rfl
  · contradiction

theorem Writes.vote {d : Nat} {m : Src Nat}
    (h : Instr.step e s told pick (.vote .ballot d a false m) = some (r,s')) (hf : r.fails = false) :
    Results ρ s s' [d] [none] := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  rcases meetStep_cases h with ⟨_,_,rfl⟩ | ⟨_,rfl,_⟩
  · exact Results.one rfl (fits_unknown _ (voteOf .ballot told.ins))
  · contradiction

theorem Writes.arrive {d : Nat} {n tx : Src Nat}
    (h : Instr.step e s told pick (.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) d a n tx) = some (r,s')) :
    Results ρ s s' [d] [none] := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact Results.one rfl (fits_unknown _ _)

theorem Writes.parity {d : Nat} {q : Src Nat} {hint : Option (Src Nat)}
    (h : Instr.step e s told pick (.waitLoop .acquire .cta d a .parity q [] d false hint) = some (r,s')) :
    Results ρ s s' [d] [none] := by
  simp only [Instr.step, iter, runBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,_,_,_,rfl⟩ := h
  exact Results.one rfl (fits_unknown _ 1)

end Lachesis.Flow
