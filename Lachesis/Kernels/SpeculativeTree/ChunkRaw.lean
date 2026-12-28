import Kernels.SpeculativeTree.ChunkPrologue
import Proofs.Kit.Sym
import Proofs.Kit.Lines

/-! # Arbitrary responses cannot create a global store in the reduction

This argument precedes the proof identifying the input vectors. It
includes failed steps and successful meetings with arbitrary replies. -/
namespace Lachesis.SpeculativeTree.Chunk.Raw
open Front Flow

variable {S : Launches} {t : S.Thread} {s z : State} {r : Record} {i : Instr Reg}

def internal (t : S.Thread) (l : Location) : Prop :=
  ∃ a, l = (some t.1.val,a) ∧ S.launches[t.1].d.V.spaceOf a ≠ .global

def Local (t : S.Thread) (r : Record) : Prop :=
  ∀ a : Access Location Empty .thread, .acc a ∈ r.own.flatten →
    a.op.writes → ∀ l ∈ a.fp, internal t l

theorem local_fail (h : Local t r) : Local t r.fail := by
  intro a ha
  apply h
  simpa [StepOut.fail] using ha

private theorem shared {n : Nat} {l : Location}
    (h : (S.prog.env t).locate (.sp .shared) 1 n = some l) : internal t l := by
  rw [History.locate] at h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,rfl,?_⟩
  simp only [KLaunch.locate,Vars.locateIn] at ha
  split at ha
  next =>
    obtain ⟨v,hv,he⟩ := List.exists_of_findSome?_eq_some ha
    have vs : v.space = .shared := beq_iff_eq.mp (List.mem_filter.mp hv).2
    rw [vs] at he
    split at he
    · obtain rfl := Option.some.inj he; exact by intro e; cases e
    · contradiction
  next => contradiction

private theorem store {u : Told} {c : Pick} {w k a xs}
    (h : Instr.step (S.prog.env t) s u c (.st w (.sp .shared) k a xs) = some (r,z)) :
    Local t r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,_,ls,hl,vs,_,he⟩ := h
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
  intro b hb _ l h
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at hb
  obtain ⟨⟨fp,v⟩,hv,eq⟩ := hb
  cases eq
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at hl
  obtain ⟨_,_,hl⟩ := hl
  obtain ⟨_,_,hl⟩ := mapM_mem hl fp (List.of_mem_zip hv).1
  obtain ⟨_,_,hl⟩ := mapM_mem hl l h
  exact shared hl

private theorem rendezvous {u : Told} {c : Pick} {v : Nat} {ok : Bool}
    {post : Option State} {rest : List (List (Ev Location))}
    (h : meetStep (S.prog.env t) s i v false u c rest post ok = some (r,z))
    (hr : Local t ⟨rest,[]⟩) : Local t r := by
  obtain ⟨_,he,_⟩ := meetStep_read h
  subst r
  have aux (b : Record) (hb : Local t b) (q : Option State) :
      Local t (if q.isSome then b else b.fail) := by
    split
    · exact hb
    · exact local_fail hb
  apply aux
  split
  · intro b hb hw l hl
    rw [List.flatten_append,List.mem_append] at hb
    rcases hb with hb|hb
    · simp only [syncEvs,meetEv,List.flatten_cons,List.flatten_nil,List.cons_append,
        List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with h|h|h <;> cases h <;> simp only [List.mem_singleton] at hl <;>
        subst l <;> rw [Dispatch.History.meet] <;> exact ⟨_,rfl,by intro e; cases e⟩
    · exact hr b hb hw l hl
  · intro b hb
    simp [meetEv] at hb

def allowed : Instr Reg → Bool
  | .alu .. | .ld .. | .shfl .. | .redux .. | .bra .. => true
  | .bar b n f => decide (b = .imm 0 ∧ n = .imm 0 ∧ f = .sync)
  | .st _ w .. => decide (w = .sp .shared)
  | _ => false

theorem local_step (ha : allowed i) {u : Told} {c : Pick}
    (h : Instr.step (S.prog.env t) s u c i = some (r,z)) : Local t r := by
  cases i <;> simp only [allowed,decide_eq_true_eq,Bool.false_eq_true] at ha
  case alu =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,_,_,_,he⟩ := h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
    simp [Local]
  case bra =>
    cases h
    simp [Local]
  case ld =>
    rw [Instr.step] at h
    obtain ⟨_,_,_,_,_,rfl,_⟩ := loadStep_cases h
    intro a ha hw
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
    obtain ⟨⟨_,_,_⟩,_,h⟩ := ha
    cases h
    contradiction
  case st => subst ha; exact store h
  case bar =>
    obtain ⟨rfl,rfl,rfl⟩ := ha
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.bind_some] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    apply rendezvous h
    intro b hb _ l hl
    simp [barEvs] at hb
    rcases hb with h|h <;> subst b <;> simp only [List.mem_singleton] at hl <;>
      subst l <;> rw [Dispatch.History.bar] <;> exact ⟨_,rfl,by intro e; cases e⟩
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact rendezvous h (by simp [Local])
  case redux =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact rendezvous h (by simp [Local])

end Lachesis.SpeculativeTree.Chunk.Raw
