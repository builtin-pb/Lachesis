import Kernels.FA4SplitContext.PreparePositions

/-! # Users of the one shared word and barrier zero -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n i j pc v b : Nat} {x : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)} {fp : List (Option Nat × Loc)}
  {env : Env Reg (Option Nat × Loc)}

inductive Slot (env : Env Reg (Option Nat × Loc)) (b : Nat)
    (x : Entry (Option Nat × Loc)) : Prop where
  | away (short : ∀ m r, x.shape m r → r.own.length < 4 ∧
      ∀ a, Ev.acc a ∈ r.own.flatten → a.fp ≠ scratch)
  | store (lead : b = 0) (eq : x = write 22 scratch 0)
  | add (lead : b = 0) (eq : x = anyTotal scratch)
  | load (eq : x = unknown 89 scratch)
  | bar (which : x = barrier env 24 ∨ x = barrier env 88)

private theorem not_cells (c : FA4SplitContext.Call) (p : Launched) (b : Nat) (x : Buffer) :
    cells c p b x ≠ scratch := by
  intro eq
  have h : (some 0,Loc.byte "__dynamic_shmem__0" (some (0,none)) 0) ∈ cells c p b x :=
    eq.symm ▸ (by exact List.Mem.head _)
  simp only [cells,arrayBytes,List.mem_map] at h
  obtain ⟨_,⟨_,_,rfl⟩,eq⟩ := h
  have ne (o : Nat) : arrayLoc c p.ℓ x o ≠ Loc.byte "__dynamic_shmem__0" (some (0,none)) 0 := by
    unfold arrayLoc
    cases h : p.ℓ.allocLoc 1 (c.base x + o) with
    | none => nofun
    | some l =>
      obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap h
      nofun
  exact ne _ (Prod.mk.inj eq).2

private theorem Slot.par {i o k} : Slot env b (Prepare.par t p pc i o k) := by
  apply Slot.away
  rintro _ _ ⟨_,rfl⟩
  refine ⟨by simp,?_⟩
  intro a hit
  simp at hit
  subst a
  intro he
  change paramBytes (S:=S) t.1 (argVar scheduler.program i) o k = scratch at he
  have h : (some 0,Loc.byte "__dynamic_shmem__0" (some (0,none)) 0) ∈ paramBytes (S:=S) t.1
      (argVar scheduler.program i) o k := by rw [he]; exact List.Mem.head _
  simp [paramBytes] at h

private theorem Slot.pair {i} : Slot env b (Prepare.pair t p pc i) := by
  apply Slot.away
  rintro _ _ ⟨_,_,rfl⟩
  refine ⟨by simp,?_⟩
  intro a hit
  simp at hit
  rcases hit with rfl|rfl <;> intro he <;> have h := congrArg List.length he <;> simp [paramBytes,scratch] at h

private theorem Slot.read {y} : Slot env b (unknown pc (cells c p b y)) := by
  apply Slot.away
  rintro _ _ ⟨_,rfl⟩
  refine ⟨by simp,?_⟩
  intro a hit
  simp at hit
  subst a; exact not_cells _ _ _ _

private theorem Slot.output {y} : Slot env b (anyStore pc (cells c p b y)) := by
  apply Slot.away
  rintro _ _ ⟨_,rfl⟩
  refine ⟨by simp,?_⟩
  intro a hit
  simp at hit
  subst a; exact not_cells _ _ _ _

private theorem Slot.reset : Slot env b (write 26 (cells c p b .counter) 0) := by
  apply Slot.away
  rintro _ _ rfl
  refine ⟨by simp,?_⟩
  intro a hit
  simp at hit
  subst a; exact not_cells _ _ _ _

private theorem Slot.offer {values} : Slot env b (offered env pc v values) := by
  apply Slot.away
  rintro _ _ ⟨s,u,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,scratch,List.range_succ]

private theorem Slot.send : Slot env b (sending env pc) := by
  apply Slot.away
  rintro _ _ ⟨_,s,u,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,scratch,List.range_succ]

private theorem Slot.exit : Slot env b last := by
  apply Slot.away
  rintro _ _ rfl
  simp

private theorem Slot.launch : Slot env b handed := by
  apply Slot.away
  rintro _ _ ⟨_,rfl⟩
  simp

private theorem slot_end (hx : x ∈ effects env c b (cells c p b) scratch) :
    Slot env b x := by
  simp only [effects,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact .bar (.inr rfl)
  · exact .load rfl
  split at hx
  next live =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact .output
    · exact .output
    · exact .exit
  next =>
    cases List.mem_singleton.mp hx
    exact .exit

private theorem slot_body (hx : x ∈ freeQ env c b (cells c p b) scratch) :
    Slot env b x := by
  simp only [freeQ,freeK,loose,List.mem_append,List.mem_cons] at hx
  rcases hx with h|rfl|h|rfl|rfl|rfl|rfl|rfl|rfl|h|h
  · unfold request at h
    split at h <;> simp at h
    subst x; exact .read
  · exact .send
  · unfold request at h
    split at h <;> simp at h
    subst x; exact .read
  · exact .send
  · exact .send
  · exact .send
  · exact .send
  · exact .send
  · exact .send
  · unfold modified at h
    split at h <;> simp at h
    next lead => subst x; exact .add lead rfl
  · exact slot_end h

set_option maxHeartbeats 900000 in
theorem slot (hx : x ∈ openTrace t c p) :
    Slot (S.prog.env t) (tid t) x := by
  simp only [openTrace,throughIndex,List.mem_append,List.mem_cons] at hx
  rcases hx with h|rfl|rfl|rfl|h|rfl|h|h
  · simp only [params,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact .par | exact .pair
  · exact .offer
  · exact .launch
  · exact .offer
  · unfold zeros at h
    split at h <;> simp at h
    next lead => subst x; exact .store lead rfl
  · exact .bar (.inl rfl)
  · unfold zeros at h
    split at h <;> simp at h
    subst x; exact .reset
  · exact slot_body h


theorem Slot.arrival (s : Slot env b x) {u : Told}
    (shape : x.shape m (Dispatch.Bar.arrival env pc n u)) :
    x = barrier env 24 ∨ x = barrier env 88 := by
  cases s with
  | away h => exact (Nat.lt_irrefl 4 (h _ _ shape).1).elim
  | bar h => exact h
  | store _ eq => subst x; cases shape
  | add _ eq => subst x; obtain ⟨_,_,e⟩ := shape; cases e
  | load eq => subst x; obtain ⟨_,e⟩ := shape; cases e

theorem Slot.loaded (s : Slot env b x) {v : Val}
    (shape : x.shape m ⟨[[.acc ⟨scratch,.read .weak .ret v⟩]],[]⟩) :
    x = unknown 89 scratch := by
  cases s with
  | away h => exact ((h _ _ shape).2 _ (.head _) rfl).elim
  | bar h =>
    rcases h with rfl | rfl <;> obtain ⟨_,_,_,_,h⟩ := shape <;>
      rcases h with h|⟨h,_⟩ <;> cases h
  | store _ eq => subst x; cases shape
  | add _ eq => subst x; obtain ⟨_,_,e⟩ := shape; cases e
  | load eq => exact eq

theorem Slot.on_word (s : Slot env b x) (shape : x.shape m r) {op}
    (hit : Ev.acc ⟨scratch,op⟩ ∈ r.own.flatten) :
    b=0 ∧ (x = write 22 scratch 0 ∨ x = anyTotal scratch) ∨ x = unknown 89 scratch := by
  cases s with
  | away h => exact ((h _ _ shape).2 _ hit rfl).elim
  | bar h =>
    rcases h with rfl | rfl <;> obtain ⟨_,_,_,_,h⟩ := shape <;>
      rcases h with rfl|⟨rfl,_⟩ <;>
      simp [StepOut.fail,syncEvs,meetEv,barEvs,scratch,List.range_succ] at hit
  | store lead eq => exact .inl ⟨lead,.inl eq⟩
  | add lead eq => exact .inl ⟨lead,.inr eq⟩
  | load eq => exact .inr eq

end Lachesis.FA4SplitContext.Prepare
