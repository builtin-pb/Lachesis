import Proofs.Kit.Realizable.Front.PollForms
import Lean.Elab.Tactic.Unfold

/-!
# Deriving operands and windows from the instruction table

Lookup in the qualifier bag limits the types and spaces. A floating
atomic can only emit an exchange. An integer atomic that can be a CAS
has width four or eight. A parameter store emits only register moves.
A multicast copy goes from global to cluster shared memory.
-/

namespace Lachesis.Realizable.Reader

open Front

variable {α β : Type}

theorem one_mem {xs : List (String × α)} {a : α} (h : Gets (one xs) (some a)) :
    ∃ s, (s,a) ∈ xs := by
  unfold one at h
  obtain ⟨_,_,h⟩ := gets_bind h
  unfold take? at h
  obtain ⟨_,_,h⟩ := gets_bind h
  split at h
  · obtain ⟨_,_,h⟩ := gets_bind h
    exact ⟨_,Layout.lookup_mem (gets_pure h)⟩
  · cases gets_pure h

theorem need_mem {xs : List (String × α)} {a : α} {what : String} (h : Gets (need what xs) a) :
    ∃ s, (s,a) ∈ xs := by
  unfold need at h
  obtain ⟨_ | b,hb,h⟩ := gets_bind h
  · exact (gets_throw h).elim
  · obtain rfl := gets_pure h
    exact one_mem hb

theorem named_mem {s : String} {t : PTX.Ty} {xs} (h : Gets (tyNamed xs) (s,t)) :
    (s,t) ∈ PTX.types ∧ s ∈ xs := by
  unfold tyNamed at h
  obtain ⟨⟨u,v⟩,hn,h⟩ := gets_bind h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (gets_pure h)
    obtain ⟨q,hq⟩ := need_mem hn
    obtain ⟨⟨a,b⟩,hab,h⟩ := List.mem_map.mp hq
    obtain ⟨_,e⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hab,List.contains_iff_mem.mp he⟩
  · exact (gets_throw h).elim

theorem ld_width {t : PTX.Ty} (h : Gets (ty memTys) t) : 0 < t.width / 8 := by
  unfold ty at h
  obtain ⟨⟨s,t'⟩,ht,h⟩ := gets_bind h
  obtain rfl := gets_pure h
  have check : PTX.types.all (fun p => !(memTys.contains p.1) || 0 < p.2.width / 8) := by decide
  obtain ⟨hm,hx⟩ := named_mem ht
  simpa [hx] using List.all_eq_true.mp check (s,t') hm

theorem cas_width {p : String × PTX.Ty} {xs ops} (h : Gets (tyNamed xs) p)
    (ho : atomInts.lookup p.1 = some ops) : p.2.width / 8 = 4 ∨ p.2.width / 8 = 8 := by
  have check : PTX.types.all (fun p =>
      !(atomInts.lookup p.1).isSome || (p.2.width / 8 == 4 || p.2.width / 8 == 8)) := by decide
  simpa [ho] using List.all_eq_true.mp check p (named_mem h).1

theorem window {xs : List (String × Win)} {w} (h : Gets (one xs) w)
    (hw : xs.all (fun p => p.2 != .sp .tmem)) : w.getD .generic ≠ .sp .tmem := by
  cases w with
  | none => decide
  | some w =>
    obtain ⟨s,hs⟩ := one_mem h
    simpa using List.all_eq_true.mp hw (s,w) hs

theorem wide {w ww : Win} {n t} (hw : w ≠ .sp .tmem) (h : Gets (wideOf n t w) ww) :
    ww ≠ .sp .tmem := by
  unfold wideOf at h
  split at h
  · split at h
    all_goals first | obtain rfl := gets_pure h; decide | exact (gets_throw h).elim
  · split at h
    · exact (gets_throw h).elim
    · exact gets_pure h ▸ hw

theorem bind {u : R α} {k : α → Form} (h : ∀ a, Gets u a → Emits (k a)) : Emits (u >>= k) := by
  intro o ho
  obtain ⟨a,ha,hk⟩ := gets_bind ho
  exact h a ha o hk

/-- Every value a reader can return satisfies `P`. The reader's guards,
matches and binds are opened by `yields`; only the returned tuples remain. -/
def Yields (P : α → Prop) (f : R α) : Prop := ∀ x, Gets f x → P x

theorem yields_bind {P : β → Prop} {u : R α} {k : α → R β} (h : ∀ a, Gets u a → Yields P (k a)) :
    Yields P (u >>= k) := fun o ho => let ⟨a,ha,hk⟩ := gets_bind ho; h a ha o hk

theorem yields_pure {P : α → Prop} {a : α} (h : P a) : Yields P (pure a) := fun _ hx => gets_pure hx ▸ h

theorem yields_throw {P : α → Prop} (e : String) : Yields P (throw e) := fun _ h => (gets_throw h).elim

scoped macro "yields" : tactic => `(tactic|
  repeat' first
  | with_reducible apply yields_bind; intro _ _
  | with_reducible apply yields_pure
  | with_reducible exact yields_throw _
  | dsimp only
  | split)

/-- Neither memory reader can name Tensor Memory. Every element has a byte. -/
theorem access_width {O : Type} {rel : O} {own wins} (hw : wins.all (fun p => p.2 != .sp .tmem)) :
    Yields (fun r : Option String × Strength O × Win × Nat × PTX.Ty =>
      r.2.2.1 ≠ .sp .tmem ∧ 0 < r.2.2.2.2.width / 8) (access rel own wins) := by
  unfold access
  yields
  all_goals exact ⟨window ‹_› hw,ld_width ‹_›⟩

/-- The operations shared by atom, red and cp.reduce: a compare-and-swap takes a 32- or 64-bit type. -/
theorem atomOp_width {fts ftz swaps} : Yields (fun r : PTX.Ty × Nat × AtomOp =>
    r.2.2 = .cas → r.1.width / 8 = 4 ∨ r.1.width / 8 = 8) (atomOp fts ftz swaps) := by
  unfold atomOp
  yields
  all_goals intro h; first | exact cas_width ‹_› ‹_› | cases h

/-- The qualifiers shared by atom and red name no Tensor Memory. -/
theorem atomic_width {sems fts swaps} :
    Yields (fun r : Strength (Rd × Wr) × Win × PTX.Ty × Nat × Nat × AtomOp => r.2.1 ≠ .sp .tmem ∧
      (r.2.2.2.2.2 = .cas → r.2.2.1.width / 8 = 4 ∨ r.2.2.1.width / 8 = 8)) (atomic sems fts swaps) := by
  unfold atomic
  yields
  all_goals exact ⟨window ‹_› (by decide),atomOp_width _ ‹_›⟩

theorem packInto_raw {w : Nat} {d : Reg} {xs : List (Src Reg)} : ∀ i ∈ packInto w d xs, Raw i := by
  cases xs with
  | nil => simp [packInto]
  | cons => intro i hi; rcases List.mem_cons.mp hi with rfl | hi <;> [trivial; (obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; trivial)]

/-- A vector's sources are packed by register lines only. -/
theorem packedSrc_raw {t : PTX.Ty} {xs : List Opd} :
    Yields (fun r : List (Instr Reg) × Src Reg => ∀ i ∈ r.1, Raw i) (packedSrc t xs) := by
  unfold packedSrc
  yields
  all_goals first | exact packInto_raw | simp

/-- A call's `.param` variable is read and written by register lines only. -/
theorem frame_safe (load : Bool) (al : Nat) (bs : List Reg) : Emits (frameAccess load al bs) := by
  unfold frameAccess
  repeat' first
    | with_reducible apply guarded
    | with_reducible apply branches
    | with_reducible apply skip; intro x
    | dsimp only
    | split
  all_goals apply returns; intro i hi
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; trivial)
    | (rcases List.mem_append.mp hi with hi | hi
       · obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp hi
         exact packInto_raw i hi
       · first | cases hi | (obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; trivial))

theorem load_safe : Emits ld := by
  unfold ld
  apply skip; intro _
  apply skip; intro _
  split
  · exact frame_safe _ _ _
  apply skip; intro _
  apply skip; intro _
  apply bind; rintro ⟨sem,s,w,n,t⟩ ht
  obtain ⟨hw',pos⟩ := access_width (by decide) _ ht
  dsimp only
  repeat' first
    | with_reducible apply guarded
    | with_reducible apply bind (u := wideOf _ _ _); intro ww hww
    | with_reducible apply skip; intro x
  apply returns
  have good := wide hw' (by assumption)
  simp only [Output,List.forall_mem_cons]
  constructor
  · split <;> simp [Raw,good,pos]
  · split_ifs <;> simp [Raw]

theorem atom_safe : Emits atom := by
  unfold atom
  apply bind; rintro ⟨s,w,t,n,k,op⟩ ht
  obtain ⟨hw,hk⟩ := atomic_width _ ht
  dsimp only at hw hk
  repeat' first
    | with_reducible apply bind (u := packedSrc _ _); rintro ⟨pre, b⟩ hp
    | with_reducible apply skip; intro x
    | with_reducible apply branches
    | with_reducible exact abort
    | dsimp only
    | split
  all_goals apply returns
  all_goals first
    | (cases op <;> simp_all [Output,Raw])
    | (intro i hi
       rcases List.mem_append.mp hi with hi | hi
       · exact packedSrc_raw _ hp i hi
       · (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi); rcases hi with rfl | rfl <;> trivial)

/-- A reduction's vector is packed by register lines only. -/
theorem red_safe : Emits red := by
  unfold red
  repeat' first
    | with_reducible apply bind (u := packedSrc _ _); rintro ⟨pre, b⟩ hp
    | with_reducible apply branches
    | with_reducible exact redAsync_safe
    | with_reducible apply skip; intro x
    | dsimp only
  all_goals apply returns; intro i hi
  all_goals rcases List.mem_append.mp hi with hi | hi
  all_goals first | exact packedSrc_raw _ hp i hi | simp_all [Raw]

/-- The `multimem` readers' last lines are the instruction and a load's unpacking. -/
theorem multimem_safe : Emits multiSt ∧ Emits multiRed ∧ Emits ldReduce := by
  refine ⟨?_, ?_, ?_⟩ <;> [unfold multiSt; unfold multiRed; unfold ldReduce]
  all_goals
    repeat' first
      | with_reducible apply bind (u := packedSrc _ _); rintro ⟨pre, b⟩ hp
      | with_reducible apply skip; intro x
      | with_reducible exact abort
      | (unfold uncovered; with_reducible exact abort)
      | dsimp only
      | split
  all_goals apply returns
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact packedSrc_raw _ hp i hi
    · obtain rfl := List.mem_singleton.1 hi; trivial
  all_goals simp [Output, Raw, Front.multimem]

theorem store_safe : Emits st := by
  unfold st
  repeat' first
    | with_reducible exact stAsync_safe
    | with_reducible exact frame_safe _ _ _
    | with_reducible apply guarded
    | with_reducible apply skip; intro x
    | with_reducible apply returns; simp [Output,Raw]
    | dsimp only
    | split

private theorem masked {dw sw : Win} {mc : Option PTX.Ty} {d s sz mb g}
    (ok : mc.isSome → dw = .cluster ∧ sw = .sp .global) :
    Emits (do
      let cm ← mc.mapM src
      pure (.ins [.cpBulk dw sw d s sz mb cm g])) := by
  cases mc with
  | some _ =>
    apply skip
    intro cm
    apply returns
    simp [Output,Raw, (ok rfl).1, (ok rfl).2]
  | none =>
    apply bind
    intro cm h
    obtain rfl := gets_pure h
    apply returns
    simp [Output,Raw]

/-- Both readers check the direction before they read the mask. -/
private theorem copies : Emits cpBulk ∧ Emits cpTensor := by
  constructor <;> [unfold cpBulk; unfold cpTensor]
  all_goals
    repeat' first
    | with_reducible apply masked; intro h; simp_all
    | with_reducible exact failed
    | with_reducible exact abort
    | with_reducible apply skip; intro _
    | with_reducible apply returns; simp [Output,Raw]
    | dsimp only
    | split
    | with_reducible apply guarded

/-! ## The instruction table supplies no other source of a loop

After the qualifier-sensitive entries have been checked, it suffices
to inspect the final constructors returned by the other readers. -/

theorem checked_tc {f : Form} (h : Emits f) : Emits (tc f) := by
  unfold tc
  exact skip (fun _ => h)

private theorem query_safe : Emits clcQuery := by
  unfold clcQuery
  simp only [pure_bind]
  checkForms

/-- A call's lines, the CUDA runtime's (`Front.runtime`, D-RT), are raw. -/
private theorem runtime_raw {f : String} {is : List (Instr Reg)} (h : runtime.lookup f = some is) :
    ∀ i ∈ is, Raw i := by
  unfold runtime at h
  simp only [List.lookup] at h
  split at h
  · cases h; simp
  · split at h
    · cases h; simp [Raw]
    · cases h

/-- A generic `mapa`'s lines: its two conversions (`cvtaInto`) around the `mapa`. -/
private theorem mapa_safe : Emits mapa := by
  unfold mapa
  checkForms
  all_goals
    intro i hi
    rcases hi with hi | rfl | hi
    all_goals first | trivial | exact (by solve_by_elim : Raw i)

set_option maxHeartbeats 6000000 in
theorem table_ok : ∀ p ∈ table, Emits p.2 := by
  simp only [table,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.forall_mem_cons,
    load_safe,atom_safe,red_safe,store_safe,multimem_safe.1,multimem_safe.2.1,multimem_safe.2.2,copies.1,copies.2,refused,mov_safe,query_safe,mapa_safe,true_and]
  repeat' apply And.intro
  all_goals try with_reducible exact List.forall_mem_nil _
  all_goals try with_reducible apply checked_tc
  all_goals try with_reducible exact tcMma_safe
  all_goals
    -- Unfold the reader named by this table entry, once, exposing its binds.
    run_tac
      let .app _ f ← Lean.Elab.Tactic.getMainTarget | throwError "expected a form"
      let .const reader _ := f.getAppFn | throwError "expected a named reader"
      Lean.Elab.Tactic.unfoldTarget reader
    checkForms
  all_goals first
    | exact alu_safe _ _ _ | exact flt_safe _ _ | exact compare_safe _ _ _
    | exact cvtUe8m0_safe | exact cvtRs_safe | exact cvtPack_safe
    | exact runtime_raw (by assumption) | assumption

end Lachesis.Realizable.Reader
