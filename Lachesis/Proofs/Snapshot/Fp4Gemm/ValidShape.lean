import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Snapshot.Fp4Gemm.Static.Shape

/-! # The kinds of access the kernel makes

Every access of a record is one of a few kinds, which its call gives (`Act` for a thread's own, `Work` for a unit's):

* it moves data: at bytes of the tensors, the parameters or the buffers (`Soft`), or in cells of Tensor Memory;
* it begins, steps or reads an mbarrier, all eight bytes of it;
* it steps or awaits a word of the machine, alone: a meeting's or the cluster barrier's count, a named barrier, a CTA's
  allocator, or the byte through which a pair's allocation is handed over;
* it grants or frees all the cells of a CTA.

The steps of the allocator, the grant, the free and the hand-over name their line and their place in the record, so that
each is one event. `Act.at_` and `Work.at_` read the kinds by location: what may an access of this location be? -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

/-- A byte of an mbarrier's word. -/
def gauge (o : Nat) : Prop := o < 104

/-- A byte that holds data: of a tensor, a parameter, or shared memory outside the mbarriers. -/
def Soft : Loc → Prop
  | .byte _ none _ | .heap .. => True
  | .byte _ (some (_,none)) o => ¬gauge o
  | _ => False

def Cell (l : Loc) : Prop := ∃ u r c, l = .cell u r c

/-- An access that moves data. -/
def moves {R : Type} {p : Perf} : Op R p → Bool
  | .read _ .ret _ | .read _ (.feed .src) _ | .read _ (.feed .tmem) _ | .read _ (.feed .acc) _ | .write .. | .copy _ => true
  | _ => false

theorem moves_mapR {R R' : Type} {p : Perf} (f : R → R') (o : Op R p) : moves (o.mapR f) = moves o := by
  cases o with
  | read _ u _ => cases u with
    | feed o => cases o <;> rfl
    | _ => rfl
  | _ => rfl

theorem operand_mapR {R R' : Type} {p : Perf} (f : R → R') (o : Op R p) : (o.mapR f).operand? = o.operand? := by
  cases o with | read _ u _ => cases u <;> rfl | _ => rfl

/-- Data moved from or to bytes, which feed no operand of Tensor Memory, or cells, which feed no source. -/
def Moved {R : Type} {p : Perf} (a : Access Loc R p) : Prop := moves a.op = true ∧
  ((∀ l ∈ a.fp, Soft l) ∧ a.op.operand? ≠ some .tmem ∧ a.op.operand? ≠ some .acc ∨ (∀ l ∈ a.fp, Cell l) ∧ a.op.operand? ≠ some .src)

/-- The words of an mbarrier. -/
def Word8 (fp : List Loc) : Prop := ∃ u o, o % 8 = 0 ∧ o + 8 ≤ 104 ∧ fp = bytes u o 8

/-- An mbarrier of a thread's CTA that the thread may wait for: `FULL` and `ACC_EMPTY` are the first CTA's. -/
def Mine {ℓ : KLaunch} (t : Thread ℓ) (fp : List Loc) : Prop := ∃ o, fp = bytes t.1 o 8 ∧ (o + 8 ≤ 104 ∧ o % 8 = 0) ∧ (o < 40 ∨ o = 88 → rank t = 0)

theorem Word8.octet {fp : List Loc} (h : Word8 fp) {l : Loc} (m : l ∈ fp) : ∃ u o, l = octet u o ∧ gauge o := by
  obtain ⟨u,o,_,bound,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp m
  exact ⟨u,o+j,rfl,by unfold gauge; omega⟩

/-- The form that every arrival at a named barrier gives. -/
def form (b : BarId) : Nat × Option AluOp := (if b.val = 2 then 160 else 128,none)

variable {ℓ : KLaunch} {t : Thread ℓ} {p k j : Nat}

/-- What a thread's own accesses are: `k`, `j` is the place in the record of line `p`. The allocation only stores data. -/
inductive Act (t : Thread ℓ) (p k j : Nat) (a : Access Loc Empty .thread) : Prop
  | moved (h : moves a.op = true ∧ ∀ l ∈ a.fp, Soft l) (stores : p = 643 → a.op.writes = true)
  | fresh {c : MbCount} (fp : Word8 a.fp) (op : a.op = .fresh c)
  | query {s : Strength Rd} {q : Bool} {v : Val} (fp : Word8 a.fp) (op : a.op = .read s (.test (.parity q)) v ∨ a.op = .read s (.wait (.parity q)) v)
      (mine : Mine t a.fp)
  | pay {s : Strength (Rd × Wr)} {n : Nat} {tx : Int} {b : Option (Use .thread)} {v : Val} (line : p = 244 ∨ p = 757 ∨ p = 878) (at_ : k = 0 ∧ j = 0)
      (fp : Word8 a.fp) (op : a.op = .rmw s (.mb n tx) b v)
  | count {l : Loc} (fp : a.fp = [l]) (at_ : (∃ u w n, l = .meet u w n) ∨ ∃ u n, l = .cround u n)
      (op : (∃ s v, a.op = .rmw s .rendezvousArrive none v) ∨ ∃ s n v, a.op = .read s (.wait (.reached n)) v)
  | bar {u : Nat} {b : BarId} (fp : a.fp = [.bar u b]) (op : (∃ s n w v, a.op = .rmw s (.bar (form b) 0 n w) none v) ∨ ∃ s n v, a.op = .read s (.wait (.past n)) v)
  | look {c : Cmp} {b : Bool} {n x : Nat} (fp : a.fp = [.hand (2 * pair t)]) (op : a.op = .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false n b)) (.num x))
  | pass (line : p = 643) (zero : t.2.val = 0) (at_ : k = if rank t = 0 then 6 else 4) (one : j = 0) (fp : a.fp = [.hand (2 * pair t)])
      (op : a.op = .write (.strong .relaxed .cluster) (if rank t = 0 then 1 else 0))
  | take {v : Val} (line : p = 643) (zero : t.2.val = 0) (even : rank t = 0) (at_ : k = 2 ∨ k = 3) (one : j = 0) (fp : a.fp = [.alloc (2 * pair t + (k-2))])
      (op : a.op = .rmw .weak (.alloc 0 16) (some (.wait (.room 16))) v)
  | quit {v : Val} (line : p = 872) (zero : t.2.val = 0) (at_ : k = 2 ∧ j = 0) (fp : a.fp = [.alloc t.1]) (op : a.op = .rmw .weak .relinquish none v)
  | drop {v : Val} (line : p = 881) (zero : t.2.val = 0) (at_ : k = 2 ∧ j = 0) (fp : a.fp = [.alloc t.1]) (op : a.op = .rmw .weak (.dealloc 0 16) none v)
  | peek {u : Nat} {v : Val} (fp : a.fp = [.alloc u]) (op : a.op = .read .weak (.wait .relinquished) v ∨ a.op = .read .weak (.wait (.freed 0 16)) v)
  | grant {v : Val} (line : p = 643) (zero : t.2.val = 0) (even : rank t = 0) (at_ : k = 4 ∧ j = 0)
      (fp : ∀ l, l ∈ a.fp ↔ ∃ u r c, l = .cell u r c ∧ u / 2 = pair t ∧ r < 128 ∧ c < 512) (op : a.op = .rmw .weak (.alloc 0 16) none v)
  | free {v : Val} (line : p = 881) (zero : t.2.val = 0) (at_ : k = 2 ∧ j = 1) (fp : ∀ l, l ∈ a.fp ↔ ∃ r c, l = .cell t.1 r c ∧ r < 128 ∧ c < 512)
      (op : a.op = .rmw .weak (.dealloc 0 16) none v)

/-- What a unit's accesses are. -/
inductive Work {R : Type} (p : Nat) (a : Access Loc R .unit) : Prop
  | moved (h : Moved a)
  | pay {s : Strength (Rd × Wr)} {n : Nat} {tx : Int} {v : Val} (line : p ∈ [257,266,279,291,301,611,628]) (fp : Word8 a.fp)
      (op : a.op = .rmw s (.mb n tx) none v)

/-- Every access of a record is of these kinds, and a unit copies what it read. The three calls that reach the word of Tensor Memory's address
start none. -/
structure Kinds (t : Thread ℓ) (p : Nat) (r : StepOut Loc) : Prop where
  own : ∀ {k j a}, (r.own[k]?).bind (·[j]?) = some (.acc a) → Act t p k j a
  work : ∀ u ∈ r.unit, p ∉ [379,643,645] ∧ ∀ a ∈ u, Work p a ∧ ∀ s, a.op = .copy s → ∃ b v, u[s]? = some b ∧ b.op = .read .weak (.feed .src) v

/-! ## By location -/

/-- What a thread's access that reaches `l` is. -/
def Does (t : Thread ℓ) (p k j : Nat) (a : Access Loc Empty .thread) (l : Loc) : Prop := match l with
  | .byte _ none _ | .heap .. => moves a.op = true
  | .byte _ (some (_,none)) o => gauge o ∧ Word8 a.fp ∧ ((∃ c, a.op = .fresh c) ∨
      ((∃ s q x, a.op = .read s (.test (.parity q)) x ∨ a.op = .read s (.wait (.parity q)) x) ∧ Mine t a.fp) ∨ ∃ s n y b x, a.op = .rmw s (.mb n y) b x) ∨
      ¬gauge o ∧ moves a.op = true ∧ (p = 643 → a.op.writes = true)
  | .meet .. | .cround .. => a.fp = [l] ∧ ((∃ s v, a.op = .rmw s .rendezvousArrive none v) ∨ ∃ s n v, a.op = .read s (.wait (.reached n)) v)
  | .bar _ b => a.fp = [l] ∧ ((∃ s n w v, a.op = .rmw s (.bar (form b) 0 n w) none v) ∨ ∃ s n v, a.op = .read s (.wait (.past n)) v)
  | .hand u => a.fp = [l] ∧ u = 2 * pair t ∧ ((∃ c b n x, a.op = .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false n b)) (.num x)) ∨
      p = 643 ∧ t.2.val = 0 ∧ k = (if rank t = 0 then 6 else 4) ∧ j = 0 ∧ a.op = .write (.strong .relaxed .cluster) (if rank t = 0 then 1 else 0))
  | .alloc u => a.fp = [l] ∧ (t.2.val = 0 ∧ j = 0 ∧
      ((p = 643 ∧ rank t = 0 ∧ (k = 2 ∨ k = 3) ∧ u = 2 * pair t + (k-2) ∧ ∃ x, a.op = .rmw .weak (.alloc 0 16) (some (.wait (.room 16))) x) ∨
        (p = 872 ∧ u = t.1.val ∧ k = 2 ∧ ∃ x, a.op = .rmw .weak .relinquish none x) ∨
        p = 881 ∧ u = t.1.val ∧ k = 2 ∧ ∃ x, a.op = .rmw .weak (.dealloc 0 16) none x) ∨
      ∃ x, a.op = .read .weak (.wait .relinquished) x ∨ a.op = .read .weak (.wait (.freed 0 16)) x)
  | .cell u r c => (∀ l ∈ a.fp, Cell l) ∧ (
      t.2.val = 0 ∧ p = 643 ∧ rank t = 0 ∧ u / 2 = pair t ∧ k = 4 ∧ j = 0 ∧ (∃ x, a.op = .rmw .weak (.alloc 0 16) none x) ∨
      t.2.val = 0 ∧ p = 881 ∧ t.1.val = u ∧ k = 2 ∧ j = 1 ∧ ∃ x, a.op = .rmw .weak (.dealloc 0 16) none x) ∧ r < 128 ∧ c < 512
  | _ => False

theorem Act.at_ {a : Access Loc Empty .thread} {l : Loc} (h : Act t p k j a) (m : l ∈ a.fp) : Does t p k j a l := by
  have word {l : Loc} (w : Word8 a.fp) (m : l ∈ a.fp) (op : (∃ c, a.op = .fresh c) ∨
      ((∃ s q x, a.op = .read s (.test (.parity q)) x ∨ a.op = .read s (.wait (.parity q)) x) ∧ Mine t a.fp) ∨ ∃ s n y b x, a.op = .rmw s (.mb n y) b x) : Does t p k j a l := by
    obtain ⟨_,_,rfl,g⟩ := w.octet m; exact .inl ⟨g,w,op⟩
  have one {l l' : Loc} (fp : a.fp = [l']) (m : l ∈ a.fp) : l = l' := by rw [fp] at m; exact List.mem_singleton.mp m
  cases h with
  | moved h stores =>
    have s := h.2 _ m
    rcases l with ⟨_,_ | ⟨_,_ | _⟩,_⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact h.1 | exact s.elim | exact .inr ⟨s,h.1,stores⟩
  | fresh fp op => exact word fp m (.inl ⟨_,op⟩)
  | query fp op mine => exact word fp m (.inr (.inl ⟨⟨_,_,_,op⟩,mine⟩))
  | pay _ _ fp op => exact word fp m (.inr (.inr ⟨_,_,_,_,_,op⟩))
  | count fp at_ op =>
    obtain rfl := one fp m
    rcases at_ with ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact ⟨fp,op⟩
  | bar fp op => obtain rfl := one fp m; exact ⟨fp,op⟩
  | look fp op => obtain rfl := one fp m; exact ⟨fp,rfl,.inl ⟨_,_,_,_,op⟩⟩
  | pass line zero at_ one' fp op => obtain rfl := one fp m; exact ⟨fp,rfl,.inr ⟨line,zero,at_,one',op⟩⟩
  | take line zero even at_ one' fp op => obtain rfl := one fp m; exact ⟨fp,.inl ⟨zero,one',.inl ⟨line,even,at_,rfl,_,op⟩⟩⟩
  | quit line zero at_ fp op => obtain rfl := one fp m; exact ⟨fp,.inl ⟨zero,at_.2,.inr (.inl ⟨line,rfl,at_.1,_,op⟩)⟩⟩
  | drop line zero at_ fp op => obtain rfl := one fp m; exact ⟨fp,.inl ⟨zero,at_.2,.inr (.inr ⟨line,rfl,at_.1,_,op⟩)⟩⟩
  | peek fp op => obtain rfl := one fp m; exact ⟨fp,.inr (op.elim (fun e => ⟨_,.inl e⟩) fun e => ⟨_,.inr e⟩)⟩
  | grant line zero even at_ fp op =>
    obtain ⟨_,_,_,rfl,home,room⟩ := (fp _).mp m
    exact ⟨fun l hl => have ⟨_,_,_,e,_⟩ := (fp _).mp hl; ⟨_,_,_,e⟩,.inl ⟨zero,line,even,home,at_.1,at_.2,_,op⟩,room⟩
  | free line zero at_ fp op =>
    obtain ⟨_,_,rfl,room⟩ := (fp _).mp m
    exact ⟨fun l hl => have ⟨_,_,e,_⟩ := (fp _).mp hl; ⟨_,_,_,e⟩,.inr ⟨zero,line,rfl,at_.1,at_.2,_,op⟩,room⟩

/-- What a unit reaches: data, or an mbarrier. -/
theorem Work.at_ {R : Type} {a : Access Loc R .unit} (h : Work p a) {l : Loc} (m : l ∈ a.fp) : Soft l ∨ Cell l ∨ ∃ u o, l = octet u o ∧ gauge o := by
  cases h with
  | moved h => exact h.2.elim (fun s => .inl (s.1 _ m)) fun c => .inr (.inl (c.1 _ m))
  | pay _ fp _ => exact .inr (.inr (fp.octet m))

/-! ## Where the bytes lie -/

theorem locate_soft {V : Vars} {c t al n : Nat} {sp : Space} {l : Loc} (outer : sp = .param ∨ sp = .global) (h : V.locate c t sp al n = some l) : Soft l := by
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some h
  have space : v.space = sp := by simpa using (List.mem_filter.mp hv).2
  split at h
  · obtain rfl := Option.some.inj h
    rw [space]
    rcases outer with rfl | rfl <;> trivial
  · cases h

theorem param_soft {al n : Nat} {l : Loc} (h : ((ℓ.prog program).env t).locate (.sp .param) al n = some l) : Soft l := locate_soft (.inl rfl) h

theorem global_soft {al n : Nat} {l : Loc} (h : ((ℓ.prog program).env t).locate (.sp .global) al n = some l) : Soft l := by
  change (match (program.vars ℓ.dyn).locateIn ℓ.clusters t.1 t.2 (.sp .global) al n with | some l => some l | none => ℓ.allocLoc al n) = some l at h
  split at h
  · rename_i l' e
    obtain rfl := Option.some.inj h
    exact locate_soft (.inr rfl) e
  · unfold KLaunch.allocLoc at h
    split at h
    · obtain ⟨⟨A,k⟩,_,h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      split at h
      · obtain rfl := Option.some.inj h; trivial
      · cases h
    · cases h

theorem tmem_cell {a : Nat} {l : Loc} (h : ((ℓ.prog program).env t).locate (.sp .tmem) 1 a = some l) : l = .cell t.1 (tmemLane a) (tmemCol a) := by
  change (if tmemLane a < tmemLanes ∧ tmemCol a < tmemCols then some (Loc.cell t.1 (tmemLane a) (tmemCol a)) else none) = some l at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem bytes_soft {u o k : Nat} (h : 104 ≤ o) : ∀ l ∈ bytes u o k, Soft l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp hl
  exact fun g : _ < 104 => by omega

/-! ## Records, stage by stage -/

variable {s z : State} {r : StepOut Loc}

/-- What every access of some stages is, by its place; `Stage` is this for one stage. -/
def Each (P : Nat → Nat → Access Loc Empty .thread → Prop) (own : List (List (Ev Loc))) : Prop := ∀ k j a, (own[k]?).bind (·[j]?) = some (.acc a) → P k j a
def Stage (Q : Nat → Access Loc Empty .thread → Prop) (st : List (Ev Loc)) : Prop := ∀ j a, st[j]? = some (.acc a) → Q j a

section
variable {P : Nat → Nat → Access Loc Empty .thread → Prop} {Q : Nat → Access Loc Empty .thread → Prop} {st : List (Ev Loc)}

theorem each_nil : Each P [] := fun _ _ _ h => by simp at h
theorem stage_nil : Stage Q [] := fun _ _ h => by simp at h
theorem each_cons {own : List (List (Ev Loc))} : Each P (st :: own) ↔ Stage (P 0) st ∧ Each (fun k => P (k+1)) own :=
  ⟨fun h => ⟨fun j a e => h 0 j a e,fun k j a e => h (k+1) j a e⟩,fun h k j a e => by cases k with | zero => exact h.1 j a e | succ k => exact h.2 k j a e⟩
theorem stage_acc {a : Access Loc Empty .thread} : Stage Q (.acc a :: st) ↔ Q 0 a ∧ Stage (fun j => Q (j+1)) st :=
  ⟨fun h => ⟨h 0 a rfl,fun j a e => h (j+1) a e⟩,fun h j a e => by cases j with | zero => cases Option.some.inj e; exact h.1 | succ j => exact h.2 j a e⟩
theorem stage_skip {x : Ev Loc} (no : ∀ a, x ≠ .acc a) : Stage Q (x :: st) ↔ Stage (fun j => Q (j+1)) st :=
  ⟨fun h j a e => h (j+1) a e,fun h j a e => by cases j with | zero => exact (no a (Option.some.inj e)).elim | succ j => exact h j a e⟩
end

/-- A lane's arrival at a meeting, and its wait there. -/
theorem joins {w : Val} : Act t p k j ⟨[Env.meet (Prog.env (ℓ.prog program) t) s.meets],.rmw .weak .rendezvousArrive none w⟩ :=
  .count rfl (.inl ⟨_,_,_,rfl⟩) (.inl ⟨_,_,rfl⟩)
theorem meets {n : Nat} {w : Val} : Act t p k j ⟨[Env.meet (Prog.env (ℓ.prog program) t) s.meets],.read .weak (.wait (.reached n)) w⟩ :=
  .count rfl (.inl ⟨_,_,_,rfl⟩) (.inr ⟨_,_,_,rfl⟩)

/-- A record written out is of the kinds: what is left to show is each of its accesses, stage by stage, but for the meetings'. -/
macro "by_stage" : tactic => `(tactic| (
  refine ⟨fun {_ _ _} h => (?_ : Each (Act _ _) _) _ _ _ h,by simp⟩
  simp only [Shape.syncs,List.cons_append,List.nil_append,each_cons,each_nil,stage_acc,stage_nil,stage_skip,ne_eq,reduceCtorEq,not_false_eq_true,
    implies_true,joins,meets,and_true,true_and,Nat.zero_add,Nat.reduceAdd]))

end Lachesis.Fp4.Valid
