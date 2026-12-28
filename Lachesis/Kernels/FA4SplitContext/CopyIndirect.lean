import Proofs.Kit.Copy
import Kernels.FA4SplitContext.PreparePlan

/-! # Tensor-map reads that precede a V copy

The model records the descriptor read even if no copy can be made.
Only after the descriptor is identified can we insist on a successful
copy. Its data source is event one of the unit.
-/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Flow
variable {L : Type} {e : Env Reg L} {s z : State} {rs : StepOut L}
  {d u b : Src Reg} {cs : List (Src Reg)} {a : Nat} {slot : List L}

def indirectRec (a : Nat) (slot ls ld lm lf : List L) (k : Nat) (v y w : Val) : StepOut L :=
  ⟨[[.issue .bulkMb]], [[⟨slot,.read .weak (.feed (.map a)) v⟩,
    ⟨ls,.read .weak (.feed .src) y⟩,⟨ld,.copy 1⟩,.signal lm (.mb 0 (-k)) w] ++
    if lf.isEmpty then [] else [⟨lf,.write .weak 0⟩]]⟩

set_option maxHeartbeats 1100000 in
theorem indirect_some {map : Tmap} {ps : List (Option Nat × Nat)}
    {ls ld lm lf : List L} {v : Told} (y : Pick)
    (addr : s.num e u = a) (absent : e.tmap a = none)
    (mem : e.bytes (.sp .global) 128 128 a = some slot)
    {bits : Nat} (read : v.unit 0 0 = .num bits) (good : e.mapOf bits = some map)
    (base : (e.locate (.sp .global) map.align map.base).isSome)
    (im : map.im2col = none) (dest : (e.locate (.sp .shared) 128 (s.num e d)).isSome)
    (pairs : map.bytes (cs.map fun x => toInt 32 (s.num e x)) (s.num e d) = some ps)
    (src : (ps.filterMap (·.1)).mapM (e.locate (.sp .global) 1) = some ls)
    (got : (ps.filter (·.1.isSome)).mapM (fun p => e.locate (.sp .shared) 1 p.2) = some ld)
    (pad : (ps.filter (·.1.isNone)).mapM (fun p => e.locate (.sp .shared) 1 p.2) = some lf)
    (bar : e.mbar (.sp .shared) (s.num e b) = some lm)
    (rank : e.rank (s.num e d) = e.rank (s.num e b))
    (live : ∀ x ∈ d :: u :: b :: cs, (s.val e x).isSome) :
    Instr.step e s v y (.cpBulk (.sp .shared) (.sp .global) d u (.tile [cs]) (some b) none false) =
      some (indirectRec a slot ls ld lm lf ps.length (.num bits) (v.unit 0 1) (v.unit 0 2),s.adv) := by
  have hcs0 : cs.mapM (s.val e) = some (cs.map (s.num e)) :=
    Front.mapM_some fun x hx => TState.val_of_isSome (live x (by simp [hx]))
  have hcs : cs.mapM (fun c => (s.val e c).map (toInt 32)) = some (cs.map fun x => toInt 32 (s.num e x)) :=
    Front.mapM_some fun x hx => by rw [TState.val_of_isSome (live x (by simp [hx]))]; rfl
  have rank' : ((e.rank (s.num e d)).bind fun r => (e.rank (s.num e b)).bind fun q => some (route false r q)) =
      e.rank (s.num e b) := by
    rw [rank]; cases e.rank (s.num e b) <;> rfl
  simp [Instr.step, Env.copies, Env.dests, Option.or_none, List.partition_eq_filter_filter, filterMap_filter_isSome,
    not_comp_isSome, hcs0, hcs, addr, absent, mem, read, good, base, im, dest, pairs, src, got, pad, bar, rank', indirectRec, TState.val_of_isSome (live d (by simp)),
    TState.val_of_isSome (live u (by simp)), TState.val_of_isSome (live b (by simp))]

theorem indirect_read {v : Told} {y : Pick}
    (addr : s.num e u = a) (absent : e.tmap a = none)
    (mem : e.bytes (.sp .global) 128 128 a = some slot)
    (h : Instr.step e s v y (.cpBulk (.sp .shared) (.sp .global) d u (.tile [cs]) (some b) none false) =
      some (rs,z)) :
    (∃ rest, rs.unit = [⟨slot,.read .weak (.feed (.map a)) (v.unit 0 0)⟩ :: rest]) ∧ z = s.adv := by
  refine ⟨?_, (cpBulk_own h).2⟩
  obtain ⟨_, x, _, _, lm, -, ha, -, hcm, hm, req, -, -, us⟩ := Front.bulk_units h
  cases hcm
  have eq : x = a := (TState.num_of_val ha).symm.trans addr
  subst x
  have hl : lm = some slot := by
    cases lm with
    | none => exact (req rfl (fun _ h => by cases h) absent).elim
    | some l => exact (hm l rfl).1.symm.trans mem
  subst lm
  rcases us with ⟨_, _, hu⟩ | ⟨_, _, _, _, hu, _⟩
  · exact ⟨[],hu⟩
  simp only [Env.dests_none,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Bool.false_eq_true,if_false,Option.bind_some] at hu
  obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, hu⟩ := hu
  exact ⟨_,hu.symm⟩

theorem indirect_can
    (addr : s.num e u = a) (absent : e.tmap a = none)
    (mem : e.bytes (.sp .global) 128 128 a = some slot)
    (rank : e.rank (s.num e d) = e.rank (s.num e b))
    (live : ∀ x ∈ d :: u :: b :: cs, (s.val e x).isSome) :
    Can e s (.cpBulk (.sp .shared) (.sp .global) d u (.tile [cs]) (some b) none false) := by
  refine ⟨{Told.all with unit := fun _ _ => .leftover},.all,
    StepOut.fail ⟨[[.issue .bulkMb]],[[⟨slot,.read .weak (.feed (.map a)) .leftover⟩]]⟩,s.adv,?_⟩
  have hcs0 : cs.mapM (s.val e) = some (cs.map (s.num e)) :=
    Front.mapM_some fun x hx => TState.val_of_isSome (live x (by simp [hx]))
  have hcs : cs.mapM (fun c => (s.val e c).map (toInt 32)) = some (cs.map fun x => toInt 32 (s.num e x)) :=
    Front.mapM_some fun x hx => by rw [TState.val_of_isSome (live x (by simp [hx]))]; rfl
  have rank' : ((e.rank (s.num e d)).bind fun r => (e.rank (s.num e b)).bind fun q => some (route false r q)) =
      e.rank (s.num e b) := by
    rw [rank]; cases e.rank (s.num e b) <;> rfl
  simp [Instr.step, Env.copies, Env.dests, hcs0, hcs, addr, absent, mem, rank',
    TState.val_of_isSome (live d (by simp)), TState.val_of_isSome (live u (by simp)),
    TState.val_of_isSome (live b (by simp))]

end Lachesis.FA4SplitContext.Tile.Strip
#print axioms Lachesis.FA4SplitContext.Tile.Strip.indirect_some
#print axioms Lachesis.FA4SplitContext.Tile.Strip.indirect_read
