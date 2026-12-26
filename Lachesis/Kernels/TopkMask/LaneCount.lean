import Kernels.TopkMask.LaneScript
import Proofs.Kit.Flow.Arith

/-! # The scalar loads preceding the shuffles, K727–767

Each access reads a single staged key. The count loop handles pairs
first, then the last word if there is one. Every script has exactly
these accesses, in order, regardless of the values chosen for the loads.
-/

namespace Lachesis.TopkMask.Lane
open Front Flow
variable {S : Launches}

def countVisits (t : S.Thread) :=
  visits 1 (span S.launches[t.1].ℓ (t.2.1.val % 3)) t.2.2.val

def countTag (N i : Nat) := if i % 2 = 1 then 607 else if i+1 = N then 625 else 603

def keyWord (t : S.Thread) (i : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (some t.1.val, .byte smem (some (t.2.1.val,none))
    (2080 + 4 * cursor 1 t.2.2.val i + b))

namespace Count
variable {i N : Nat}

def remaining (t : S.Thread) := span S.launches[t.1].ℓ (t.2.1.val % 3) - 1 - t.2.2.val

def read (t : S.Thread) (i : Nat) (tail : Script (Option Nat × Loc) Nat) :=
  Script.ask (countTag (countVisits t) i) fun m y _ =>
    (Action.reads [keyWord t i] y, m, tail)

def suffix (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) (i : Nat) :=
  (List.range' i (countVisits t - i)).foldr (read t) tail

variable {t : S.Thread} {tail : Script (Option Nat × Loc) Nat}

theorem more (hi : i < countVisits t) : suffix t tail i = read t i (suffix t tail (i+1)) := by
  unfold suffix
  rw [show countVisits t - i = countVisits t - (i+1) + 1 by omega]
  rfl

theorem done : suffix t tail (countVisits t) = tail := by simp [suffix]

private theorem fold (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) (m n i : Nat)
    (o : Replies) :
    (List.range' i n).foldr (read t) tail m o =
      (List.range n).map (fun j => (countTag (countVisits t) (i+j),
        Action.reads [keyWord t (i+j)] (o j).1)) ++ tail m (fun j => o (j+n)) := by
  induction n generalizing i o with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons]
    change (_, _) :: (List.range' (i+1) n).foldr (read t) tail m (fun j => o (j+1)) = _
    rw [ih,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,List.cons_append,Function.comp_def,
      Nat.add_zero,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1]

theorem visits (H : History S) (t : S.Thread) :
    37 ≤ countVisits t ∧ countVisits t ≤ 57 := by
  obtain ⟨_,h⟩ := H.call t.1
  obtain ⟨lo,hi,_⟩ := h.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  exact visits_scalar ⟨lo,hi⟩ (H.tid t)

theorem bounds (H : History S) (t : S.Thread) :
    1024 ≤ remaining t ∧ remaining t < 2^32 := by
  obtain ⟨_,h⟩ := H.call t.1
  obtain ⟨lo,hi,_⟩ := h.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have hu := H.tid t
  unfold remaining
  omega

theorem offset (H : History S) (hi : i < countVisits t) : cursor 1 t.2.2.val i < 57588 := by
  obtain ⟨_,h⟩ := H.call t.1
  obtain ⟨lo,hu,_⟩ := h.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  exact ((cursor_lt (.inl rfl) lo (H.tid t)).mpr hi).trans_le hu

theorem elems (H : History S) (hi : i < countVisits t) :
    (S.prog.env t).elems (.sp .shared) 4 1 (1040 + (2080 + 4 * cursor 1 t.2.2.val i)) =
      some [keyWord t i] := by
  rw [Env.elems_one]
  obtain ⟨_,h⟩ := H.call t.1
  have hw := h.key_word (S := S) (κ := t.1) (H.program t.1) t.2
    (Nat.mod_lt _ (by decide : 0 < 3)) (H.tid t) (n := i) hi
  change (S.prog.env t).bytes _ _ _ _ = some (keyWord t i) at hw
  rw [hw]; rfl

theorem address {x : Nat} (hx : x < 57588) :
    AluOp.apply (.add 32) [1040,AluOp.apply (.shl 32) [x,2]] = 1040 + 4*x := by
  rw [a_shl (P := 4) rfl, a_add]
  omega

theorem paired (H : History S) (t : S.Thread) :
    AluOp.apply (.and 32) [AluOp.apply (.add 32) [
      AluOp.apply (.shr 32 false) [remaining t,10],1],8388606] =
    2 * (countVisits t / 2) := by
  have h := (visits H t).2
  have eq : remaining t / 1024 + 1 = countVisits t := by
    simp [remaining,countVisits,TopkMask.visits]
  rw [a_shr_div (P := 1024) rfl, Nat.mod_eq_of_lt (bounds H t).2, a_add, eq,
    Nat.mod_eq_of_lt (by omega : countVisits t < 2^32)]
  change (countVisits t &&& 8388606) % 2^32 = _
  rw [count_mask h, Nat.mod_eq_of_lt (by omega)]

theorem finished (hi : i < N/2) (hn : N ≤ 57) :
    AluOp.apply (.setp .eq 32 true) [2*(i+1), 2*(N/2)] = ind (i+1 = N/2) := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, ↓reduceIte,
    toInt_small (by omega : 2*(i+1) < 2^31), toInt_small (by omega : 2*(N/2) < 2^31),
    beq_iff_eq, Int.ofNat_inj, ind]
  split_ifs <;> omega

theorem odd (t : S.Thread) :
    AluOp.apply (.setp .ne 32 true) [AluOp.apply (.and 32) [remaining t,1024],0] = 0 ↔
      countVisits t % 2 = 1 := by
  have test : remaining t &&& 1024 = 0 ↔ countVisits t % 2 = 1 := by
    simpa [remaining,countVisits] using singleton_test (.inl rfl : 1 = 1 ∨ 1 = 4)
      (span S.launches[t.1].ℓ (t.2.1.val%3)) t.2.2.val
  have lt : remaining t &&& 1024 < 2^31 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have bits : AluOp.apply (.and 32) [remaining t,1024] = remaining t &&& 1024 :=
    Nat.mod_eq_of_lt (by omega : remaining t &&& 1024 < 2^32)
  rw [← test,bits]
  simp [AluOp.apply, Cmp.on, Cmp.test, toInt_small lt, toInt_small (by decide : 0 < 2^31)]

end Count

def countScript (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) := Count.suffix t tail 0

theorem count_records (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) (m : Nat) (o : Replies) :
    countScript t tail m o =
      (List.range (countVisits t)).map (fun i =>
        (countTag (countVisits t) i, Action.reads [keyWord t i] (o i).1)) ++
      tail m (fun j => o (j+countVisits t)) := by
  simpa [countScript,Count.suffix] using Count.fold t tail m (countVisits t) 0 o

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.count_records
