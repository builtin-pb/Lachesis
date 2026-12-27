import Kernels.SparseAttention.Input
import Kernels.SparseAttention.Cancel
import Kernels.SparseAttention.Remember
import Kernels.SparseAttention.Required
import Proofs.Kit.Copy

/-! # Origins of global and parameter reads

Every read on a grid byte names a parameter byte or a byte of one
of four supplied buffers. Rights to write are checked separately. -/

namespace Lachesis.SparseAttention.Safety
open Front

def Source (k : KLaunch) (l : Loc) : Prop :=
  (∃ b ∈ [Arr.ids,.len,.q,.kv], ∃ a, b.addr k ≤ a ∧ a < b.addr k+b.size k ∧
    l = Box.hostAt k a) ∨ ∃ i, l = .byte (parName 0) none i

def Clean (ls : List Loc) := ∀ l ∈ ls, ¬ l.ByteAt none

def Weak {R : Type} {p : Perf} : Op R p → Bool
  | .nc _ | .read .weak .ret _ | .read .weak (.feed _) _ | .write .weak _ => true
  | _ => false

def Stages (k : KLaunch) (xs : List (List (Ev Loc))) : Prop :=
  ∀ st ∈ xs, ∀ a : Access Loc Empty .thread, .acc a ∈ st →
    (a.fp = [] → Weak a.op = true) ∧ (a.op.reads = true →
    ∀ l ∈ a.fp, l.ByteAt none → Source k l ∧
      ∃ v, a.op = .nc v ∨ a.op = .read .weak .ret v)

def Tile (r : Rec) : Prop :=
  ∃ ls ld lm lf n v w, r = tileRec ls ld lm lf n v w ∧ lm ≠ []

def Unit (k : KLaunch) (r : Rec) (a : Access Loc Nat .unit) : Prop :=
  (a.fp = [] → Weak a.op = true ∨ Tile r) ∧
  (a.op.reads = true → ∀ l ∈ a.fp, l.ByteAt none → Source k l ∧
    ∃ v, a.op = .read .weak (.feed .src) v)

structure Safe (k : KLaunch) (r : Rec) : Prop where
  own : Stages k r.own
  unit : ∀ st ∈ r.unit, ∀ a ∈ st, Unit k r a

inductive Checks (k : KLaunch) : Tree → Prop
  | done : Checks k .done
  | step {a : Action} {next : Told → Pick → Tree}
      (site : ∀ m u v r, a.effect m u v r → Safe k r)
      (rest : ∀ u v, Checks k (next u v)) : Checks k (.ask a next)

variable {k : KLaunch} {c o m n i tx w a r : Nat} {q : Tree} {b : Arr}

theorem Clean.shared : Clean (smBytesAt c o n) := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  nofun

theorem mb_ne : mb c o ≠ [] := by
  intro h
  have a : sm c (o+0) ∈ mb c o := List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
  rw [h] at a
  cases a

theorem Clean.bank : Clean (mb c o) := shared

theorem Clean.one {l : Loc} (h : ¬l.ByteAt none) : Clean [l] := by simpa [Clean] using h

theorem Unit.clean {u : Access Loc Nat .unit} {rec_ : Rec} (h : Clean u.fp)
    (nonempty : u.fp = [] → Weak u.op = true) : Unit k rec_ u :=
  ⟨fun e => .inl (nonempty e),fun _ l hl hb => (h _ hl hb).elim⟩

theorem Stages.append {s tail : List (List (Ev Loc))} (h : Stages k s) (g : Stages k tail) :
    Stages k (s ++ tail) := by
  intro st hs
  exact (List.mem_append.mp hs).elim (h st) (g st)

theorem Stages.one {fp : List Loc} {op : Op Empty .thread} (h : Clean fp) (ne : fp ≠ []) :
    Stages k [[.acc ⟨fp,op⟩]] := by
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  exact ⟨fun e => (ne e).elim,fun _ _ hl hb => (h _ hl hb).elim⟩

namespace Checks

theorem batch {f : Nat → Tree → Tree}
    (step : ∀ j < n, ∀ q, Checks k q → Checks k (f j q))
    (more : Checks k q) : Checks k ((List.range n).foldr f q) := by
  suffices ∀ xs : List Nat, (∀ j ∈ xs, j < n) → Checks k (xs.foldr f q) from
    this _ fun _ hj => List.mem_range.mp hj
  intro xs
  induction xs with
  | nil => exact fun _ => more
  | cons j xs ih =>
    intro all
    exact step j (all _ (.head _)) _ (ih fun l hl => all l (.tail _ hl))

theorem record {tick : Option MbOp} {f : Told → Rec}
    (safe : ∀ u, Safe k (f u)) (more : Checks k q) : Checks k (Tree.record tick f q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m u v _ rfl
  exact safe u

theorem wait (more : Checks k q) : Checks k (Tree.wait c o n q) := by
  refine record (fun _ => ⟨?_,by simp⟩) more
  exact Stages.append (s := [_]) (Stages.one Clean.bank mb_ne) (Stages.one Clean.bank mb_ne)

theorem arrive (more : Checks k q) : Checks k (Tree.arrive c o n i tx q) :=
  record (fun _ => ⟨Stages.one Clean.bank mb_ne,by simp⟩) more

theorem fence {f : Fence} (more : Checks k q) : Checks k (Tree.fence f q) :=
  record (fun _ => ⟨by simp [Stages],by simp⟩) more

theorem exit : Checks k Tree.exit :=
  record (fun _ => ⟨by simp [Stages],by simp⟩) .done

theorem remember {P : (Nat → Nat) → Prop} {next : (Nat → Nat) → Tree}
    (more : ∀ v, Checks k (next v)) : Checks k (Tree.remember P next) := by
  refine .step ?_ (fun _ _ => more _)
  rintro m u v _ ⟨rfl,_⟩
  exact ⟨by simp [Stages],by simp⟩

theorem store {ls : List (List Loc)} {vs : List Nat}
    (more : Checks k q) : Checks k (Tree.store w ls vs q) := by
  refine record (fun _ => ⟨?_,by simp⟩) more
  intro st hs x hx
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨_,_,e⟩ := List.mem_map.mp hx
  cases e
  exact ⟨fun _ => rfl,nofun⟩

theorem read {ls : List (List Loc)} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (safe : ∀ fp ∈ ls, ∀ l ∈ fp, l.ByteAt none → Source k l)
    (more : ∀ u v, Checks k (next u v)) :
    Checks k (.ask (Tree.read ls check) next) := by
  refine .step ?_ more
  rintro m u v _ rfl
  refine ⟨?_,by simp⟩
  intro st hst a ha
  obtain rfl := List.mem_singleton.mp hst
  obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp ha
  cases eq
  refine ⟨fun _ => rfl,?_⟩
  intro _ l hl hb
  exact ⟨safe _ (List.fst_mem_of_mem_zipIdx hj) _ hl hb,_,.inr rfl⟩

theorem param (more : Checks k q) : Checks k (Tree.param k o w q) := by
  refine read ?_ (fun _ _ => more)
  intro fp h l hl _
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  exact .inr ⟨_,rfl⟩

theorem response {raw : Nat} (more : Checks k q) : Checks k (Tree.response c n i raw q) := by
  refine wait (read ?_ (fun _ _ => arrive more))
  intro fp h l hl hb
  obtain rfl := List.mem_singleton.mp h
  exact (Clean.shared _ hl hb).elim

theorem nc {xs : Nat → Nat}
    (kind : b ∈ [Arr.ids,.len,.q,.kv])
    (lo : b.addr k ≤ a) (hi : a+w*n ≤ b.addr k + b.size k)
    (more : Checks k q) : Checks k (Tree.nc w (wordsAt k a w n) xs q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m u v _ rfl
  refine ⟨?_,by simp⟩
  intro st hst y hy
  obtain rfl := List.mem_singleton.mp hst
  obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp hy
  cases eq
  refine ⟨fun _ => rfl,?_⟩
  intro _ l hl _
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hj)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hp hx
  have le := Nat.mul_le_mul_left w hp
  rw [Nat.mul_succ,Nat.mul_comm w p] at le
  exact ⟨.inl ⟨b,kind,a+p*w+x,by omega,by omega,rfl⟩,_,.inl rfl⟩

theorem count (hr : r < rows k) (more : Checks k q) :
    Checks k (Tree.length k r q) :=
  nc (b := .len) (by simp) (by omega) (by simp only [Arr.size]; omega) more

theorem slots (hr : r < rows k) (hi : i+n ≤ 2048) (more : Checks k q) :
    Checks k (Tree.slots k r i n q) :=
  nc (b := .ids) (by simp) (by omega) (by simp only [Arr.size]; omega) more

theorem pairs (hr : r < rows k) (hi : i+8 ≤ 2048) (more : Checks k q) :
    Checks k (Tree.pairs k r i q) :=
  nc (b := .ids) (by simp) (by omega) (by simp only [Arr.size]; omega) more

end Checks
end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.Checks.pairs
