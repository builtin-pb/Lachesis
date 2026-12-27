import Kernels.SparseAttention.ScalePairs

/-! # One read, one write to the same accumulator and both aligned waits -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Scale
variable {r a i : Nat} {b : Regs} {x p : Nat → Nat}

private theorem registers (r : Nat) (x : Nat → Nat) (b : Regs)
    (bound : ∀ i v, b.lookup i = some v → i ≤ r) :
    Filled r 0 x (fun _ => 0) b
      ((((List.range 32).map (src r)).zip ((List.range 32).map x)).reverse ++ b) := by
  have eq (l : List Nat) : (l.map (src r)).zip (l.map x) = l.map fun j => (src r j,x j) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.map_cons,List.zip_cons_cons,ih]
  rw [eq,← List.map_reverse]
  have atSrc (j : Nat) (l : List Nat) :
      (l.map fun i => (src r i, x i)).lookup (src r j) = if j ∈ l then some (x j) else none := by
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases hj : j = i
      · subst i; simp
      have hn : src r j ≠ src r i := by unfold src; omega
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr hn,ih,hj]
  constructor
  · intro i v hv
    have small := bound i v hv
    have eq (l : List Nat) : (l.map fun j => (src r j,x j)).lookup i = none := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        have ne : i ≠ src r j := by unfold src; omega
        simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih]
    rw [List.lookup_append,eq,Option.none_or,hv]
  · intro j hj
    rw [List.lookup_append,atSrc,ite_eq_left (by simpa using hj)]
    rfl
  · intros; omega

private theorem results {base : Regs} (F : Filled r 16 x p base b) :
    vals 0 b ((List.range 32).map fun j => .reg (dst r j)) =
      some ((List.range 32).map (word p)) := by
  suffices ∀ js : List Nat, (∀ j ∈ js, j < 32) →
      vals 0 b (js.map fun j => .reg (dst r j)) = some (js.map (word p)) from
    this _ fun _ hj => List.mem_range.mp hj
  intro l hl
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,vals,opd,F.output j (hl _ (.head _)),ih (fun a h => hl a (.tail _ h))]

def address (t : Thread k) (u : Nat) := 2097152*wp t+32*u
def cells (t : Thread k) (u : Nat) := (List.range 32).map fun j => Loc.cell t.1 t.2 (32*u+j)

end Scale
open Scale

def Tree.strip (t : Thread k) (factor u : Nat) (q : Tree) : Tree :=
  let a := tmemAt (address t u) 0 0
  .ask (tcRead t (682+53*u) a (cells t u) (fun _ _ => True)) fun w v =>
    tcWait t (683+53*u) false <|
    remember (Multiplied (fun j => (w.unit 0 j).loaded 4 (v.num j)) factor) fun p =>
    tcStore t (732+53*u) a (cells t u) ((List.range 32).map (word p)) <|
      tcWait t (733+53*u) true q

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option pp.maxSteps 180

theorem Walk.strip (h : Setup k d) {u n m a : Nat} {b : Regs} {q : Tree}
    (hw : wp t < 4) (hu : u < 8)
    (base : b.lookup 82 = some (2097152*wp t))
    (factor : b.lookup 700 = some (cat 32 a a)) (live : ∀ i v, b.lookup i = some v → i ≤ 700)
    (cont : Walk (env k d t) n (734+53*u) (m+4) b q) :
    Walk (env k d t) (n+53) (681+53*u) m b (Tree.strip t a u q) := by
  have T := h.ofText t
  have g := group hu
  let r := 701+97*u
  let saved := (r,address t u)::b
  have lim : ∀ i v, saved.lookup i = some v → i ≤ r := by
    intro i v hv
    by_cases eq : i = r
    · omega
    unfold saved at hv
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at hv
    have := live _ _ hv
    unfold r; omega
  have old : saved.lookup 700 = some (cat 32 a a) := by
    simp only [saved,List.lookup_cons,beq_eq_false_iff_ne.mpr (by unfold r; omega : 700 ≠ r)]
    exact factor
  have cellsAt := Output.tc_at (d := d) hw (by omega : 32*u+32 ≤ 512)
  refine Go.alu T (by rw [Nat.blt_eq]; unfold Site.length; omega) g.address
    (valsPair (u := 2097152*wp t) base rfl) rfl rfl (w := address t u) (by rw [a_add]; unfold address; omega) ?_
  rw [show 681+53*u+1 = 682+53*u by omega]
  refine tcLd h (by rw [Nat.blt_eq]; unfold Site.length; omega) g.read (by simp [opd]) ?_ fun w v _ => ?_
  · rw [List.length_map,List.length_range]; exact cellsAt
  rw [show 682+53*u+1 = 683+53*u by omega]
  refine tcWait h (by rw [Nat.blt_eq]; unfold Site.length; omega) g.ready ?_
  rw [show 683+53*u+1 = 684+53*u+3*0 by omega]
  have initial := registers r (fun j => (w.unit 0 j).loaded 4 (v.num j)) saved lim
  refine products h g lim old initial (fun _ h => by omega) (count := 15) rfl fun p b' F => ?_
  refine tcSt h (addr := address t u) (by rw [Nat.blt_eq]; unfold Site.length; omega)
    g.write (F.old r _ (by simp [saved])) (results F) ?_ ?_
  · rw [List.length_map,List.length_range]; exact cellsAt
  rw [show 732+53*u+1 = 733+53*u by omega]
  refine tcWait h (by rw [Nat.blt_eq]; unfold Site.length; omega) g.done ?_
  rw [show 733+53*u+1 = 734+53*u by omega]
  intro s hs
  refine cont s ⟨hs.pc,hs.mt,?_,trivial⟩
  intro j y hy
  have := live _ _ hy
  apply hs.kn
  apply F.old
  simp only [saved,List.lookup_cons,beq_eq_false_iff_ne.mpr (by unfold r; omega : j ≠ r)]
  exact hy

end Lachesis.SparseAttention
